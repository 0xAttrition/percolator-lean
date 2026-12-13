import Percolator.Verify.TypedVaultWithdrawFull

/-!
Ref #114, #115 (Part 1). Constructive spot alignment, including terminal markets with dead feeds.
The arithmetic fit and deposit-only freshness conditions below are actual runtime requirements.
Frame-stable hypotheses describe reads and oracle acceptance, never successful execution of the guard.
-/

namespace Percolator.Verify.TypedVaultSpotAlignedSufficiency

open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultAmmRewards (pvAmmSlotPtr)
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawFull

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem key_ok {p q : Ptr} {s : SvmState} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s := by
  apply (pubkeyEq_ok_iff ..).mpr
  exact ⟨by simp [h], rfl⟩

/-- The market validation shared by active and terminal branches. -/
structure MarketValid (vData : Ptr) (perc mkt : AccountView) (s : SvmState) : Prop where
  nonDup : s.readU8 mkt = ABI.nonDupMarker
  owner : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr perc)
  len : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  magic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  dex : readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (vData + PvOff.dex)

/-- Terminal acceptance has no feed fields, parser premise, or matcher-slot premise. -/
structure Terminal (vData : Ptr) (perc mkt : AccountView) (s : SvmState) : Prop
    extends MarketValid vData perc mkt s where
  status : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∨
    s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED

theorem pvDepositPairAligned_exists_of_terminal
    {vData ammData : Ptr} {perc mkt feed : AccountView} {curSlot curTs : UInt64} {s : SvmState}
    (h : Terminal vData perc mkt s) :
    pvDepositPairAligned vData ammData perc mkt feed curSlot curTs true s = .ok () s := by
  have ho := key_ok h.owner
  have hd := key_ok h.dex
  have hm : s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET := by
    simpa only [MktOff.magic, Market.magicOff, UInt64.add_zero] using h.magic
  rcases h.status with hs | hs
  all_goals
    simp only [pvDepositPairAligned, PercolatorVault.requireNonDup, AccountView.dataLen,
      loadU8, loadU32, rawLoadU8, rawLoadU32, rawLoadU64,
      Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
      h.nonDup, h.len, hm, ho, hd, hs,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true,
      ↓reduceIte, UInt64.add_zero, MktOff.magic, Market.magicOff,
      Bool.or_true, Bool.true_or, SolanaM.bind, SolanaM.pure]

/-- Read-level active acceptance. The lookup is read-only. Its returned slot must be in bounds.
    `fit` excludes overflow of the checked confidence multiplication and division. -/
structure ActiveAligned (vData ammData : Ptr) (perc mkt feed : AccountView)
    (curSlot curTs : UInt64) (allowTerminal : Bool) (s : SvmState) (slot price conf : UInt64) : Prop
    extends MarketValid vData perc mkt s where
  status : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE
  feedNonDup : s.readU8 feed = ABI.nonDupMarker
  fresh : allowTerminal = false → s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot) = curSlot
  count : let n := (s.readU8 (ammData + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64
    1 ≤ n ∧ n ≤ MAX_LEGS
  found : OracleAmmMatcher.findAmmMarketSlotLoop ammData
    (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) 0
    (s.readU8 (ammData + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 s = .ok slot s
  slotBound : slot < (s.readU8 (ammData + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64
  nonCustom : s.readU8 (pvAmmSlotPtr ammData slot + OracleAmmMatcher.AmmSlotOff.feedType) ≠
    OracleAdapter.FEED_CUSTOM
  parsed : let p := pvAmmSlotPtr ammData slot
    OracleAdapter.parseOracleFeed feed (p + OracleAmmMatcher.AmmSlotOff.feedAccount)
      (p + OracleAmmMatcher.AmmSlotOff.feedOwner) (p + OracleAmmMatcher.AmmSlotOff.feedId)
      (s.readU8 (p + OracleAmmMatcher.AmmSlotOff.feedType))
      ((s.readU8 (p + OracleAmmMatcher.AmmSlotOff.flags) &&& 1) != 0) false
      (s.readU64 (p + OracleAmmMatcher.AmmSlotOff.maxFeedAge)) curSlot curTs s = .ok (price, conf) s
  fit : floorMulDiv price.toNat
    (s.readU64 (pvAmmSlotPtr ammData slot + OracleAmmMatcher.AmmSlotOff.maxConfBps)).toNat
    BPS_DEN.toNat < 2 ^ 64
  confidence : conf.toNat ≤ floorMulDiv price.toNat
    (s.readU64 (pvAmmSlotPtr ammData slot + OracleAmmMatcher.AmmSlotOff.maxConfBps)).toNat BPS_DEN.toNat
  mark : s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice) = price


theorem pvDepositPairAligned_exists_of_active_aligned
    {vData ammData : Ptr} {perc mkt feed : AccountView} {curSlot curTs slot price conf : UInt64}
    {allowTerminal : Bool} {s : SvmState}
    (h : ActiveAligned vData ammData perc mkt feed curSlot curTs allowTerminal s slot price conf)
    (markMem : inAccMem (AccountView.dataPtr mkt + MktOff.markPrice) 8) (room : StackRoom s 8) :
    ∃ t, pvDepositPairAligned vData ammData perc mkt feed curSlot curTs allowTerminal s = .ok () t ∧
      LocalStackRun 8 s t := by
  obtain ⟨c, t, mul, val, frame⟩ := mulDiv64_local (by decide : BPS_DEN ≠ 0) h.fit room
  have hc : conf ≤ c := UInt64.le_iff_toNat_le.mpr (by
    rw [val]
    exact h.confidence)
  have hm := (frame.readU64 markMem).trans h.mark
  have tail : (Math.mulDiv64 price
      (s.readU64 (pvAmmSlotPtr ammData slot + OracleAmmMatcher.AmmSlotOff.maxConfBps)) BPS_DEN >>= fun c => do
        SolanaM.require (conf <= c) OracleAdapter.OErr.feedWideConf
        SolanaM.require ((← loadU64 (AccountView.dataPtr mkt) MktOff.markPrice) == price)
          VErr.spotDiverged) s = .ok () t := by
    rw [bind_ok mul]
    simp only [hc, decide_true, SolanaM.require, Bind.bind, SolanaM.bind, SolanaM.pure,
      loadU64, rawLoadU64, hm, beq_self_eq_true, ↓reduceIte]
  refine ⟨t, ?_, frame⟩
  have ho := key_ok h.owner
  have hd := key_ok h.dex
  have hmagic : s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET := by
    simpa only [MktOff.magic, Market.magicOff, UInt64.add_zero] using h.magic
  have hn := h.count
  have hf := h.found
  have hp := h.parsed
  have ht := h.nonCustom
  dsimp only [pvAmmSlotPtr] at hp ht tail
  cases allowTerminal
  all_goals
    have hs := h.status
    have fresh := h.fresh
    simp only [pvDepositPairAligned, PercolatorVault.requireNonDup, AccountView.dataLen,
      loadU8, loadU32, loadU64, rawLoadU8, rawLoadU32, rawLoadU64,
      Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
      h.nonDup, h.feedNonDup, h.len, hmagic, ho, hd, hs, hf, hp,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, beq_self_eq_true,
      ↓reduceIte, UInt64.add_zero, MktOff.magic, Market.magicOff,
      show (STATUS_ACTIVE == STATUS_WINDDOWN || STATUS_ACTIVE == STATUS_RESOLVED) = false from rfl,
      hn.1, hn.2, decide_true, Bool.and_self, h.slotBound, bne_iff_ne.mpr ht,
      fresh] at *
    exact tail


/-- A matching entry in `allowedMarkets` constructively produces an in-bounds lookup result. -/
theorem findAmmMarketSlotLoop_exists {d mid count idx : UInt64} {s : SvmState}
    (hit : ∃ j : UInt64, idx ≤ j ∧ j < count ∧
      s.readU64 (d + (OracleAmmMatcher.AmmOff.allowedMarkets + j * 8)) = mid) :
    ∃ slot, OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count s = .ok slot s ∧ slot < count := by
  generalize he : count.toNat - idx.toNat = fuel
  induction fuel using Nat.strongRecOn generalizing idx with
  | ind fuel ih =>
    obtain ⟨j, hij, hj, hv⟩ := hit
    have hi : idx < count := UInt64.lt_of_le_of_lt hij hj
    rw [OracleAmmMatcher.findAmmMarketSlotLoop]
    simp only [hi, ↓reduceDIte, loadU64, rawLoadU64, Bind.bind, SolanaM.bind]
    by_cases hm : s.readU64 (d + (OracleAmmMatcher.AmmOff.allowedMarkets + idx * 8)) = mid
    · exact ⟨idx, by simp only [hm, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure], hi⟩
    · have hin : (idx + 1).toNat = idx.toNat + 1 := by
        apply u64_add_toNat_noWrap
        have hc := count.toNat_lt
        have hi' := UInt64.lt_iff_toNat_lt.mp hi
        change idx.toNat + 1 < 2 ^ 64
        omega
      have hne : idx ≠ j := by
        intro e
        exact hm (e ▸ hv)
      have hit' : ∃ j : UInt64, idx + 1 ≤ j ∧ j < count ∧
          s.readU64 (d + (OracleAmmMatcher.AmmOff.allowedMarkets + j * 8)) = mid := by
        refine ⟨j, UInt64.le_iff_toNat_le.mpr ?_, hj, hv⟩
        have hle := UInt64.le_iff_toNat_le.mp hij
        have hn : idx.toNat ≠ j.toNat := fun e => hne (UInt64.toNat_inj.mp e)
        rw [hin]
        omega
      have smaller : count.toNat - (idx + 1).toNat < fuel := by
        have hi' := UInt64.lt_iff_toNat_lt.mp hi
        rw [hin]
        omega
      obtain ⟨slot, run, bound⟩ := ih _ smaller hit' rfl
      exact ⟨slot, by simpa only [hm, beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte] using run, bound⟩

/-- Every pair supplies active read-level acceptance or an enabled terminal skip. -/
def PairAccepted (vData ammData : Ptr) (perc mkt feed : AccountView) (curSlot curTs : UInt64)
    (allowTerminal : Bool) (s : SvmState) : Prop :=
  (∃ slot price conf, ActiveAligned vData ammData perc mkt feed curSlot curTs allowTerminal s slot price conf ∧
    inAccMem (AccountView.dataPtr mkt + MktOff.markPrice) 8) ∨
  (allowTerminal = true ∧ Terminal vData perc mkt s)

private theorem pair_exists {vData ammData : Ptr} {perc mkt feed : AccountView} {curSlot curTs : UInt64}
    {allowTerminal : Bool} {s : SvmState}
    (h : PairAccepted vData ammData perc mkt feed curSlot curTs allowTerminal s) (room : StackRoom s 8) :
    ∃ t, pvDepositPairAligned vData ammData perc mkt feed curSlot curTs allowTerminal s = .ok () t ∧
      LocalStackRun 8 s t := by
  rcases h with ⟨slot, price, conf, h, mem⟩ | ⟨rfl, h⟩
  · exact pvDepositPairAligned_exists_of_active_aligned h mem room
  · exact ⟨s, pvDepositPairAligned_exists_of_terminal h, LocalStackRun.refl s 8⟩

/-- Includes the final cursor advance, which the runtime performs even on the last pair. -/
def Cursors (cur : AccountView) : List AccountView → SvmState → Prop
  | [], _ => True
  | m :: ms, s => cur = m ∧ inAccMem m 88 ∧ ∃ nxt, AccountView.nextCursor m s = .ok nxt s ∧ Cursors nxt ms s

/-- Pointwise acceptance with equal market/feed list lengths. -/
def AllPairs (P : AccountView → AccountView → Prop) : List AccountView → List AccountView → Prop
  | [], [] => True
  | m :: ms, f :: fs => P m f ∧ AllPairs P ms fs
  | _, _ => False

/-- Arbitrary `k`, with the exact stack-only frame and an eight-byte budget per active pair.
    Acceptance is stable under prior local stack allocations. No pair or guard run is assumed. -/
theorem pvDepositPairsLoop_exists (k : Nat) (mkts feeds : List AccountView)
    {vData ammData : Ptr} {perc : AccountView} {mktStart feedStart curSlot curTs : UInt64}
    {allowTerminal : Bool} {s : SvmState}
    (hm : mkts.length = k) (hf : feeds.length = k) (bound : k < 2 ^ 64)
    (markets : ∀ j t, LocalStackRun j s t → Cursors mktStart mkts t)
    (oracles : ∀ j t, LocalStackRun j s t → Cursors feedStart feeds t)
    (pairs : ∀ j t, LocalStackRun j s t →
      AllPairs (fun m f => PairAccepted vData ammData perc m f curSlot curTs allowTerminal t) mkts feeds)
    (room : StackRoom s (8 * k)) :
    ∃ t, pvDepositPairsLoop vData ammData perc mktStart feedStart (UInt64.ofNat k)
      curSlot curTs allowTerminal s = .ok () t ∧ LocalStackRun (8 * k) s t := by
  induction k generalizing mkts feeds mktStart feedStart s with
  | zero =>
    have hz : mkts = [] := List.length_eq_zero_iff.mp hm
    have fz : feeds = [] := List.length_eq_zero_iff.mp hf
    subst mkts
    subst feeds
    refine ⟨s, ?_, LocalStackRun.refl s 0⟩
    rw [pvDepositPairsLoop]
    rfl
  | succ k ih =>
    cases mkts with
    | nil => simp at hm
    | cons m ms =>
      cases feeds with
      | nil => simp at hf
      | cons f fs =>
        have hp := pairs 0 s (LocalStackRun.refl s 0)
        obtain ⟨t, run, frame⟩ := pair_exists hp.1 (room.mono (by omega))
        obtain ⟨em, mm, mn, nextM, _⟩ := markets 8 t frame
        obtain ⟨ef, fm, fn, nextF, _⟩ := oracles 8 t frame
        have markets' : ∀ j u, LocalStackRun j t u → Cursors mn ms u := by
          intro j u h
          have all := markets (8 + j) u (frame.trans h)
          rcases all with ⟨_, _, nxt, hn, ht⟩
          have eqn : AccountView.nextCursor m u = .ok mn u := h.nextCursor mm nextM
          rw [eqn] at hn
          cases hn
          exact ht
        have oracles' : ∀ j u, LocalStackRun j t u → Cursors fn fs u := by
          intro j u h
          have all := oracles (8 + j) u (frame.trans h)
          rcases all with ⟨_, _, nxt, hn, ht⟩
          have eqn : AccountView.nextCursor f u = .ok fn u := h.nextCursor fm nextF
          rw [eqn] at hn
          cases hn
          exact ht
        obtain ⟨u, rest, framed⟩ := ih ms fs (by simpa using hm) (by simpa using hf) (by omega)
          markets' oracles'
          (fun j u h => (pairs (8 + j) u (frame.trans h)).2)
          (frame.step.room_after (room.mono (by omega)))
        refine ⟨u, ?_, (frame.trans framed).mono (by omega)⟩
        have pos : UInt64.ofNat (k + 1) > 0 := by
          apply UInt64.lt_iff_toNat_lt.mpr
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]
          simp only [UInt64.toNat_zero]
          omega
        have sub : UInt64.ofNat (k + 1) - 1 = UInt64.ofNat k := by
          apply UInt64.toNat_inj.mp
          have le : (1 : UInt64) ≤ UInt64.ofNat (k + 1) := by
            apply UInt64.le_iff_toNat_le.mpr
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]
            change 1 ≤ k + 1
            omega
          rw [UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound,
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
          rfl
        rw [pvDepositPairsLoop]
        simp only [pos, ↓reduceDIte]
        rw [em, ef, bind_ok run, bind_ok nextM, bind_ok nextF, sub]
        exact rest


/-- Account chain ending at the matcher, including the last market's cursor advance. -/
def AccountPath (cur stop : AccountView) : List AccountView → SvmState → Prop
  | [], _ => cur = stop
  | m :: ms, s => cur = m ∧ inAccMem m 88 ∧
    ∃ nxt, AccountView.nextCursor m s = .ok nxt s ∧ AccountPath nxt stop ms s

theorem AccountPath.cursors {cur stop : AccountView} {ms : List AccountView} {s : SvmState}
    (h : AccountPath cur stop ms s) : Cursors cur ms s := by
  induction ms generalizing cur with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨rfl, mem, nxt, next, path⟩ := h
    exact ⟨rfl, mem, nxt, next, ih path⟩

theorem Cursors.local_frame {j : Nat} {s t : SvmState} (h : LocalStackRun j s t)
    {cur : AccountView} {ms : List AccountView} (hc : Cursors cur ms s) : Cursors cur ms t := by
  induction ms generalizing cur with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨rfl, mem, nxt, next, path⟩ := hc
    exact ⟨rfl, mem, nxt, h.nextCursor mem next, ih path⟩

theorem pvSkipAccounts_exists {cur stop : AccountView} {ms : List AccountView} {s : SvmState}
    (h : AccountPath cur stop ms s) (bound : ms.length < 2 ^ 64) :
    pvSkipAccounts cur (UInt64.ofNat ms.length) s = .ok stop s := by
  induction ms generalizing cur with
  | nil =>
    change cur = stop at h
    subst stop
    rw [pvSkipAccounts]
    rfl
  | cons m ms ih =>
    obtain ⟨rfl, _, nxt, next, path⟩ := h
    have pos : UInt64.ofNat (ms.length + 1) > 0 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using bound)]
      simp
    have sub : UInt64.ofNat (ms.length + 1) - 1 = UInt64.ofNat ms.length := by
      rw [UInt64.ofNat_add]
      exact UInt64.add_sub_cancel _ _
    rw [pvSkipAccounts]
    simp only [List.length_cons, pos, ↓reduceDIte]
    rw [bind_ok next, sub]
    exact ih path (by
      simp only [List.length_cons] at bound
      omega)

private theorem clock_local (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, OracleAdapter.getClockSlotAndTs s = .ok (s.slot, s.unixTimestamp) t ∧ LocalStackRun 40 s t := by
  obtain ⟨t, run, step, frame⟩ :=
    Percolator.Verify.TypedReduceOnlyForwardPrefix.getClockSlotAndTs_exists s room align
  have above : t.stackSp = s.stackSp - 40 ∧
      ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
    unfold OracleAdapter.getClockSlotAndTs at run
    svm_symexec run
    constructor
    · subst hs₁
      unfold sysGetClock at hclock
      split at hclock
      · cases hclock
        exact hbuf
      · split at hclock
        · cases hclock
        · cases hclock
          exact hbuf
    · intro x hx
      apply hframe.mem
      have hb := buf.toNat_lt
      have hxlt := x.toNat_lt
      unfold SymExec.WSpan
      omega
  have r40 : 40 ≤ s.stackSp.toNat := by
    have := room.1
    omega
  refine ⟨t, run, frame, (clk_pl s _ t r40 run).1, step, above.2, ?_⟩
  intro ha
  rw [above.1, u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) r40]
  change (s.stackSp.toNat - 40) % 8 = 0
  omega

/-- Immutable open-vault header and matcher authentication, independent of the feed payloads. -/
structure OpenHeader (vData : Ptr) (pfl amm : AccountView) (s : SvmState) : Prop where
  openIm : s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) ≠ 0
  nonDup : s.readU8 amm = ABI.nonDupMarker
  key : readPubkey s (AccountView.keyPtr amm) = readPubkey s (AccountView.dataPtr pfl + PflOff.matcherCtx)
  owner : readPubkey s (AccountView.ownerPtr amm) = readPubkey s (vData + PvOff.allowedMatcherProg)
  len : s.readU64 (amm + ABI.accDataLenOffset) = OracleAmmMatcher.AmmOff.size
  magic : s.readU32 (AccountView.dataPtr amm) = MAGIC_MRET

theorem pvCheckDepositSpotAligned_exists (k : Nat) (mkts feeds : List AccountView)
    {vData ctx : Ptr} {pfl perc amm : AccountView} {mktStart feedStart : UInt64} {s : SvmState}
    {allowTerminal : Bool}
    (hm : mkts.length = k) (hf : feeds.length = k) (bound : k ≤ MAX_LEGS.toNat)
    (header : OpenHeader vData pfl amm s)
    (ctx0 : s.readU64 ctx = mktStart) (ctx16 : s.readU64 (ctx + 16) = UInt64.ofNat k)
    (path : AccountPath mktStart amm mkts s)
    (next : AccountView.nextCursor amm s = .ok feedStart s)
    (oracles : Cursors feedStart feeds s)
    (pairs : ∀ j t, LocalStackRun j s t →
      AllPairs (fun m f => PairAccepted vData (AccountView.dataPtr amm) perc m f
        s.slot s.unixTimestamp allowTerminal t) mkts feeds)
    (room : StackRoom s (41 + 8 * k)) (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, pvCheckDepositSpotAligned vData pfl perc ctx allowTerminal s = .ok () t ∧
      LocalStackRun (40 + 8 * k) s t := by
  have small : k < 2 ^ 64 := by
    change k ≤ 8 at bound
    omega
  have skip := pvSkipAccounts_exists path (by omega)
  rw [hm] at skip
  obtain ⟨t, clock, frame⟩ := clock_local s (room.mono (by omega)) align
  obtain ⟨u, loop, framed⟩ := pvDepositPairsLoop_exists k mkts feeds hm hf small
    (fun j u h => path.cursors.local_frame (frame.trans h))
    (fun j u h => oracles.local_frame (frame.trans h))
    (fun j u h => pairs (40 + j) u (frame.trans h))
    (frame.step.room_after (room.mono (by omega)))
  refine ⟨u, ?_, frame.trans framed⟩
  have hk := key_ok header.key
  have ho := key_ok header.owner
  simp only [pvCheckDepositSpotAligned, loadU64, loadU32, rawLoadU64, rawLoadU32,
    PercolatorVault.requireNonDup, rawLoadU8, AccountView.dataLen,
    Bind.bind, SolanaM.bind, SolanaM.pure, SolanaM.require,
    UInt64.add_zero, bne_iff_ne.mpr header.openIm, ↓reduceIte, ctx0, ctx16, skip,
    header.nonDup, beq_self_eq_true, hk, ho, header.len, header.magic, next, clock]
  exact loop

/-- A flat vault skips all accounts, clock access, oracle parsing, and stack allocation. -/
theorem pvCheckDepositSpotAligned_exists_of_flat
    {vData ctx : Ptr} {pfl perc : AccountView} {allowTerminal : Bool} {s : SvmState}
    (flat : s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) = 0) :
    pvCheckDepositSpotAligned vData pfl perc ctx allowTerminal s = .ok () s ∧ LocalStackRun 0 s s := by
  constructor
  · simp only [pvCheckDepositSpotAligned, loadU64, rawLoadU64, Bind.bind, SolanaM.bind,
      flat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
  · exact LocalStackRun.refl s 0


private theorem withdraw_geometry (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 8) :
    let q := UInt64.ofNat k
    let n : UInt64 := 12 + 2 * q
    (n > 11) = (q > 0) ∧ n ≥ 11 + q ∧
      ((n - 1 ≥ 13 && ((n - 1 - 11) &&& 1) == 0) = true) ∧ (n - 1 - 11) >>> 1 = q := by
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/-- Construct the full withdrawal safety contract for `n = 12 + 2k` accounts.
    The immutable read-level premises hold across the pending-share update allowed by the caller.
    In particular, `aligned` is derived here, rather than supplied as an execution assumption. -/
theorem withdrawSafety_of_spot_aligned (a : Accs) (mkts feeds : List AccountView) (n : UInt64) (s : SvmState)
    {amm feedStart : AccountView}
    (lo : 1 ≤ mkts.length) (hi : mkts.length ≤ MAX_LEGS.toNat) (hf : feeds.length = mkts.length)
    (hn : n = 12 + 2 * UInt64.ofNat mkts.length)
    (header : ∀ w, MemStackOr s w (fun x => inSpan
      (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      OpenHeader (AccountView.dataPtr a.vault) a.vaultPfl amm w)
    (pflKey : ∀ w, MemStackOr s w (fun x => inSpan
      (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      readPubkey w (AccountView.keyPtr a.vaultPfl) =
        readPubkey w (AccountView.dataPtr a.vault + PvOff.vaultPortfolio))
    (pflLen : ∀ w, MemStackOr s w (fun x => inSpan
      (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size)
    (path : ∀ w, MemStackOr s w (fun x => inSpan
      (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      AccountPath (trailStartOf mkts) amm mkts w)
    (next : ∀ w, MemStackOr s w (fun x => inSpan
      (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      AccountView.nextCursor amm w = .ok feedStart w)
    (oracles : ∀ w, MemStackOr s w (fun x => inSpan
      (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) → Cursors feedStart feeds w)
    (pairs : ∀ w, MemStackOr s w (fun x => inSpan
      (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) → Plain s w →
      ∀ j t, LocalStackRun j w t →
        AllPairs (fun m f => PairAccepted (AccountView.dataPtr a.vault) (AccountView.dataPtr amm)
          a.percProg m f w.slot w.unixTimestamp true t) mkts feeds) : WithdrawSafety a mkts n s := by
  have hi8 : mkts.length ≤ 8 := hi
  have geom := withdraw_geometry mkts.length lo hi8
  dsimp only at geom
  rw [← hn] at geom
  constructor
  · intro w f
    have key := key_ok (pflKey w f)
    have len := pflLen w f
    have openIm := (header w f).openIm
    simp only [pvDepositMktCount, key, Bind.bind, SolanaM.bind, SolanaM.require,
      SolanaM.pure, AccountView.dataLen, loadU64, rawLoadU64, len,
      beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr openIm, Bool.false_eq_true, geom.2.2.1,
      Pure.pure, geom.2.2.2]
  · exact geom.1
  · exact geom.2.1
  · intro w f
    simp only [beq_eq_false_iff_ne.mpr (header w f).openIm, Bool.false_eq_true, ↓reduceIte]
  · intro w ctx f _ hc0 _ hc16 room align
    obtain ⟨t, run, frame⟩ := pvCheckDepositSpotAligned_exists mkts.length mkts feeds rfl hf hi
      (header w f) (by simpa only [UInt64.add_zero] using hc0) hc16 (path w f)
      (next w f) (oracles w f) (pairs w f (by assumption)) (room.mono (by omega)) align
    exact ⟨t, run, frame.mono (by omega)⟩


/-- Two serialized market accounts, an authenticated matcher, one live Pyth feed, and a zeroed feed.
    Keys and owners are pinned to the all-zero public key. Only the active market needs an allowed slot. -/
private def witnessMem (p : Ptr) : UInt8 :=
  if p == 0x400000301 then 64 else
  if p == 0x400000304 then 4 else
  if p == 0x400000310 then 2 else
  if p == 0x4000004c0 then 1 else
  if p == 0x400004000 then 255 else
  if p == 0x400004050 then 208 else
  if p == 0x400004051 then 1 else
  if p == 0x400004058 then 77 else
  if p == 0x400004059 then 75 else
  if p == 0x40000405a then 84 else
  if p == 0x40000405b then 80 else
  if p == 0x4000040a8 then 64 else
  if p == 0x4000040a9 then 66 else
  if p == 0x4000040aa then 15 else
  if p == 0x400006a30 then 255 else
  if p == 0x400006a80 then 208 else
  if p == 0x400006a81 then 1 else
  if p == 0x400006a88 then 77 else
  if p == 0x400006a89 then 75 else
  if p == 0x400006a8a then 84 else
  if p == 0x400006a8b then 80 else
  if p == 0x400006a8c then 1 else
  if p == 0x400006a90 then 1 else
  if p == 0x400009460 then 255 else
  if p == 0x4000094b0 then 64 else
  if p == 0x4000094b1 then 7 else
  if p == 0x4000094b8 then 77 else
  if p == 0x4000094b9 then 82 else
  if p == 0x4000094ba then 69 else
  if p == 0x4000094bb then 84 else
  if p == 0x400009561 then 1 else
  if p == 0x400009638 then 1 else
  if p == 0x40000c400 then 255 else
  if p == 0x40000c450 then 133 else
  if p == 0x40000c458 then 34 else
  if p == 0x40000c459 then 241 else
  if p == 0x40000c45a then 35 else
  if p == 0x40000c45b then 99 else
  if p == 0x40000c45c then 157 else
  if p == 0x40000c45d then 126 else
  if p == 0x40000c45e then 244 else
  if p == 0x40000c45f then 205 else
  if p == 0x40000c480 then 1 else
  if p == 0x40000c4a1 then 1 else
  0

private def witness : SvmState := { mem := witnessMem, stackSp := 4096 }

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance

private theorem witness_market {j : Nat} {w : SvmState} (h : LocalStackRun j witness w)
    (m : AccountView) (hm : m = 0x400004000 ∨ m = 0x400006a30) :
    MarketValid 0x400000058 0x400002000 m w := by
  rcases hm with rfl | rfl
  all_goals
    constructor
    · rw [h.readU8 (by decide +kernel)]
      decide +kernel
    · rw [h.readPubkey (by decide +kernel), h.readPubkey (by decide +kernel)]
      decide +kernel
    · rw [h.readU64 (by decide +kernel)]
      decide +kernel
    · rw [h.readU32 (by decide +kernel)]
      decide +kernel
    · rw [h.readPubkey (by decide +kernel), h.readPubkey (by decide +kernel)]
      decide +kernel

private theorem witness_terminal {j : Nat} {w : SvmState} (h : LocalStackRun j witness w) :
    Terminal 0x400000058 0x400002000 0x400006a30 w := by
  refine ⟨witness_market h _ (Or.inr rfl), Or.inl ?_⟩
  rw [h.readU8 (by decide +kernel)]
  decide +kernel

private theorem witness_active {j : Nat} {w : SvmState} (h : LocalStackRun j witness w) :
    ActiveAligned 0x400000058 0x4000094b8 0x400002000 0x400004000 0x40000c400
      0 0 true w 0 1000000 0 := by
  have r8 (p : Ptr) (mem : inAccMem p 1) := h.readU8 mem
  have r32 (p : Ptr) (mem : inAccMem p 4) := h.readU32 mem
  have r64 (p : Ptr) (mem : inAccMem p 8) := h.readU64 mem
  have rk (p : Ptr) (mem : inAccMem p 32) := h.readPubkey mem
  refine ⟨witness_market h _ (Or.inl rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r8 _ (by decide +kernel)]
    decide +kernel
  · rw [r8 _ (by decide +kernel)]
    decide +kernel
  · intro impossible
    cases impossible
  · rw [r8 _ (by decide +kernel)]
    decide +kernel
  · rw [r64 _ (by decide +kernel), r8 _ (by decide +kernel)]
    have mid : witness.readU64 (AccountView.dataPtr 0x400004000 + MktOff.marketId) = 0 := by decide +kernel
    have cnt : (witness.readU8 (0x4000094b8 + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 = 1 := by
      decide +kernel
    rw [mid, cnt, OracleAmmMatcher.findAmmMarketSlotLoop]
    simp only [show (0 : UInt64) < 1 from by decide +kernel, ↓reduceDIte]
    have allowed : w.readU64 (0x4000094b8 + (OracleAmmMatcher.AmmOff.allowedMarkets + 0 * 8)) = 0 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    simp only [loadU64, rawLoadU64, allowed, Bind.bind, SolanaM.bind, beq_self_eq_true,
      ↓reduceIte, Pure.pure, SolanaM.pure]
  · rw [r8 _ (by decide +kernel)]
    decide +kernel
  · rw [r8 _ (by decide +kernel)]
    decide +kernel
  · dsimp only
    have ft : w.readU8 (pvAmmSlotPtr 0x4000094b8 0 + OracleAmmMatcher.AmmSlotOff.feedType) = 1 := by
      rw [r8 _ (by decide +kernel)]
      decide +kernel
    have flags : w.readU8 (pvAmmSlotPtr 0x4000094b8 0 + OracleAmmMatcher.AmmSlotOff.flags) = 0 := by
      rw [r8 _ (by decide +kernel)]
      decide +kernel
    have age : w.readU64 (pvAmmSlotPtr 0x4000094b8 0 + OracleAmmMatcher.AmmSlotOff.maxFeedAge) = 0 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    have key := key_ok (p := AccountView.keyPtr 0x40000c400)
      (q := pvAmmSlotPtr 0x4000094b8 0 + OracleAmmMatcher.AmmSlotOff.feedAccount)
      (by rw [rk _ (by decide +kernel), rk _ (by decide +kernel)]
          decide +kernel)
    have owner := key_ok (p := AccountView.ownerPtr 0x40000c400)
      (q := pvAmmSlotPtr 0x4000094b8 0 + OracleAmmMatcher.AmmSlotOff.feedOwner)
      (by rw [rk _ (by decide +kernel), rk _ (by decide +kernel)]
          decide +kernel)
    have len : w.readU64 (0x40000c400 + ABI.accDataLenOffset) = 133 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    have disc : w.readU64 (AccountView.dataPtr 0x40000c400 + 0) = OracleAdapter.DISC_PYTH_V2 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    have ver : w.readU8 (AccountView.dataPtr 0x40000c400 + OracleAdapter.PythOff.verLevel) = 1 := by
      rw [r8 _ (by decide +kernel)]
      decide +kernel
    have price : w.readU64 (AccountView.dataPtr 0x40000c400 + OracleAdapter.PythOff.price) = 1 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    have conf : w.readU64 (AccountView.dataPtr 0x40000c400 + OracleAdapter.PythOff.conf) = 0 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    have expo : w.readU32 (AccountView.dataPtr 0x40000c400 + OracleAdapter.PythOff.expo) = 0 := by
      rw [r32 _ (by decide +kernel)]
      decide +kernel
    have time : w.readU64 (AccountView.dataPtr 0x40000c400 + OracleAdapter.PythOff.publishTime) = 0 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    have slot : w.readU64 (AccountView.dataPtr 0x40000c400 + OracleAdapter.PythOff.postedSlot) = 0 := by
      rw [r64 _ (by decide +kernel)]
      decide +kernel
    rw [ft, flags, age]
    unfold OracleAdapter.parseOracleFeed
    simp only [UInt64.add_zero] at disc
    simp [key, owner, AccountView.dataLen, loadU64, loadU32, loadU8,
      rawLoadU64, rawLoadU32, rawLoadU8, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
      SolanaM.require, len, disc, ver, price, conf, expo, time, slot,
      OracleAdapter.FEED_CUSTOM, OracleAdapter.FEED_PYTH_V2, OracleAdapter.PythOff.minSize,
      show OracleAdapter.pow10Loop 1 6 = 1000000 from by decide +kernel, MAX_PRICE]
  · rw [r64 _ (by decide +kernel)]
    decide +kernel
  · rw [r64 _ (by decide +kernel)]
    decide +kernel
  · rw [r64 _ (by decide +kernel)]
    decide +kernel


private theorem witness_next (m : AccountView) (sz : UInt64)
    (nd : witness.readU8 m = ABI.nonDupMarker)
    (len : witness.readU64 (m + ABI.accDataLenOffset) = sz) :
    AccountView.nextCursor m witness =
      .ok (m + ((sz + ABI.accStrideRoundAdd) &&& ABI.align8Mask)) witness := by
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind,
    nd, len, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]

private theorem witness_path :
    AccountPath 0x400004000 0x400009460 [0x400004000, 0x400006a30] witness := by
  refine ⟨rfl, by decide +kernel, 0x400006a30, ?_, rfl, by decide +kernel, 0x400009460, ?_, rfl⟩
  · exact witness_next _ 464 (by decide +kernel) (by decide +kernel)
  · exact witness_next _ 464 (by decide +kernel) (by decide +kernel)

private theorem witness_oracles : Cursors 0x40000c400 [0x40000c400, 0x40000ece8] witness := by
  refine ⟨rfl, by decide +kernel, 0x40000ece8, ?_, rfl, by decide +kernel, 0x40000ecf0, ?_, trivial⟩
  · exact witness_next _ 133 (by decide +kernel) (by decide +kernel)
  · have nd : witness.readU8 0x40000ece8 = 0 := by decide +kernel
    simp only [AccountView.nextCursor, rawLoadU8, Bind.bind, SolanaM.bind, nd,
      show ((0 : UInt8) == ABI.nonDupMarker) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
    rfl

private theorem witness_header : OpenHeader 0x400000058 0x400000400 0x400009460 witness := by
  constructor
  all_goals decide +kernel

private theorem witness_pairs (j : Nat) (w : SvmState) (h : LocalStackRun j witness w) :
    AllPairs (fun m f => PairAccepted 0x400000058 0x4000094b8 0x400002000 m f 0 0 true w)
      [0x400004000, 0x400006a30] [0x40000c400, 0x40000ece8] := by
  exact ⟨Or.inl ⟨0, 1000000, 0, witness_active h, by decide +kernel⟩,
    Or.inr ⟨rfl, witness_terminal h⟩, trivial⟩

/-- Concrete `k = 2` non-vacuity: an active aligned Pyth market followed by WINDDOWN with an entirely
    zeroed feed account. Both the general loop and the whole open-vault guard construct successful runs. -/
theorem two_market_active_winddown_dead_feed_witness :
    ∃ s t u : SvmState,
      s.readU64 (AccountView.dataPtr 0x400000400 + PflOff.totalIm) = 1 ∧
      s.readU8 (AccountView.dataPtr 0x400004000 + MktOff.status) = STATUS_ACTIVE ∧
      s.readU8 (AccountView.dataPtr 0x400006a30 + MktOff.status) = STATUS_WINDDOWN ∧
      (∀ i : Fin 88, s.mem (0x40000ece8 + UInt64.ofNat i.val) = 0) ∧
      pvDepositPairsLoop 0x400000058 0x4000094b8 0x400002000 0x400004000 0x40000c400
        2 0 0 true s = .ok () t ∧ LocalStackRun 16 s t ∧
      pvCheckDepositSpotAligned 0x400000058 0x400000400 0x400002000 0x400000300 true s = .ok () u ∧
      LocalStackRun 56 s u := by
  obtain ⟨t, loop, loopFrame⟩ := pvDepositPairsLoop_exists 2
    [0x400004000, 0x400006a30] [0x40000c400, 0x40000ece8] rfl rfl (by decide)
    (fun _ _ h => witness_path.cursors.local_frame h)
    (fun _ _ h => witness_oracles.local_frame h) witness_pairs
    (by exact ⟨by decide, by decide⟩)
  obtain ⟨u, guard, guardFrame⟩ := pvCheckDepositSpotAligned_exists
    (ctx := 0x400000300) 2
    [0x400004000, 0x400006a30] [0x40000c400, 0x40000ece8] rfl rfl (by decide)
    witness_header (by decide +kernel) (by decide +kernel) witness_path
    (witness_next _ 1856 (by decide +kernel) (by decide +kernel)) witness_oracles witness_pairs
    (by exact ⟨by decide, by decide⟩) (by decide)
  exact ⟨witness, t, u, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, loop, loopFrame, guard, guardFrame⟩

end Percolator.Verify.TypedVaultSpotAlignedSufficiency

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultSpotAlignedSufficiency."

