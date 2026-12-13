import Percolator.Verify.TypedChainSums
import Percolator.Verify.TypedTradeWire2

namespace Percolator.Verify.TypedPortfolioSumsT2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs Percolator
open LeanSVM.Math
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedLiqPhases
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedKernelInvPfl

private theorem include_key {p d key : Pubkey} {db : AccountDb} {keys : List Pubkey}
    (nd : keys.Nodup) (cover : ∀ k a, PortfolioAt p d db k a → k ∈ keys) :
    ∃ ks : List Pubkey, ks.Nodup ∧ key ∈ ks ∧ (∀ k, k ∈ keys → k ∈ ks) ∧
      sumListMap (portfolioCreditAt p d db) ks = sumListMap (portfolioCreditAt p d db) keys := by
  classical
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, fun _ h => h, rfl⟩
  · have zero : portfolioCreditAt p d db key = 0 := by
      unfold portfolioCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsPflAcct p a ∧ (pflOf a).dex = d) :=
          fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun _ h => List.mem_cons_of_mem _ h, by simp [sumListMap, zero]⟩

/-- Two changed credits, including the coincident-key case without double counting. -/
theorem PortfolioSums.of_two_update {p d k1 k2 : Pubkey} {db post : AccountDb}
    (h : PortfolioSums p db d)
    (cover : ∀ k a, PortfolioAt p d post k a →
      k = k1 ∨ k = k2 ∨ ∃ old, PortfolioAt p d db k old)
    (other : ∀ k, k ≠ k1 → k ≠ k2 → portfolioCreditAt p d post k = portfolioCreditAt p d db k)
    (delta : (dexOf (post.acctOrEmpty d)).totalCapital.toNat + portfolioCreditAt p d db k1 +
        (if k1 = k2 then 0 else portfolioCreditAt p d db k2) =
      (dexOf (db.acctOrEmpty d)).totalCapital.toNat + portfolioCreditAt p d post k1 +
        (if k1 = k2 then 0 else portfolioCreditAt p d post k2)) : PortfolioSums p post d := by
  classical
  by_cases same : k1 = k2
  · subst k2
    apply h.of_single_update (key := k1)
    · intro k a hl
      rcases cover k a hl with eq | eq | old
      · exact Or.inl eq
      · exact Or.inl eq
      · exact Or.inr old
    · exact fun k ne => other k ne ne
    · simpa only [ite_true, Nat.add_zero] using delta
  · obtain ⟨keys, nd, hc, hs⟩ := h
    obtain ⟨ks1, nd1, mem1, inc1, sum1⟩ := include_key (key := k1) nd hc
    have hc1 := fun k a hl => inc1 k (hc k a hl)
    obtain ⟨ks, nd2, mem2, inc2, sum2⟩ := include_key (key := k2) nd1 hc1
    let f := portfolioCreditAt p d db
    let g := portfolioCreditAt p d post
    let mid := fun k => if k = k1 then g k1 else f k
    have u1 := sumListMap_update_nodup f ks k1 (g k1) nd2 (inc2 k1 mem1)
    have u2 := sumListMap_update_nodup mid ks k2 (g k2) nd2 mem2
    have mid2 : mid k2 = f k2 := by simp [mid, Ne.symm same]
    have eq := sumListMap_congr g (fun k => if k = k2 then g k2 else mid k) ks fun k _ => by
      by_cases e2 : k = k2
      · simp [e2]
      · by_cases e1 : k = k1
        · simp [e1, same, mid]
        · simp [e1, e2, mid, other k e1 e2, f, g]
    refine ⟨ks, nd2, fun k a hl => ?_, ?_⟩
    · rcases cover k a hl with e1 | e2 | ⟨old, live⟩
      · exact e1 ▸ inc2 k1 mem1
      · exact e2 ▸ mem2
      · exact inc2 k (hc1 k old live)
    · rw [mid2] at u2
      simp only [same, ite_false] at delta
      change sumListMap mid ks + f k1 = sumListMap f ks + g k1 at u1
      change sumListMap g ks = _
      change sumListMap f ks1 = sumListMap f keys at sum1
      change sumListMap f ks = sumListMap f ks1 at sum2
      dsimp only [f, g] at *
      omega

/-- The fee readback balances the victim credit against the DEX capital debit before CPI. -/
theorem liqFeeBlock_credit {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {cap lock fee : UInt64} {t1 t2 t3 t4 t5 : Ptr} {s t : SvmState}
    (capital : (PortfolioHeader.read s p).capital = cap)
    (locked : (Leg.read s (legPtrAt p i)).lockedMm = lock)
    (bound : fee.toNat ≤ cap.toNat + lock.toNat)
    (run : liqFeeBlock d p (legPtrAt p i) cap lock fee t1 t2 t3 t4 t5 s = .ok () t) :
    (fee = 0 ∧ t = s) ∨ ∃ u : SvmState,
      (Dex.read u d).totalCapital.toNat + fee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (PortfolioHeader.read u p).capital.toNat + (PortfolioHeader.read u p).totalLockedMm.toNat +
        fee.toNat = (PortfolioHeader.read s p).capital.toNat +
          (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t := by
  rcases liqFeeBlock_spec pf hi cap lock fee t1 t2 t3 t4 t5 capital locked bound run with
    zero | ⟨_, u, H, L, ctx, hc, hl, _, hd, _, _, transfer⟩
  · exact Or.inl zero
  · refine Or.inr ⟨u, ?_, ?_, transfer⟩
    · rw [ctx.rd]
      change ((Dex.read s d).totalCapital - fee).toNat + fee.toNat = _
      rw [u64_sub_toNat hd]
      omega
    · rw [ctx.rh, capital]
      have splitFee : (feeFreeOf fee cap).toNat + (fee - feeFreeOf fee cap).toNat = fee.toNat := by
        have le : (feeFreeOf fee cap).toNat ≤ fee.toNat := by
          change (minU fee cap).toNat ≤ fee.toNat
          rw [minU_toNat]
          exact Nat.min_le_left _ _
        rw [u64_sub_toNat le]
        omega
      omega

/-- Opening and closing raw exposure only move capital between free and locked balances. -/
theorem rawLeg_credit {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  cases side
  all_goals simp only [rawLegOp, debitLegRaw, creditLegRaw] at run
  all_goals
    have h := run
    ctx_peel h
    split at h
    all_goals
      ctx_peel h
      obtain ⟨_, _, _, _, finish, lock, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp, → subU64At_sp])) h
      rw [finish.rh]
      exact lock.1

/-- The mode-0 tail preserves victim credit through margin release and leg retirement. -/
theorem liq_mode0_phase_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    (side : UInt8) (raw cur : UInt64) {s t : SvmState} (room : StackRoom s 128)
    (run : mode0Phase m p i side raw cur s = .ok () t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat := by
  have h := run
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, s1, close, h⟩ := (bind_ok_iff ..).mp h
  have q3 : StackStep s s1 64 ∧ Q3 false d m s s1 :=
    IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
      have c := cl3 false d m
      apply IdK.mono
      unfold adlActive proportionalOiForRawU64 deriveAdlU64
      ikunf
      repeat' first
        | exact close_idk3_long pf _ _
        | exact close_idk3_short pf _ _
        | ik3s
        | omega)
  have frame := q3.2.weaken fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id
  have hdr := PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) frame
    fun x hx hm => not_inSpan_of_spansDisjoint pf.mp
      ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩
      (inFieldSpans_inSpan pf.vm (by decide) hm)
  obtain ⟨_, s2, debit, free⟩ := (bind_ok_iff ..).mp h
  have credit := rawLeg_credit (side := none) pf hi
    (q3.1.room_after (need := 40) (room.mono (by omega))) debit
  obtain ⟨_, _, header, _⟩ := TypedTradeWire3.freeLegIfEmpty_pres pf hi free
  simpa only [header, hdr] using credit

private def CreditDelta (d p : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Dex.read s d).totalCapital.toNat =
    (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
      (Dex.read t d).totalCapital.toNat

private theorem fronted_credit {d m p lp : Ptr} (f : Frame d m p lp)
    {pp rp tp ai ret : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pp rp tp ai s = .ok ret t) : CreditDelta d p s t := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeFrontedPnl at h
  ctx_peel h
  generalize (if pp < rp then pp else rp) = fromR at h
  dsimp only at h
  generalize pp - fromR = fromIns at h
  by_cases active : (decide (rp + ai ≥ tp) && decide (pp ≤ tp)) = true
  · simp only [active, ↓reduceIte] at h
    by_cases rpos : fromR > 0
    all_goals
      by_cases ipos : fromIns > 0
      all_goals
        simp only [rpos, ipos, ↓reduceIte] at h
        ctx_peel h
        fin
        unfold CreditDelta
        rw [c.rd, c.rh]
        dsimp only
        u64_arith
  · simp only [active] at h
    fin
    rfl

private theorem winner_credit {d m p lp : Ptr} (f : Frame d m p lp)
    {pp ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pp s = .ok ret t) : CreditDelta d p s t := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeWinnerPnl at h
  split at h
  · fin
    rfl
  ctx_peel h
  split at h
  · fin
    rfl
  split at h
  · ctx_peel h
    fin
    unfold CreditDelta
    rw [c.rd, c.rh]
    dsimp only
    u64_arith
  ctx_peel h
  split at h
  · ctx_peel h
    split at h
    · ctx_peel h
      exact fronted_credit f h
    · bdn capIns u mathRun
      have step := (mulDiv64_step room mathRun).2.2
      have c := c.stackOnly f step.2.1
      have credit := fronted_credit f h
      simpa only [CreditDelta, c.rd, c.rh] using credit
  · fin
    rfl

private theorem firewall_credit {d m p lp : Ptr} (f : Frame d m p lp)
    {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp pp loss ab s = .ok ret t) : CreditDelta d p s t := by
  let pb := minU loss pp
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU (loss - pb - fd) (Leg.read s lp).lockedMm
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s lp).lockedMm then loss - pb - fd
    else (Leg.read s lp).lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, _, lockBound⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨_, _, D2, M2, c, hD2, _, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  bd
  obtain ⟨D3, M3, c, debitBound, hD3, _, _, _, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  unfold CreditDelta
  rw [c.rd, c.rh, hH3, hH2, hD3, hD2]
  dsimp only
  have fdBound := minU_toNat (loss - pb) (PortfolioHeader.read s p).capital
  have ldBound := minU_toNat (loss - pb - fd) (Leg.read s lp).lockedMm
  change fd.toNat = _ at fdBound
  change ld.toNat = _ at ldBound
  have totalBound : ld.toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat := by
    by_cases pos : ld > 0
    · simpa only [hH2] using lockBound pos
    · rw [u64_eq_zero_of_not_pos pos]
      exact Nat.zero_le _
  have addBound : fd.toNat + ld.toNat < 2 ^ 64 := by
    have a : fd.toNat ≤ (loss - pb).toNat := by omega
    have b := u64_sub_toNat a
    have lim := (loss - pb).toNat_lt
    omega
  rw [hD2] at debitBound
  dsimp only at debitBound
  have freeBound : fd.toNat ≤ (PortfolioHeader.read s p).capital.toNat := by omega
  simp only [MathAuto.toNat_sub_eq freeBound, MathAuto.toNat_sub_eq totalBound,
    MathAuto.toNat_sub_eq debitBound, MathAuto.toNat_add_eq addBound]
  rw [MathAuto.toNat_add_eq addBound] at debitBound
  omega

private theorem tail_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur pp sf rr : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : tailK d m p i cur pp sf s = .ok rr t) : CreditDelta d p s t := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold tailK at h
  bdn ret u win
  have credit := winner_credit f (room.mono (by omega)) win
  obtain ⟨D2, M2, H2, c2, _, _, _, _⟩ :=
    winner_norm (realizeWinnerPnl_spec f pp ret s u c.rd c.rm c.rh c.rl (room.mono (by omega)) win)
  have c := c.trans c2
  setL Leg.read_after_set_posPnl
  obtain ⟨_, winnerStep⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  have step := winnerStep _ _ _ _ (room.mono (by omega)) win
  bdn v vState sync
  obtain ⟨_, _, _, _, last, lock, _⟩ := syncLegMargins_spec pf hi cur _ vState c.rd c.rm c.rh c.rl
    (StackRoom.of_sp_eq (step.room_after room) (storeU64_sp hk)) sync
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  unfold CreditDelta at credit ⊢
  rw [last.rd, last.rh]
  rw [c2.rd, c2.rh] at credit
  have balance := lock.1
  dsimp only at balance ⊢
  omega

private theorem fin_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur ks pp sf rr : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : finK d m p i cur ks pp sf s = .ok rr t) : CreditDelta d p s t := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold finK at h
  setL Leg.read_after_set_entryK
  have credit := tail_credit pf hi (StackRoom.of_sp_eq room (storeU64_sp hk)) h
  simpa only [CreditDelta, c.rd, c.rh] using credit

/-- Settlement balances free and locked portfolio capital against the DEX capital bucket. -/
theorem settleAndRefreshLeg_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur : UInt64} {ab : Bool} {rr : UInt64} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
        (Dex.read s d).totalCapital.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
        (Dex.read t d).totalCapital.toNat := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
      then Market.kLongOff else Market.kShortOff) = ks at h
    split at h
    · bdn rg u gain
      obtain ⟨_, step⟩ := mulDiv64Sat_spec (by decide : 0 < (POS_SCALE * K_SCALE).toNat)
        (room.mono (by omega)) gain
      have c := c.stackOnly f step.2.1
      bdn pn v sat
      obtain ⟨_, stackEq, _, cs⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl sat
      have c := c.trans cs
      have credit := fin_credit pf hi
        (StackRoom.of_sp_eq (step.1.room_after room) stackEq) h
      simpa only [CreditDelta, c.rd, c.rh] using credit
    · split at h
      · bdn loss u mathRun
        obtain ⟨_, step⟩ := mulDiv64CeilSat_spec (by decide : 0 < (POS_SCALE * K_SCALE).toNat)
          (room.mono (by omega)) mathRun
        have c := c.stackOnly f step.2.1
        bdn x v firewall
        have debit : CreditDelta d p s v := by
          simpa only [CreditDelta, c.rd, c.rh] using firewall_credit f firewall
        obtain ⟨_, _, _, _, D1, M1, H1, L1, cf, _⟩ :=
          settleFirewallLoss_spec f _ _ ab _ v x c.rd c.rm c.rh c.rl firewall
        have c := c.trans cf
        obtain ⟨stackEq, _⟩ :=
          TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
        have after : StackRoom v 48 := StackRoom.of_sp_eq (step.1.room_after room) (stackEq _ _ _ _ _ firewall)
        have finish {u : SvmState} {DX : Dex} {MX : Market} {HX : PortfolioHeader} {LX : Leg}
            (ctx : Ctx s u d m p (legPtrAt p i) DX MX HX LX)
            (eqD : DX = D1) (eqH : HX = H1) (ru : StackRoom u 48)
            (h : finK d m p i cur ks x.1 x.2 u = .ok rr t) : CreditDelta d p s t := by
          have tail := fin_credit pf hi ru h
          unfold CreditDelta at debit tail ⊢
          rw [ctx.rd, ctx.rh, eqD, eqH] at tail
          rw [cf.rd, cf.rh] at debit
          omega
        by_cases short : x.snd > 0
        all_goals simp only [short, ↓reduceIte] at h
        · ctx_peel h
          split at h
          · setM Market.read_after_set_status
            exact finish c rfl rfl (StackRoom.of_sp_eq after (storeU8_sp hk)) h
          · exact finish c rfl rfl after h
        · exact finish c rfl rfl after h
      · exact fin_credit pf hi (room.mono (by omega)) h
  · exact tail_credit pf hi (room.mono (by omega)) h

/-- Takeover settlement and both raw transfers balance the two portfolio credits. -/
theorem liq_mode1_phase_credit {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TypedLiqId.TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    (PortfolioHeader.read t victim.dataPtr).capital.toNat +
        (PortfolioHeader.read t victim.dataPtr).totalLockedMm.toNat +
        (PortfolioHeader.read t takeover.dataPtr).capital.toNat +
        (PortfolioHeader.read t takeover.dataPtr).totalLockedMm.toNat +
        (Dex.read s dex.dataPtr).totalCapital.toNat =
      (PortfolioHeader.read s victim.dataPtr).capital.toNat +
        (PortfolioHeader.read s victim.dataPtr).totalLockedMm.toNat +
        (PortfolioHeader.read s takeover.dataPtr).capital.toNat +
        (PortfolioHeader.read s takeover.dataPtr).totalLockedMm.toNat +
        (Dex.read t dex.dataPtr).totalCapital.toNat := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  obtain ⟨hj, _, dx4, _, mem4⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, hdr4, _, _, _, sp4, _⟩ :=
    TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok h)).2
  have credit6 := settleAndRefreshLeg_credit tf.pf hj (room4.mono (by omega)) settle
  obtain ⟨cert6, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have credit7 := rawLeg_credit (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨dex7, _, _, _, _, _, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := TypedLiqMode1.requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have hdr8 := (TypedLiqId.pfl_read_frame tf.pf mem8 (fun _ _ bad => bad)).1
  have dx8 := Dex.read_eq_of_memStackOr tf.pf.vd mem8 (fun _ _ bad => bad)
  have mem48 := ((mem4.trans_same cert6.1).trans_same
    (creditLegRaw_preserves_inv tf.pf hj s6 s7 (room6.mono (by omega)) raw7).2.2.2).trans_same
      (mem8.weaken fun _ bad => bad.elim)
  have victim8 := (TypedLiqId.pfl_read_frame pf mem48 (pflFoot_disj pf tf.disj)).1
  obtain ⟨_, tRaw, debit, free⟩ := (bind_ok_iff ..).mp h
  have credit9 := rawLeg_credit (side := none) pf hi
    (step8.room_after (need := 40) room7) debit
  obtain ⟨_, _, hdr9, _⟩ := TypedTradeWire3.freeLegIfEmpty_pres pf hi free
  obtain ⟨_, dx9, mem9, _, _⟩ := TypedLiqId.debitFree_id_frame_gsum pf hi raw cur
    (step8.room_after (need := 40) room7) h
  have takeover9 := (TypedLiqId.pfl_read_frame tf.pf mem9
    (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))).1
  rw [← hdr9] at credit9
  rw [dx4, hdr4] at credit6
  rw [victim8] at credit9
  rw [dx9, takeover9, hdr8, dx8]
  have dx7 : (Dex.read s7 dex.dataPtr).totalCapital = (Dex.read s6 dex.dataPtr).totalCapital := by
    exact congrArg Dex.totalCapital (creditLegRaw_preserves_inv tf.pf hj s6 s7
      (room6.mono (by omega)) raw7).2.1
  have := congrArg UInt64.toNat dx7
  omega

open TypedTradeWire2 TypedLiqMode1 TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto


open TypedChainSums.Transport

private theorem token_credit_frame {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {i : Fin 7} {ds : List Nat} {u t post : SvmState}
    (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]))
    (tail : MemStackOr t post (DirtyData b ds)) (_clean : i.val ∉ ([0, 1, 2] : List Nat))
    (cleanT : i.val ∉ ds) (sz : (b.acct i).data.size = 165)
    (wr : metaIsWritable metas (b.key i) = true)
    (ownerU : accOwner u (b.slotPtr i.val) = splTokenProgId)
    (lenT : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (ownerT : accOwner t (b.slotPtr i.val) = splTokenProgId) :
    KeyPres w.progId w.dexKey c (commitTx c metas signers post) (b.key i) := by
  have old := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots pre nd)).2.1.symm.trans ownerU
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := fun _ hx =>
    mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) nofun (Or.inl cleanT)
      (sz ▸ (by decide : 253 ≤ 88 + 165)) hx
  have valid := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (w := 253)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans lenT
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans ownerT
  have rd := TxCommitFrame.readback_of_fields ⟨nd, wr⟩ (own.trans old.symm)
    ((congrArg UInt64.toNat len).trans sz.symm)
  exact sized (TypedVaultSpecs.token_slot_present sz) rd.lookup sz (rd.data_size_eq.trans sz) (by decide)

private structure FeeAccounting {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (t : SvmState) (ds : List Nat) : Prop where
  slots : ∀ j, j ∈ ds → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {post : SvmState} {ex : List Nat},
    MemStackOr t post (DirtyData b ex) → (∀ j ∈ ex, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ ds → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers post).accts w.dexKey = some d' ∧ d'.data = dA.data)
  foot : MemStackOr (b.sPreCpi hCpi) t (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat)
  tokens : ∀ {post : SvmState} {ex : List Nat}, MemStackOr t post (DirtyData b ex) →
    (∀ j ∈ ex, j < 3 ∨ j = 7) → ∀ j (hj : j < metas.length), j ∈ ds →
      KeyPres w.progId w.dexKey c (commitTx c metas signers post) (metas[j]'hj).key

private theorem fee_credit {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) : CreditDelta (b.dataPtr 0) (b.dataPtr 2) sFeeIn sFee ∧
      ∃ ds, FeeAccounting b hCpi sFee ds := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, _, _, _, hc, hl, _, debit, _, runtime, hspD, hCPI⟩
  · exact ⟨rfl, [], nofun, fun _ {_ _} _ _ => Or.inl (fun _ _ h => nomatch h),
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), fun _ _ => nofun⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨tok, hOwn5, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have caller : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [caller, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    have clear {i : Fin 7} (clean : i.val ∉ ([5, 3] : List Nat)) {sz : UInt64}
        (fit : sz.toNat ≤ (b.acct i).data.size) {x : Ptr} (hx : inSpan (b.dataPtr i.val) sz x) :
        ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) := by
      have r := FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le fit)
      exact slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) clean
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
    have splitFee : (feeFreeOf liqFee cap).toNat + (liqFee - feeFreeOf liqFee cap).toNat = liqFee.toNat := by
      have le : (feeFreeOf liqFee cap).toNat ≤ liqFee.toNat := by
        change (minU liqFee cap).toNat ≤ liqFee.toNat
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      rw [u64_sub_toNat le]
      omega
    rcases tok with tok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨transferPost, cpiFrame, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨wSrc, wDst, ownSrc, ownDst, lenSrc, lenDst, _⟩ := transferPost.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) transferPost.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd mem
        (fun _ hx => clear (i := 0) (by decide) (size_le accounts.hD accounts.szD) hx)
      have eH := (pfl_read_frame pf mem
        (fun _ hx => clear (i := 2) (by decide) (size_le accounts.hP accounts.szP) hx)).1
      have wr {i : Fin 7} (writable : SplTokenSpecs.accCallerWritable sD (b.slotPtr i.val) = true) :
          metaIsWritable metas (b.key i) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix w.progId b.hB hPrivD
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp writable
      refine ⟨by
          unfold CreditDelta
          rw [eD, eH, ctxD.rd, ctxD.rh, capital]
          change _ + _ + _ = _ + _ + ((Dex.read sFeeIn (b.dataPtr 0)).totalCapital - liqFee).toNat
          rw [u64_sub_toNat debit]
          omega,
        [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      · intro _ _ _ _ _
        refine Or.inl fun j hj hit eq => ?_
        obtain ⟨d, _, hd, typed, _⟩ := id hInv
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · have e5 := z5
          change (c.acctOrEmpty (metas[5]'_).key).data.size = 165 at e5
          rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hd] at e5
          exact (by decide : (136 : Nat) ≠ 165) (typed.2.1.symm.trans e5)
        · have e3 := z3
          change (c.acctOrEmpty (metas[3]'_).key).data.size = 165 at e3
          rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hd] at e3
          exact (by decide : (136 : Nat) ≠ 165) (typed.2.1.symm.trans e3)
      · intro post ex tail slots j hj hit
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · exact token_credit_frame (hnd 5) frame tail (by decide)
            (fun hit => (slots 5 hit).elim (by omega) (by omega)) z5 (wr wSrc)
            ownSrc transferPost.srcLen transferPost.srcOwner
        · exact token_credit_frame (hnd 3) frame tail (by decide)
            (fun hit => (slots 3 hit).elim (by omega) (by omega)) z3 (wr wDst)
            ownDst transferPost.dstLen transferPost.dstOwner
    · obtain ⟨_, _, _, hFr, hKeep, hGuard, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller hPrivD hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd mem
        (fun _ hx => clear (i := 0) (by decide) (size_le accounts.hD accounts.szD) hx)
      have eH := (pfl_read_frame pf mem
        (fun _ hx => clear (i := 2) (by decide) (size_le accounts.hP accounts.szP) hx)).1
      have slotKeep {post : SvmState} {ex : List Nat} (tail : MemStackOr sFee post (DirtyData b ex))
          (slots : ∀ j ∈ ex, j < 3 ∨ j = 7) (j : Fin 7) (hj : j = 5 ∨ j = 3)
          (hNot22 : (b.acct j).owner ≠ splToken2022ProgId) :=
        TypedVaultWire.commit_slot_unchanged_of_mem b (hnd j) fun x hx =>
          have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx
          have clEx : j.val ∉ ex := fun h => by
            have := slots j.val h
            have := hj.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have cl012 : j.val ∉ ([0, 1, 2] : List Nat) := fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            have := hj.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have hPostFee := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl clEx) (Nat.le_refl _) hSub
          have hDPre := mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl cl012) (Nat.le_refl _) hSub
          hPostFee.trans ((hKeep j ((hdr j).2.1.symm ▸ hNot22) x hx).trans hDPre)
      refine ⟨by
          unfold CreditDelta
          rw [eD, eH, ctxD.rd, ctxD.rh, capital]
          change _ + _ + _ = _ + _ + ((Dex.read sFeeIn (b.dataPtr 0)).totalCapital - liqFee).toNat
          rw [u64_sub_toNat debit]
          omega,
        [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      · intro _ post ex tail slots
        by_cases k3 : b.key 3 = w.dexKey
        · refine Or.inr fun dA hdA => ?_
          obtain ⟨d', hd', _, hda⟩ := (slotKeep tail slots 3 (.inr rfl) (by
            have eq3 : b.acct 3 = dA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hdA)
            obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
            obtain rfl : dA0 = dA := Option.some.inj (hdA0.symm.trans hdA)
            rw [eq3, hDl.1]
            exact w.hProgNe2022)).1 dA (k3.symm ▸ hdA)
          exact ⟨d', k3 ▸ hd', hda⟩
        · refine Or.inl fun j hj hit eq => ?_
          have hj53 : j = 5 ∨ j = 3 := by simpa using hit
          rcases hj53 with rfl | rfl
          · obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
            have eq5 : b.acct 5 = dA0 := (congrArg c.acctOrEmpty eq).trans (acctOrEmpty_eq_of_lookup hdA0)
            exact w.hProgNe2022 (hDl.1.symm.trans (eq5 ▸ hOwn5.trans hTok22))
          · exact k3 eq
      · intro post ex tail slots j hj hit
        have tokPres (i : Fin 7) (hi : i = 5 ∨ i = 3) :
            KeyPres w.progId w.dexKey c (commitTx c metas signers post) (b.key i) := by
          by_cases hOwn22 : (b.acct i).owner = splToken2022ProgId
          · have clEx : i.val ∉ ex := fun h => by
              have := slots i.val h
              have := hi.imp (congrArg Fin.val) (congrArg Fin.val)
              omega
            have hInfo := b.slot_info (hnd i)
            have ownerMem : ∀ x : Ptr, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x →
                post.mem x = sFee.mem x := fun x hx => by
              have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
              have h32 : (32 : UInt64).toNat = 32 := rfl
              unfold inSpan at hx
              exact mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
                (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) nofun (Or.inl clEx)
                (Nat.le_add_right 88 _) ⟨by omega, by omega⟩
            obtain ⟨hP, hQ⟩ := TypedVaultWire.commit_slot_not_progOwned b (hnd i)
              (hOwn22 ▸ w.hProgNe2022.symm) (hGuard h22 i hi ((hdr i).2.1.trans hOwn22)) ownerMem
            exact nonlive_key (fun a ha hm => absurd hm.1 (hP a ha))
              (fun a' ha' hm => absurd hm.1 (hQ a' ha'))
          · obtain ⟨hK1, hK2⟩ := slotKeep tail slots i hi hOwn22
            exact framed (D := fun x => x ≠ b.key i)
              ⟨fun _ a hn ha => by
                simp only [ne_eq, Decidable.not_not] at hn
                subst hn
                exact hK1 a ha,
                fun _ hn hNone a' ha' => by
                  simp only [ne_eq, Decidable.not_not] at hn
                  subst hn
                  exact hK2 hNone a' ha'⟩ (by simp)
        have hj53 : j = 5 ∨ j = 3 := by simpa using hit
        rcases hj53 with rfl | rfl
        · exact tokPres 5 (.inl rfl)
        · exact tokPres 3 (.inr rfl)

private theorem commit_frames {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (_hnd : ∀ i, b.nonDup i = true) (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (_ex7 : ∀ j ∈ ex, j = 7) :
    (∀ j (hj : j < metas.length), NdSlot c metas signers j hj → j < 3 ∨ j = 7 →
      AccMemUnchanged b.sPre t (b.slotPtr j) 88) ∧
    CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k) := by
  have first3 {j : Nat} (mem : j ∈ [0, 1, 2]) : j < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  constructor
  · intro j hj ndj small
    have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr j) 88 := fun _ hx =>
      (mem_clean fee.foot hj ndj (fun hit => by
        rcases fee.slots j hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    exact feeHdr.trans fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun
        (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  · have avoid : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length,
          j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots ds x) ∨
          x.toNat < ACC_MEM_LO.toNat) := by
      intro j hj ndj clean x hx
      exact slot_avoid b hj ndj
        (fun hit => clean ⟨j, hj, List.mem_append_right _ hit, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull
          (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun hit => clean ⟨j, hj, List.mem_append_left _ hit, rfl⟩)
    have frame := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl
      ((fee.foot.trans tail).weaken fun _ hit => hit.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, ndj, span⟩ =>
          ⟨j, hj, List.mem_append_left _ mem, ndj, span⟩)) (Or.inl ∘ Or.inl)) avoid
    exact ⟨fun k a clean ha => by
      obtain ⟨a', ha', owner, bytes, _⟩ := frame.present k a clean ha
      exact ⟨a', ha', owner, bytes⟩, frame.absent⟩

private theorem portfolio_commit {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n}
    {t : SvmState} {i : Fin n} {a : ChainAcct} {pre post : PortfolioHeader}
    (old : c.accts (b.key i) = some a) (live : IsPflAcct w.progId a)
    (read : TxCommitFrame.SlotReadback b t i) (before : pflOf a = pre)
    (after : PortfolioHeader.read t (b.dataPtr i.val) = post)
    (magic : post.magic = pre.magic) (dex : post.dex = pre.dex) :
    (∀ a', PortfolioAt w.progId w.dexKey (commitTx c metas signers t) (b.key i) a' →
      ∃ old, PortfolioAt w.progId w.dexKey c (b.key i) old) ∧
    portfolioCreditAt w.progId w.dexKey c (b.key i) =
      (if pre.dex = w.dexKey then pre.capital.toNat + pre.totalLockedMm.toNat else 0) ∧
    portfolioCreditAt w.progId w.dexKey (commitTx c metas signers t) (b.key i) =
      (if pre.dex = w.dexKey then post.capital.toNat + post.totalLockedMm.toNat else 0) := by
  have sz : (b.acct i).data.size = portfolioLayout.totalSize.toNat :=
    (congrArg (·.data.size) (acctOrEmpty_eq_of_lookup old)).trans live.2.1
  have rd : pflOf ((commitTx c metas signers t).acctOrEmpty (b.key i)) = post :=
    (read.readStruct (svm_codec PortfolioHeader) (by rw [sz]
                                                     decide)).trans after
  have lookup := read.lookup
  have eq : (commitTx c metas signers t).acctOrEmpty (b.key i) = _ := acctOrEmpty_eq_of_lookup lookup
  rw [eq] at rd
  have typed : IsPflAcct w.progId _ :=
    ⟨read.owner_eq.trans ((congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup old)).trans live.1),
      read.data_size_eq.trans sz, (congrArg PortfolioHeader.magic rd).trans
        (magic.trans ((congrArg PortfolioHeader.magic before).symm.trans live.2.2))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a' ha
    cases Option.some.inj (lookup.symm.trans ha.1)
    exact ⟨a, old, live, before ▸ dex ▸ rd ▸ ha.2.2⟩
  · simp only [credit_lookup old, live, true_and, portfolioCredit, before]
  · simp only [credit_lookup lookup, typed, true_and, portfolioCredit, rd, dex]

private theorem commit_other {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat} {q : Pubkey}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (exQ : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key = q) :
    ∀ k, k ≠ b.key 2 → k ≠ q →
      KeyPres w.progId w.dexKey c (commitTx c metas signers t) k := by
  obtain ⟨header, frame⟩ := commit_frames hnd fee tail ex7
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  intro k victim takeover
  by_cases dx : k = b.key 0
  · subst k
    exact sized P.hD (read 0 (by decide) P.wD).lookup P.szD
      ((read 0 (by decide) P.wD).data_size_eq.trans
        ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hD)).trans P.szD)) (by decide)
  by_cases mk : k = b.key 1
  · subst k
    exact sized P.hM (read 1 (by decide) P.wM).lookup P.szM
      ((read 1 (by decide) P.wM).data_size_eq.trans
        ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hM)).trans P.szM)) (by decide)
  by_cases dirty : ∃ j, ∃ hj : j < metas.length,
      j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
  · obtain ⟨j, hj, mem, key⟩ := dirty
    rcases List.mem_append.mp mem with body | token
    · rcases List.mem_append.mp body with small | extra
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact (dx key.symm).elim
        · exact (mk key.symm).elim
        · exact (victim key.symm).elim
      · exact (takeover (key.symm.trans (exQ j hj extra))).elim
    · have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := by
        intro j hit
        rcases List.mem_append.mp hit with h | h
        · apply Or.inl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          omega
        · exact Or.inr (ex7 j h)
      exact key ▸ fee.tokens tail slots j hj token
  · exact framed frame dirty

private theorem commit_capital {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat} {q : Pubkey}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true) (inv : w.Inv c)
    (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (exQ : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key = q)
    (qNe : q ≠ w.dexKey) :
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).totalCapital =
      if b.key 0 = w.dexKey then (Dex.read t (b.dataPtr 0)).totalCapital
      else (dexOf (c.acctOrEmpty w.dexKey)).totalCapital := by
  obtain ⟨header, frame⟩ := commit_frames hnd fee tail ex7
  by_cases same : b.key 0 = w.dexKey
  · simp only [same, ite_true]
    have read := (TxCommitFrame.readback_of_header (b := b) (i := 0) ⟨hnd 0, P.wD⟩
      (header 0 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0)) (.inl (by decide)))).1
    exact congrArg Dex.totalCapital (same ▸ read.readStruct (svm_codec Dex) (size_le P.hD P.szD))
  · simp only [same, ite_false]
    rcases fee.dexNe same tail (fun j h => (List.mem_append.mp h).elim (fun h => .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega)) fun e => .inr (ex7 j e)) with hDexNe | hDexKeep
    · have md := key_ne_dex b 1 inv P.hM (P.szM ▸ by decide)
      have pd := key_ne_dex b 2 inv P.hP (P.szP ▸ by decide)
      obtain ⟨d, _, hd, typed, _⟩ := inv
      obtain ⟨d', hd', _, bytes⟩ := frame.present w.dexKey d (by
        rintro ⟨j, hj, mem, key⟩
        rcases List.mem_append.mp mem with body | token
        · rcases List.mem_append.mp body with small | extra
          · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
            · exact same key
            · exact md key.symm
            · exact pd key.symm
          · exact qNe ((exQ j hj extra).symm.trans key)
        · exact hDexNe j hj token key) hd
      simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes]
    · obtain ⟨d, _, hd, _⟩ := inv
      obtain ⟨d', hd', bytes⟩ := hDexKeep d hd
      simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes]

/-- Commit mode-0 liquidation after the settlement and fee prefix. -/
theorem liquidate_mode0_preserves_portfolioSums {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds feeDS : List Nat} {fee : Nat} {i : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : i.toNat < 8)
    (inv : w.Inv c) (sums : PortfolioSums w.progId c w.dexKey)
    (FS : FeeStage w b hCpi u i feeDS fee) (FA : FeeAccounting b hCpi u ds)
    (creditPre : CreditDelta (b.dataPtr 0) (b.dataPtr 2) (b.sPreCpi hCpi) u)
    {side : UInt8} {raw cur : UInt64}
    (run : mode0Phase (b.dataPtr 1) (b.dataPtr 2) i side raw cur u = .ok () t) :
    PortfolioSums w.progId (commitTx c metas signers t) w.dexKey := by
  obtain ⟨ident, dex, mem, _, _⟩ := mode0_id_frame_gsum pf hi side raw cur
    (FS.room.mono (by omega)) run
  have tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [])) :=
    mem.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit)
  have credit := liq_mode0_phase_credit pf hi side raw cur (FS.room.mono (by omega)) run
  have id := FS.id.trans ident
  obtain ⟨hdr, _⟩ := commit_frames hnd FA tail nofun
  have read := (TxCommitFrame.readback_of_header (b := b) (i := 2) ⟨hnd 2, P.wP⟩
    (hdr 2 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) (.inl (by decide)))).1
  have oldHdr : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    chain_hdr_eq_read pf.vp P.agP
  obtain ⟨cover, before, after⟩ := portfolio_commit (b := b) (i := 2) P.hP
    ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩ read oldHdr rfl id.2.2.2.1 id.2.2.2.2
  have other := commit_other (q := b.key 2) P hnd FA tail nofun nofun
  have cap := commit_capital (q := b.key 2) P hnd inv FA tail nofun nofun
    (Ne.symm (key_ne_dex b 2 inv P.hP (P.szP ▸ by decide)))
  apply sums.of_single_update (key := b.key 2)
  · intro k a live
    by_cases same : k = b.key 2
    · exact Or.inl same
    · exact Or.inr ((other k same same).2 a live)
  · exact fun k ne => (other k ne ne).1
  · rw [before, after, cap]
    have link : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key 0 :=
      (congrArg PortfolioHeader.dex (dmp_hdr_mem (b.sPreCpi_mem hCpi) (b.dataPtr 2))).trans P.pflDex
    simp only [link]
    by_cases same : b.key 0 = w.dexKey
    · simp only [same, ite_true]
      have preDex : dexOf (c.acctOrEmpty w.dexKey) = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) := by
        have old : c.accts (b.key 0) = some P.oD := P.hD
        rw [← same, acctOrEmpty_eq_of_lookup old]
        exact P.rdD.trans (dmp_dex_mem (b.sPreCpi_mem hCpi) (b.dataPtr 0)).symm
      rw [preDex]
      unfold CreditDelta at creditPre
      have dexCredit := congrArg (fun d : Dex => d.totalCapital.toNat) dex
      change (Dex.read t (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).totalLockedMm.toNat) =
        (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read t (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read t (b.dataPtr 2)).totalLockedMm.toNat)
      omega
    · simp only [same, ite_false, Nat.add_zero]

/-- Commit mode-1 liquidation across the victim and takeover portfolios. -/
theorem liquidate_mode1_preserves_portfolioSums {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds feeDS : List Nat} {fee : Nat} {i : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : i.toNat < 8)
    (inv : w.Inv c) (sums : PortfolioSums w.progId c w.dexKey)
    (FS : FeeStage w b hCpi u i feeDS fee) (FA : FeeAccounting b hCpi u ds)
    (creditPre : CreditDelta (b.dataPtr 0) (b.dataPtr 2) (b.sPreCpi hCpi) u)
    {side : UInt8} {raw cur n sf mid fresh : UInt64}
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (run : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr
      n sf 1 side raw cur mid fresh i u = .ok () t) :
    PortfolioSums w.progId (commitTx c metas signers t) w.dexKey := by
  obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ run
  have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr 0) 88 := fun _ hx =>
    (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
      (fun hit => by
        rcases FS.hdsS 0 hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
    (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
      (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
  obtain ⟨oQ, oldQ, typedQ, hdrQ, _⟩ := ts.account
  have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
  obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame FS.room rest
  have credit := liq_mode1_phase_credit pf hi ts.frame FS.room rest
  have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
      DirtyData b [0, 1, 2, 7] x := by
    obtain ⟨j, hj, mem, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
    exact ⟨j, hj, List.mem_append_left [7] mem, ndj, span⟩
  have tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [7])) :=
    out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
  have ex7 : ∀ j ∈ ([7] : List Nat), j = 7 := fun _ => List.mem_singleton.mp
  have exQ : ∀ j (hj : j < metas.length), j ∈ ([7] : List Nat) → (metas[j]'hj).key = b8.key 7 := by
    intro j hj hit
    obtain rfl := List.mem_singleton.mp hit
    rfl
  obtain ⟨hdr, _⟩ := commit_frames hnd FA tail ex7
  have readP := (TxCommitFrame.readback_of_header (b := b) (i := 2) ⟨hnd 2, P.wP⟩
    (hdr 2 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) (.inl (by decide)))).1
  have readQ := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
    (hdr 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 ts.canonical) (.inr rfl))).1
  have oldHdr : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    chain_hdr_eq_read pf.vp P.agP
  have idP := FS.id.trans out.1
  obtain ⟨coverP, preP, postP⟩ := portfolio_commit (b := b) (i := 2) P.hP
    ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩ readP oldHdr rfl idP.2.2.2.1 idP.2.2.2.2
  obtain ⟨coverQ, preQ, postQ⟩ := portfolio_commit oldQ typedQ readQ hdrQ rfl
    out.2.1.2.2.2.1 out.2.1.2.2.2.2
  have other := commit_other P hnd FA tail ex7 exQ
  have cap := commit_capital P hnd inv FA tail ex7 exQ
    (Ne.symm (key_ne_dex b8 7 inv oldQ (zQ ▸ by decide)))
  have ne : b.key 2 ≠ b8.key 7 := txAccSpecs_nonDup_key_ne c metas signers
    (Nat.lt_of_lt_of_le (by decide) b.hLen) (Nat.lt_of_lt_of_le (by decide) b8.hLen)
    (by decide : (2 : Nat) ≠ 7) (b.hNonDup 2 (hnd 2)) (b8.hNonDup 7 ts.canonical)
  apply PortfolioSums.of_two_update (k1 := b.key 2) (k2 := b8.key 7) sums
  · intro k a live
    by_cases victim : k = b.key 2
    · exact Or.inl victim
    by_cases takeover : k = b8.key 7
    · exact Or.inr (Or.inl takeover)
    · exact Or.inr (Or.inr ((other k victim takeover).2 a live))
  · exact fun k hp hq => (other k hp hq).1
  · rw [preP, postP, preQ, postQ, cap]
    have linkP : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key 0 :=
      (congrArg PortfolioHeader.dex (dmp_hdr_mem (b.sPreCpi_mem hCpi) (b.dataPtr 2))).trans P.pflDex
    have linkQ : (PortfolioHeader.read u (b8.dataPtr 7)).dex = b.key 0 := ts.dex
    simp only [linkP, linkQ]
    simp only [ne, ite_false]
    by_cases same : b.key 0 = w.dexKey
    · simp only [same, ite_true]
      have preDex : dexOf (c.acctOrEmpty w.dexKey) = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) := by
        have old : c.accts (b.key 0) = some P.oD := P.hD
        rw [← same, acctOrEmpty_eq_of_lookup old]
        exact P.rdD.trans (dmp_dex_mem (b.sPreCpi_mem hCpi) (b.dataPtr 0)).symm
      rw [preDex]
      unfold CreditDelta at creditPre
      change (Dex.read t (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).totalLockedMm.toNat) +
          ((PortfolioHeader.read u (b8.dataPtr 7)).capital.toNat +
            (PortfolioHeader.read u (b8.dataPtr 7)).totalLockedMm.toNat) =
        (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read t (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read t (b.dataPtr 2)).totalLockedMm.toNat) +
          ((PortfolioHeader.read t (b8.dataPtr 7)).capital.toNat +
            (PortfolioHeader.read t (b8.dataPtr 7)).totalLockedMm.toNat)
      change (PortfolioHeader.read t (b.dataPtr 2)).capital.toNat +
          (PortfolioHeader.read t (b.dataPtr 2)).totalLockedMm.toNat +
          (PortfolioHeader.read t (b8.dataPtr 7)).capital.toNat +
          (PortfolioHeader.read t (b8.dataPtr 7)).totalLockedMm.toNat +
          (Dex.read u (b.dataPtr 0)).totalCapital.toNat =
        (PortfolioHeader.read u (b.dataPtr 2)).capital.toNat +
          (PortfolioHeader.read u (b.dataPtr 2)).totalLockedMm.toNat +
          (PortfolioHeader.read u (b8.dataPtr 7)).capital.toNat +
          (PortfolioHeader.read u (b8.dataPtr 7)).totalLockedMm.toNat +
          (Dex.read t (b.dataPtr 0)).totalCapital.toNat at credit
      omega
    · simp only [same, ite_false, Nat.add_zero]

/-- Successful liquidation preserves the finite sum of credits committed to the account database. -/
theorem liquidate_preserves_portfolioSums {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (sums : PortfolioSums w.progId c w.dexKey) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () t) :
    PortfolioSums w.progId (commitTx c metas signers t) w.dexKey := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have legFrame : Leg.read feeIn (legPtrAt (b.dataPtr 2) i) =
      Leg.read sSettle (legPtrAt (b.dataPtr 2) i) := legs i hi
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    rw [legFrame]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 :=
    (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨creditFee, ds, FA⟩ := fee_credit P pf hnd inv policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have creditSettle : CreditDelta (b.dataPtr 0) (b.dataPtr 2) sIn sSettle :=
    settleAndRefreshLeg_credit pf hi roomIn settle
  have header' : PortfolioHeader.read feeIn (b.dataPtr 2) =
      PortfolioHeader.read sSettle (b.dataPtr 2) := header
  have beforeHdr : PortfolioHeader.read sIn (b.dataPtr 2) =
      PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    (pfl_read_frame pf input.1 (fun _ _ bad => bad)).1
  have beforeDex : Dex.read sIn (b.dataPtr 0) = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
    Dex.read_eq_of_memStackOr pf.vd input.1 (fun _ _ bad => bad)
  have afterDex : Dex.read feeIn (b.dataPtr 0) = Dex.read sSettle (b.dataPtr 0) :=
    Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ bad => bad)
  have creditPre : CreditDelta (b.dataPtr 0) (b.dataPtr 2) (b.sPreCpi hCpi) feeOut := by
    unfold CreditDelta at creditFee creditSettle ⊢
    rw [beforeHdr, beforeDex] at creditSettle
    rw [header', afterDex] at creditFee
    omega
  by_cases mode1 : mode = 1
  · subst mode
    exact liquidate_mode1_preserves_portfolioSums P hnd pf hi inv sums FS FA creditPre num tail
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    exact liquidate_mode0_preserves_portfolioSums P hnd pf hi inv sums FS FA creditPre tail

end Percolator.Verify.TypedPortfolioSumsT2

local elab "#audit_namespace " ns:str : command =>
  Lean.Elab.Command.liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace ns.getString)

#audit_namespace "Percolator.Verify.TypedPortfolioSumsT2."
