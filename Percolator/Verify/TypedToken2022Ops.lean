import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire2

namespace Percolator.Verify.TypedToken2022Ops

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.AgaveAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Vault
open Percolator.Verify.TypedVaultSpecs (kernel_getClock_iff kernel_checkToken_iff)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}

private theorem peel_vault_prefix {α : Type}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {err : UInt64}
    (run : (Input.parseStrict7 ACC_MEM_LO err >>= f) (serializeTxWithCpi c metas signers ix pid hCpi) = .ok r t) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) (b.sPreCpi hCpi) = .ok r t := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := hB.valid_input_withCpi pid hCpi
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle hB count nd, fun _ => rfl, run⟩
private theorem vaultFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {α : Type} {rest : SolanaM α} {r : α} {s : SvmState}
    (run : (do
      AccountView.requireSigner (b.slotPtr 2)
      AccountView.requireWritable (b.slotPtr 0)
      AccountView.requireWritable (b.slotPtr 1)
      rest) (b.sPreCpi hCpi) = .ok r s) : b.key 2 ∈ signers ∧ metaIsWritable metas (b.key 0) = true ∧
      metaIsWritable metas (b.key 1) = true ∧ rest (b.sPreCpi hCpi) = .ok r s := by
  svm_peel_named run as [sig, dex, state]
  have facts (i : Fin 7) := ConstructiveChainAuto.slotFacts b i.isLt (nd i)
  exact ⟨(facts 2).signer.mp sig, (facts 0).writable.mp dex, (facts 1).writable.mp state, run⟩
private theorem amount_read (b : Slots c metas signers ix pid) (h : 9 ≤ UInt64.ofNat ix.size) :
    (b.sPreCpi hCpi).readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 :=
  (b.sPreCpi_readU64 hCpi _).trans (readIxU64_pre b (off := 1) (err := Err.invalidInstructionData) (by decide)
    ((bind_ok_iff ..).mpr ⟨(), b.sPre, require_succeeds _ _ _ (decide_eq_true h), rfl⟩)).2.2
private theorem portfolioHeaderSlot {b : Slots c metas signers ix pid}
    (slot : StateSlot b 1 portfolioLayout.totalSize) : StateSlot b 1 PortfolioHeader.size :=
  ⟨slot.present, Nat.le_trans (by decide) slot.fits, (portfolioLayout.frame_of_spanValid slot.span).hdr_spanValid,
    slot.writable⟩
private theorem checkedStateSlot {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} {tail : Unit → SolanaM Unit}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true) (hsz : 4 ≤ sz.toNat)
    (run : (checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err >>= tail) (b.sPreCpi hCpi) = .ok () s) :
    StateSlot b i sz ∧ ((b.acct i).data.size = sz.toNat ∧ (b.acct i).owner = pid ∧
      byteArrayReadU32 (b.acct i).data 0 = magic) ∧ tail () (b.sPreCpi hCpi) = .ok () s := by
  obtain ⟨⟨owner, len, magic⟩, next⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok run
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd hsz (fun _ _ => rfl)
    (owner.trans ((b.sPreCpi_readPubkey hCpi _).trans b.lift_progId)) len magic
  obtain rfl := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
  exact ⟨⟨ha, Nat.le_of_eq hs.symm, hv, writable⟩, ⟨hs, ho, hm⟩, next⟩
private theorem checkedTransfer {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (sl : TransferSlots) (signer : b.key 2 ∈ signers) (distinct : sl.counterparty ≠ sl.vault)
    {left right err : Ptr} {tail : SolanaM Unit} {t : SvmState}
    (run : (do
      checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr sl.mint.val) (b.slotPtr sl.vault.val) (b.slotPtr 6)
      requireKeyNe left right err
      tail) (b.sPreCpi hCpi) = .ok () t) :
    Authorization b sl ∧ tail (b.sPreCpi hCpi) = .ok () t := by
  obtain ⟨⟨⟩, _, checked, next⟩ := (bind_ok_iff ..).mp run
  unfold checkDexVaultAndMint at checked
  iterate 3 svm_peel checked
  obtain ⟨⟨⟩, _, tok, tailK⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨ht, rfl⟩ := (kernel_checkToken_iff ..).mp tok
  obtain ⟨hm, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨hv, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨hmOwn, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨hvOwn, rfl⟩ := (requireKeyEq_ok_iff ..).mp tailK
  have rd := readCpi (hCpi := hCpi) Dex.read b (b.dataPtr 0)
  have ownAt (i : Fin 7) (hnd : b.nonDup i = true) :
      readPubkey (b.sPreCpi hCpi) (AccountView.ownerPtr (b.slotPtr i.val)) = (b.acct i).owner :=
    (b.sPreCpi_readPubkey hCpi _).trans (ConstructiveChainAuto.slotFacts b i.isLt hnd).owner
  exact ⟨⟨signer, ht.imp (fun h => (keyAt b 6 (nd 6)).symm.trans h) (fun h => (keyAt b 6 (nd 6)).symm.trans h),
    (keyAt b sl.mint (nd sl.mint)).symm.trans (hm.trans (congrArg Dex.quoteMint rd)),
    (keyAt b sl.vault (nd sl.vault)).symm.trans (hv.trans (congrArg Dex.vaultPda rd)),
    (ownAt sl.mint (nd sl.mint)).symm.trans (hmOwn.trans (keyAt b 6 (nd 6))),
    (ownAt sl.vault (nd sl.vault)).symm.trans (hvOwn.trans (keyAt b 6 (nd 6))),
    b.key_ne distinct (nd sl.counterparty) (nd sl.vault)⟩, (PeelFrameAuto.bind_requireKeyNe_ok next).2⟩
private theorem fieldStep {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (nd : b.nonDup i = true) (slot : StateSlot b i sz) {s post : SvmState}
    {act : SolanaM UInt64} {tail : UInt64 → SolanaM Unit} {read : SvmState → Prop}
    {word exactNat : UInt64 → Prop} {bound : Prop} (run : (act >>= tail) s = .ok () post)
    (spec : ∀ v t, act s = .ok v t → read t ∧ word v ∧ exactNat v ∧ bound ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) (fit : off.toNat + 8 ≤ sz.toNat := by decide) :
    ∃ v t, read t ∧ bound ∧ MemStackOr s t (TxCommitFrame.dirtyData b [i]) ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t ∧ act s = .ok v t ∧ tail v t = .ok () post := by
  obtain ⟨v, t, write, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨after, _, _, checked, raw⟩ := spec v t write
  exact ⟨v, t, after, checked, b.dirty_of_fieldWrite nd (by simp) slot.span slot.fits fit raw, raw, write, next⟩
private theorem checkedAuthority {field signer : Ptr} {tail : SolanaM Unit} {s t : SvmState}
    (run : (do
      SolanaM.require (!(← pubkeyIsZero field)) PErr.unauthorized
      requireKeyEq signer field PErr.unauthorized
      tail) s = .ok () t) :
    readPubkey s field ≠ Pubkey.zero ∧ readPubkey s signer = readPubkey s field ∧ tail s = .ok () t := by
  replace run := PeelFrameAuto.bind_pubkeyIsZero_ok run
  obtain ⟨nonzero, next⟩ := SvmPeel.bind_require_ok run
  exact ⟨of_decide_eq_false ((Bool.not_eq_true' _).mp nonzero), PeelFrameAuto.bind_requireKeyEq_ok next⟩
/-- Programs built from pure reads, scratch-stack writes and arithmetic never rewrite the pinned caller privileges. -/
private def PrivPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s'.callerSlotPrivileges = s.callerSlotPrivileges
private theorem PrivPres.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : PrivPres m :=
  fun s a s' h => by rw [hp s a s' h]
private theorem PrivPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PrivPres m) (hf : ∀ a, PrivPres (f a)) : PrivPres (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (hf a s1 b s' h2).trans (hm s a s1 h1)
private theorem PrivPres.ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : PrivPres a) (hb : PrivPres b) : PrivPres (if p then a else b) := by
  split
  · exact ha
  · exact hb
private theorem PrivPres.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : PrivPres t) (he : PrivPres e) : PrivPres (if b then t else e) := by
  cases b
  · exact he
  · exact ht
private theorem PrivPres.md (a b d : UInt64) : PrivPres (LeanSVM.Math.mulDiv64 a b d) := by
  intro s q s' h
  rcases mulDiv64_state_eq a b d q s s' h with rfl | rfl
  · rfl
  · rfl
private theorem PrivPres.mdc (a b denom : UInt64) : PrivPres (LeanSVM.Math.mulDiv64Ceil a b denom) := by
  intro s q s' h
  unfold LeanSVM.Math.mulDiv64Ceil at h
  by_cases hd : (denom != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h
      cases h
      rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      unfold SolanaM.bind at h
      cases hmd : LeanSVM.Math.mulDiv64 a b denom s with
      | err c st =>
        rw [hmd] at h
        cases h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have first := PrivPres.md a b denom s q0 s1 hmd
        split at h
        · split at h
          · cases h
            exact first
          · have hs' := PureM.checkedAdd64 q0 1 s1 q s' h
            subst hs'
            exact first
        · split at h
          · cases h
            exact first
          · have hs' := PureM.checkedAdd64 q0 1 s1 q s' h
            subst hs'
            exact first
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h
private theorem liveLegPriv (f lp m pid cur : Ptr) : PrivPres (verifyLegFreshAgainstMkt f lp m pid cur true) := by
  unfold verifyLegFreshAgainstMkt effQtyCeil computeMarginWithAdlFloor computeMarginReq
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact PrivPres.of_pureM SvmPeel.PureOp.pureM
    | apply PrivPres.bind
    | apply PrivPres.ite
    | apply PrivPres.cond
    | exact PrivPres.mdc _ _ _
    | intro _
private theorem clockPriv : PrivPres LeanSVM.getClockSlot := by
  intro s r s' h
  unfold LeanSVM.getClockSlot at h
  obtain ⟨fc, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  have e1 : s1.callerSlotPrivileges = s.callerSlotPrivileges := by
    cases h1
    rfl
  have e2 : s2.callerSlotPrivileges = s1.callerSlotPrivileges := by
    unfold LeanSVM.getClock LeanSVM.sysGetClock at h2
    split at h2
    · cases h2
      rfl
    · split at h2
      · cases h2
      · cases h2
        rfl
  have e3 : s3 = s2 := PureM.require _ _ s2 _ s3 h3
  have e4 : s' = s3 := PureM.rawLoadU64 _ s3 _ s' h
  rw [e4, e3, e2, e1]
private structure FreshFrame (n : Nat) (s t : SvmState) : Prop where
  stack : StackStep s t n
  cpi : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  priv : t.callerSlotPrivileges = s.callerSlotPrivileges
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
private theorem FreshFrame.refl (s : SvmState) (n : Nat) : FreshFrame n s s :=
  ⟨StackStep.refl s n, rfl, rfl, rfl, fun _ _ => rfl⟩
private theorem FreshFrame.trans {n m : Nat} {s t u : SvmState}
    (h : FreshFrame n s t) (g : FreshFrame m t u) : FreshFrame (n + m) s u :=
  ⟨h.stack.trans g.stack, g.cpi.trans h.cpi, g.caller.trans h.caller,
    g.priv.trans h.priv, fun x hx => (g.above x (Nat.le_trans h.stack.2 hx)).trans (h.above x hx)⟩
/-- A checked open leg agrees with the live market's funding index and oracle slot. -/
private def LiveLeg (l : Leg) (m : Market) (slot : UInt64) : Prop := m.magic = MAGIC_MARKET ∧ l.bankruptMark = 0 ∧
  l.entryK = (if l.side == SIDE_LONG then m.kLong else m.kShort) ∧ (m.lastOracleSlot ≠ slot ∨ l.postOracle = 1)
private theorem liveLegMeta (f lp m pid cur : Ptr) : SvmMetaPres (verifyLegFreshAgainstMkt f lp m pid cur true) := by
  unfold verifyLegFreshAgainstMkt effQtyCeil computeMarginWithAdlFloor computeMarginReq
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact SvmMetaPres.of_pureM SvmPeel.PureOp.pureM
    | apply SvmMetaPres.bind
    | apply SvmMetaPres.ite
    | apply SvmMetaPres.cond
    | exact SvmMetaPres.mdc _ _ _
    | intro _
private theorem live_leg {f lp m pidPtr cur : Ptr} {s t : SvmState} (room : StackRoom s 40)
    (h : verifyLegFreshAgainstMkt f lp m pidPtr cur true s = .ok () t) :
    FreshFrame 40 s t ∧ accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur := by
  have guards := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec f lp m pidPtr cur true s t h
  obtain ⟨bank, funding, oracle, _⟩ := guards.resolve_right fun bad => Bool.noConfusion bad.2.1
  have rt := liveLegMeta f lp m pidPtr cur
  have cpi := rt.cpiHandler h
  have caller := rt.callerProgramId h
  have priv := liveLegPriv f lp m pidPtr cur s () t h
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [effQtyCeil, Percolator.Core.Kernels.Specs.margin_frame]
  all_goals exact ⟨⟨hstack.mono (by decide), cpi, caller, priv,
    fun x hx => hframe.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)⟩, hkey, hreq, hreq_1, bank, funding, oracle⟩
private structure TrailContext (s : SvmState) (ctx pidPtr start count : Ptr) : Prop where
  owner : s.readU64 (ctx + 0) = pidPtr
  noArray : s.readU64 (ctx + 16) = 0
  start : s.readU64 (ctx + 24) = start
  count : s.readU64 (ctx + 32) = count
private theorem TrailContext.keep {s t : SvmState} {ctx p start count : Ptr} {n : Nat}
    (h : TrailContext s ctx p start count) (f : FreshFrame n s t)
    (lo : s.stackSp.toNat ≤ ctx.toNat) (hi : ctx.toNat + 40 < 2 ^ 64) : TrailContext t ctx p start count := by
  have rd (o : Ptr) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have ha := u64_add_toNat_noWrap (a := ctx) (b := o) (by omega)
    refine readU64_eq_of_memEqRange (by
      omega) fun x hx => ?_
    unfold inSpan at hx
    exact f.above x (by
      omega)
  exact ⟨(rd 0 (by decide)).trans h.owner, (rd 16 (by decide)).trans h.noArray,
    (rd 24 (by decide)).trans h.start, (rd 32 (by decide)).trans h.count⟩
/-- Evidence that the checked market was obtained by searching the serialized trailing accounts. -/
private def TrailLeg (s : SvmState) (lp pidPtr start count cur : Ptr) : Prop :=
  ∃ m, m ≠ 0 ∧ findMktInTrailLoop start (lp + LegOff.market) count s = .ok m s ∧
    accKey s m = (Leg.read s lp).market ∧ s.mem m = ABI.nonDupMarker ∧
    accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur
private theorem trail_leg {f lp ctx pidPtr start count cur : Ptr} {s t : SvmState}
    (hc : TrailContext s ctx pidPtr start count) (room : StackRoom s 40)
    (h : verifyLegMktFresh f lp ctx cur true s = .ok () t) :
    FreshFrame 40 s t ∧ TrailLeg s lp pidPtr start count cur := by
  unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr
    FreshCtx.get_trailStart FreshCtx.get_trailCnt at h
  svm_peel_all h
  rw [hc.noArray, hc.start, hc.count, hc.owner] at h
  replace h := LeanSVM.Verify.bind_pure_ok h
  by_cases hn : 0 < count
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨m, _, hfind, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hnon, tail⟩ := SvmPeel.bind_require_ok h
    have hne := bne_iff_ne.mp hnon
    obtain ⟨rfl, found⟩ := TypedTradeAndLiqSpecs.findMktInTrailLoop_readback hfind
    obtain ⟨hk, hnd⟩ := found hne
    obtain ⟨hf, ho, hs, hl⟩ := live_leg room tail
    exact ⟨hf, m, hne, hfind, hk, hnd, ho, hs, hl⟩
  · simp only [hn, ↓reduceIte] at h
    exact absurd (SvmPeel.bind_require_ok (LeanSVM.Verify.bind_pure_ok h)).1 (by decide)
private abbrev legLayout := ArrayLayout.ofTypedStructArray portfolioLayout (by decide)
private theorem legLens : StructArrayLens legLayout Leg.read :=
  StructArrayLens.ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr
private theorem leg_kept {f : Ptr} {j : UInt64} {s t : SvmState} {n : Nat}
    (hf : SpanValid f portfolioLayout.totalSize) (hj : j.toNat < MAX_LEGS.toNat)
    (roomBound : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : FreshFrame n s t) :
    Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j) := by
  have frame : MemStackOr s t (fun _ => False) :=
    fun x hx => h.above x (Nat.le_trans roomBound (Nat.le_of_not_gt fun small => hx (Or.inl small)))
  have ptr : legLayout.elemPtr f j.toNat = legPtrAt f j := by
    rw [legLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat]
    rfl
  simpa only [ptr] using legLens.readElem_eq_of_memStackOr_empty (base := f) (j := j.toNat) hf hj frame
/-- Every active, nonflat slot supplies its own same-slot refresh and live market witness. -/
private def SiblingsFresh (s : SvmState) (f pidPtr start count cur first : Ptr) : Prop :=
  ∀ j : UInt64, first ≤ j → j < MAX_LEGS →
    let lp := legPtrAt f j
    let leg := Leg.read s lp
    leg.active ≠ 0 → leg.side ≠ SIDE_FLAT →
      leg.lastRefreshSlot = cur ∧ leg.bankruptMark = 0 ∧ leg.cachedMm ≤ leg.lockedMm ∧
      ∃ checked : SvmState, Leg.read checked lp = leg ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → checked.mem x = s.mem x) ∧
        TrailLeg checked lp pidPtr start count cur
private theorem SiblingsFresh.of_agree {s t : SvmState} {f pidPtr start count cur i : Ptr}
    (fresh : SiblingsFresh t f pidPtr start count cur i)
    (legs : ∀ j, j < MAX_LEGS → Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j))
    (above : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    SiblingsFresh s f pidPtr start count cur i := by
  intro j hij hj
  dsimp only
  rw [← legs j hj]
  intro active side
  obtain ⟨slot, bank, lock, checked, read, mem, trail⟩ := fresh j hij hj active side
  exact ⟨slot, bank, lock, checked, read, fun x hx => (mem x hx).trans (above x hx), trail⟩
private theorem all_fresh {f ctx pidPtr start count cur i : Ptr} {s t : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hc : TrailContext s ctx pidPtr start count)
    (hc0 : ctx ≠ 0) (hi : ctx.toNat + 40 < 2 ^ 64) (lo : (MAX_LEGS.toNat - i.toNat) * 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxTop : s.stackSp.toNat ≤ ctx.toNat)
    (h : checkAllLegsFreshLoop f ctx cur i true s = .ok () t) :
    FreshFrame ((MAX_LEGS.toNat - i.toNat) * 40) s t ∧ SiblingsFresh s f pidPtr start count cur i := by
  by_cases stop : i ≥ MAX_LEGS
  · rw [checkAllLegsFreshLoop, dite_eq_left stop] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨.refl _ _, fun j hj hjl => (by u64_arith : False).elim⟩
  have lt := UInt64.not_le.mp stop
  have hin := UInt64.lt_iff_toNat_lt.mp lt
  have hn := LoopAuto.idx_succ_toNat lt
  rw [checkAllLegsFreshLoop, dite_eq_right stop] at h
  let l := Leg.read s (legPtrAt f i)
  have step : ∃ mid, FreshFrame 40 s mid ∧
      (l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧
        l.cachedMm ≤ l.lockedMm ∧ TrailLeg s (legPtrAt f i) pidPtr start count cur) ∧
      checkAllLegsFreshLoop f ctx cur (i + 1) true mid = .ok () t := by
    svm_peel_body h
    by_cases active : (Leg.read s (legPtrAt f i)).active = 0
    · simp only [active, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨s, .refl _ _, fun ha => (ha active).elim, h⟩
    simp only [bne_iff_ne.mpr active, ↓reduceIte] at h
    svm_peel_body h
    by_cases flat : (Leg.read s (legPtrAt f i)).side = SIDE_FLAT
    · simp only [flat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨s, .refl _ _, fun _ hs => (hs flat).elim, h⟩
    simp only [bne_iff_ne.mpr flat, bne_iff_ne.mpr hc0, ↓reduceIte] at h
    svm_peel_body h
    obtain ⟨⟨⟩, mid, check, next⟩ := (bind_ok_iff ..).mp h
    obtain ⟨frame, trail⟩ := trail_leg hc ⟨by omega, top⟩ check
    obtain ⟨bank, locked⟩ := Bool.and_eq_true_iff.mp hreq_1
    exact ⟨mid, frame, fun _ _ => ⟨hreq, beq_iff_eq.mp bank, of_decide_eq_true locked, trail⟩, next⟩
  obtain ⟨mid, frame, here, next⟩ := step
  have remaining := frame.stack.1
  have budget : 40 + (MAX_LEGS.toNat - (i + 1).toNat) * 40 = (MAX_LEGS.toNat - i.toNat) * 40 := by omega
  obtain ⟨tailFrame, tail⟩ := all_fresh hf (hc.keep frame ctxTop hi) hc0 hi (by omega)
    (Nat.le_trans frame.stack.2 top) (Nat.le_trans frame.stack.2 ctxTop) next
  refine ⟨budget ▸ frame.trans tailFrame, fun j hji hj ha hs => ?_⟩
  by_cases eq : j = i
  · subst j
    obtain ⟨slot, bank, locked, trail⟩ := here ha hs
    exact ⟨slot, bank, locked, s, rfl, fun _ _ => rfl, trail⟩
  exact (tail.of_agree (fun _ hj => leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) top frame)
    fun _ hx => frame.above _ (Nat.le_trans (Nat.le_trans top (by decide)) hx)) j (by u64_arith) hj ha hs
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega
private abbrev contextPtr : Ptr := STACK_MEM_HI - 80
private def contextState (s : SvmState) (pidPtr start count : Ptr) : SvmState :=
  ((((({ s with stackSp := contextPtr }).writeU64 (contextPtr + 0) pidPtr).writeU64
    (contextPtr + 8) 0).writeU64 (contextPtr + 16) 0).writeU64
      (contextPtr + 24) start).writeU64 (contextPtr + 32) count
private theorem context_words (s : SvmState) (pidPtr start count : Ptr) :
    TrailContext (contextState s pidPtr start count) contextPtr pidPtr start count := by
  constructor
  all_goals
    dsimp only [contextState]
    simp (disch := first | decide | svm_disj) only [readU64_writeU64_same', readU64_writeU64_disjoint_span]
private theorem withdraw_fresh {b : Slots c metas signers ix pid} {tail : SolanaM Unit} {start count : Ptr}
    {post : SvmState} (hf : SpanValid (b.dataPtr 1) portfolioLayout.totalSize)
    (h : (do
      let curSlot ← Percolator.Core.Kernels.getClockSlot
      let freshCtx ← stackAlloc FreshCtx.size
      FreshCtx.set_progId freshCtx b.progIdPtr
      FreshCtx.set_mktArr freshCtx 0
      FreshCtx.set_nArr freshCtx 0
      FreshCtx.set_trailStart freshCtx start
      FreshCtx.set_trailCnt freshCtx count
      checkAllLegsFreshLoop (b.dataPtr 1) freshCtx curSlot 0 true
      tail) (b.sPreCpi hCpi) = .ok () post) : ∃ fresh, MemStackOr b.sPre fresh (TxCommitFrame.dirtyData b []) ∧
      (∀ j, j < MAX_LEGS → Leg.read fresh (legPtrAt (b.dataPtr 1) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 1) j)) ∧
      449 ≤ fresh.stackSp.toNat ∧ fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      fresh.cpiHandler = hCpi ∧ fresh.callerProgramId = pubkeyToBytes pid ∧
      fresh.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ tail fresh = .ok () post := by
  obtain ⟨cur, clk, hClk, run⟩ := (bind_ok_iff ..).mp h
  have hKc := (kernel_getClock_iff ..).mp hClk
  have ⟨_, hClkSp, hClkCpi, _, _⟩ := getClockSlot_full rfl hKc
  subst cur
  obtain ⟨fc, _, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  obtain rfl : fc = contextPtr := by
    rw [hfc, hClkSp]
    rfl
  iterate 5 svm_peel run
  obtain ⟨_, fresh, hFresh, next⟩ := (bind_ok_iff ..).mp run
  have ⟨ff, hfresh⟩ := all_fresh (i := 0) hf (context_words clk b.progIdPtr start count) (by decide) (by decide)
    (show (MAX_LEGS.toNat - (0 : UInt64).toNat) * 40 ≤ contextPtr.toNat by decide)
    (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hFresh
  have keep {st : SvmState} (o v x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat)
      (ho : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :
      (st.writeU64 (contextPtr + o) v).mem x = st.mem x := stackOnly_preserves_accMem (stackOnly_writeU64 v ho) hx
  have sf : FreshFrame 80 (b.sPreCpi hCpi) (contextState clk b.progIdPtr start count) := by
    refine ⟨(by decide : STACK_MEM_HI.toNat - 80 ≤ contextPtr.toNat ∧ contextPtr.toNat ≤ STACK_MEM_HI.toNat), hClkCpi,
      (show (contextState clk b.progIdPtr start count).callerProgramId = clk.callerProgramId from rfl).trans
        (SvmMetaPres.getClockSlot.callerProgramId hKc),
      (show (contextState clk b.progIdPtr start count).callerSlotPrivileges = clk.callerSlotPrivileges from rfl).trans
        (clockPriv _ _ _ hKc), fun x hx => ?_⟩
    have ab : STACK_MEM_HI.toNat ≤ x.toNat := hx
    have kp (st : SvmState) (o v : Ptr) (ho : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :=
      keep (st := st) o v x ab ho
    refine Eq.trans ?_
      (WritesWithin.getClockSlot_stack_frame _ _ _ (show 40 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _)
        (show STACK_MEM_HI - 40 ≠ 0 by decide) hKc x (Nat.not_lt.mpr ab))
    simp (disch := decide) only [contextState, kp]
  have legsCtx j hj := (leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) (Nat.le_refl _) sf).trans
    (readCpi Leg.read b (legPtrAt (b.dataPtr 1) j))
  have legs j hj := (leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide)
    ff).trans (legsCtx j hj)
  have prep : MemStackOr b.sPre fresh (TxCommitFrame.dirtyData b []) := fun x hx =>
    ((sf.trans ff).above x (Nat.le_of_not_gt fun hs => hx (Or.inl hs))).trans (congrFun (b.sPreCpi_mem hCpi) x)
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  refine ⟨fresh, prep, legs, Nat.le_trans (show 449 ≤ contextPtr.toNat - 320 by decide) ff.stack.1,
    Nat.le_trans ff.stack.2 (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide), ff.cpi.trans sf.cpi,
    ff.caller.trans (sf.caller.trans hCaller0), ff.priv.trans sf.priv, hfresh.of_agree legsCtx fun x hx =>
      (sf.above x (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx)).trans
        (congrFun (b.sPreCpi_mem hCpi) x), next⟩
private theorem empty_frame_read {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} {s t : SvmState}
    (h : MemStackOr s t (TxCommitFrame.dirtyData b [])) (hv : SpanValid (b.dataPtr i.val) codec.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  stackOnly_preserves_readStruct codec (h.weaken fun _ ⟨_, hi, _, _⟩ => List.not_mem_nil hi) hv
/-! ## General (native / delegated / any-state) SPL transfer layer -/
private theorem checkedAmount (b : Slots c metas signers ix pid) (len : 9 ≤ UInt64.ofNat ix.size)
    {tail : UInt64 → SolanaM Unit} {t : SvmState}
    (run : (do
      let amount ← loadU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) 1
      SolanaM.require (amount > 0) PErr.invalidParams
      tail amount) (b.sPreCpi hCpi) = .ok () t) :
    0 < byteArrayReadU64 ix 1 ∧ tail (byteArrayReadU64 ix 1) (b.sPreCpi hCpi) = .ok () t := by
  svm_peel_body run
  rw [amount_read b len] at hreq run
  exact ⟨hreq, run⟩
private theorem withdrawCollateral_margin_check (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (a : StateSlot b 1 PortfolioHeader.size) {fresh post : SvmState}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges fresh)
    (preP : PortfolioHeader.read fresh (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1))
    {rest : SolanaM Unit}
    (h : (do
      let freeCap ← PortfolioHeader.get_capital (AccountView.dataPtr (b.slotPtr 1))
      let remFree ← checkedSub64 freeCap (byteArrayReadU64 ix 1) PErr.insufficientFunds
      let totCap ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm (AccountView.dataPtr (b.slotPtr 1)))
      SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm (AccountView.dataPtr (b.slotPtr 1))))
        PErr.insufficientMargin
      PortfolioHeader.set_capital (AccountView.dataPtr (b.slotPtr 1)) remFree
      rest) fresh = .ok () post) :
    ∃ roomBound : SvmState,
      byteArrayReadU64 ix 1 ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat +
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat ∧
      PortfolioHeader.read roomBound (b.dataPtr 1) =
        { PortfolioHeader.read fresh (b.dataPtr 1) with
          capital := (PortfolioHeader.read fresh (b.dataPtr 1)).capital - byteArrayReadU64 ix 1 } ∧
      VaultSigner hCpi pid b.sPre.callerSlotPrivileges roomBound ∧
      MemStackOr fresh roomBound (TxCommitFrame.dirtyData b [1]) ∧
      StructMemWrites (b.dataPtr 1) [{ off := PortfolioHeader.capitalOff, size := 8 }] fresh roomBound ∧
      rest roomBound = .ok () post := by
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) h
  obtain ⟨hsub, subNat, h⟩ := HandlerStepAuto.step_sub h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, addNat, h⟩ := HandlerStepAuto.step_add h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) h
  obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
  have hcap := UInt64.le_iff_toNat_le.mpr hsub
  rw [preP] at hcap
  have hmargin := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hreq)
  rw [addNat, subNat, preP] at hmargin
  obtain ⟨_, roomBound, hset, h⟩ := (bind_ok_iff ..).mp h
  have hpRun := PortfolioHeader.read_after_set_capital _ _ _ roomBound a.span hset
  refine ⟨roomBound, hcap, hmargin, hpRun.1, (storeU64_ok_iff ..).mp hset ▸ signer,
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpRun.2, hpRun.2, h⟩
/-- Lift `Dex.sub_totalCapital` and `Dex.sub_vaultBalance` in `handleWithdrawCollateral`. -/
private theorem withdrawCollateral_dex_fields (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) {roomBound post : SvmState}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges roomBound) {rest : SolanaM Unit}
    (h : (do
      let _ ← Dex.sub_totalCapital (AccountView.dataPtr (b.slotPtr 0)) (byteArrayReadU64 ix 1)
      let _ ← Dex.sub_vaultBalance (AccountView.dataPtr (b.slotPtr 0)) (byteArrayReadU64 ix 1)
      rest) roomBound = .ok () post) :
    ∃ (sc s4 : SvmState),
      Dex.read sc (b.dataPtr 0) =
        { Dex.read roomBound (b.dataPtr 0) with
          totalCapital := (Dex.read roomBound (b.dataPtr 0)).totalCapital - byteArrayReadU64 ix 1 } ∧
      (byteArrayReadU64 ix 1).toNat ≤ (Dex.read roomBound (b.dataPtr 0)).totalCapital.toNat ∧
      Dex.read s4 (b.dataPtr 0) =
        { Dex.read sc (b.dataPtr 0) with
          vaultBalance := (Dex.read sc (b.dataPtr 0)).vaultBalance - byteArrayReadU64 ix 1 } ∧
      (byteArrayReadU64 ix 1).toNat ≤ (Dex.read sc (b.dataPtr 0)).vaultBalance.toNat ∧
      VaultSigner hCpi pid b.sPre.callerSlotPrivileges s4 ∧
      MemStackOr roomBound s4 (TxCommitFrame.dirtyData b [0]) ∧ rest s4 = .ok () post := by
  obtain ⟨_, sc, ca, leD, fd, _, write1, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  obtain ⟨_, s4, va, leV, fv, _, write2, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  exact ⟨sc, s4, ca, leD, va, leV, (signer.sub write1).sub write2, fd.trans_same fv, h⟩

/-- Static token layout and access checks. No balance change is assumed. -/
structure TokenInputs (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  program : b.key 6 = splToken2022ProgId
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splToken2022ProgId
  dstOwner : (b.acct dst).owner = splToken2022ProgId
  srcMint : (b.acct src).splMint = b.key mint
  dstMint : (b.acct dst).splMint = b.key mint
  srcWrite : metaIsWritable metas (b.key src) = true
  dstWrite : metaIsWritable metas (b.key dst) = true

private theorem committed_tail (b : Slots c metas signers ix pid) {i : Fin 7}
    (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    {s t : SvmState} {a : ChainAcct}
    (old : (commitTx c metas signers s).accts (b.key i) = some a) (size : a.data.size = 165)
    (same : AccMemUnchanged t s (b.slotPtr i.val) 253) :
    (commitTx c metas signers t).accts (b.key i) = some a := by
  have hs := commitTx_writable_at_slot c metas signers s wr
    (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd)
  have ht := commitTx_writable_at_slot c metas signers t wr
    (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd)
  have eq : a = readChainAcctFromSlot s (b.key i) (b.slotPtr i.val) (b.acct i).executable :=
    Option.some.inj (old.symm.trans hs)
  have len : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = 165 :=
    (readChainAcctFromSlot_size ..).symm.trans (eq ▸ size)
  have valid := FrameAuto.slot_spanValid (slotPrefix (b := b) (i := i) (w := 253)) nd
  have bound : (b.slotPtr i.val).toNat + 253 < 2 ^ 64 := valid.2
  have owner := same.readPubkey (off := ABI.accOwnerOffset) valid (by decide)
  have lamports := same.readU64 (off := ABI.accLamportsOffset) valid (by decide)
  have length := same.readU64 (off := ABI.accDataLenOffset) valid (by decide)
  have data : readByteArray t (b.dataPtr i.val) 165 = readByteArray s (b.dataPtr i.val) 165 := by
    apply byteArray_ext_of_read_eq (by simp only [readByteArray_size])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray t _ _ k hk, byteArrayRead_readByteArray s _ _ k hk]
    have dp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have ptr := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := k) (by omega)
    exact same _ ⟨by omega, by change _ < _ + (253 : UInt64).toNat
                               change _ < _ + 253
                               omega⟩
  rw [ht, eq]
  congr 1
  change readChainAcctFromSlot t (b.key i) (b.slotPtr i.val) (b.acct i).executable =
    readChainAcctFromSlot s (b.key i) (b.slotPtr i.val) (b.acct i).executable
  simp only [readChainAcctFromSlot, AccountView.ownerPtr, length, len, owner, lamports,
    show AccountView.dataPtr (b.slotPtr i.val) = b.dataPtr i.val from rfl, data]

private theorem exact_tail {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint : Fin 7} {amount : UInt64} {s post : SvmState}
    (inputs : TokenInputs b src dst mint)
    (exactS : CollateralPostGen splToken2022ProgId b src dst mint amount s)
    (tail : MemStackOr s post (TxCommitFrame.dirtyData b [0, 1]))
    (srcClean : src ∉ ([0, 1] : List (Fin 7))) (dstClean : dst ∉ ([0, 1] : List (Fin 7))) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  have clean (i : Fin 7) (hi : i ∉ ([0, 1] : List (Fin 7))) :
      AccMemUnchanged post s (b.slotPtr i.val) 253 :=
    fun x hx => (cleanSlot_unchanged tail (slotPrefix (w := 253)) (nd i) hi x hx).symm
  obtain ⟨a, ha, oa, za, restA⟩ := exactS.srcCommit
  obtain ⟨d, hd, od, zd, restD⟩ := exactS.dstCommit
  refine { exactS with
    frame := fun x hx outside => (tail x ?_).trans (exactS.frame x hx outside)
    srcCommit := ⟨a, committed_tail b (nd src) inputs.srcWrite ha za (clean src srcClean), oa, za, restA⟩
    dstCommit := ⟨d, committed_tail b (nd dst) inputs.dstWrite hd zd (clean dst dstClean), od, zd, restD⟩ }
  exact not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx), fun h => outside (.inl h)⟩

private theorem unsigned_exact (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (inputs : TokenInputs b 3 5 4) {amount : UInt64} {dec : UInt8} {s : SvmState}
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec (b.sPreCpi hCpi) = .ok () s) :
    CollateralPostGen splToken2022ProgId b 3 5 4 amount s := by
  have pre : MemStackOr b.sPre (b.sPreCpi hCpi) (TxCommitFrame.dirtyData b [0, 1]) :=
    fun _ _ => rfl
  have hand : (b.sPreCpi hCpi).cpiHandler = hCpi := rfl
  have caller : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have lo : 376 ≤ (b.sPreCpi hCpi).stackSp.toNat := by
    change 376 ≤ STACK_MEM_HI.toNat
    decide
  have hi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  exact tokenTransferChecked_token2022_commit hp b nd (src := 3) (dst := 5) (mint := 4) (auth := 2)
    (by decide) (by decide) inputs.program ne
    inputs.srcSize inputs.dstSize inputs.srcOwner inputs.dstOwner inputs.srcMint inputs.dstMint
    inputs.srcWrite inputs.dstWrite pre hand caller lo hi run

private theorem signed_exact (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint : Fin 7} (inputs : TokenInputs b src dst mint)
    (srcN : src.val ∉ [0, 1]) (dstN : dst.val ∉ [0, 1])
    {s post : SvmState} {amount : UInt64} {dec bump : UInt8}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s)
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [0, 1]))
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr src.val) amount dec TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  exact tokenTransferCheckedSigned_token2022_commit hp b nd srcN dstN inputs.program ne
    inputs.srcSize inputs.dstSize inputs.srcOwner inputs.dstOwner inputs.srcMint inputs.dstMint
    inputs.srcWrite inputs.dstWrite pre signer.2.1 signer.2.2.1 signer.2.2.2.2.1 signer.2.2.2.2.2 run

/-- Op 6 exact committed Token-2022 accounting. -/
theorem handleDepositCollateral_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 3 5 4 → CollateralPostGen splToken2022ProgId b 3 5 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleDepositCollateral at h
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix hB h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hlink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  svm_step_one h
  obtain ⟨⟨⟩, t, hXfer, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, vd, ovV, fv, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, cd, ovC, fc, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, pd, ovP, fp, hwp, _, h⟩ := fieldStep (nd 1) a h
    (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨b, nd, fun inputs => ?_⟩
  exact exact_tail nd inputs (unsigned_exact hp ne b nd inputs hXfer)
    ((writes_join (fv.trans_same fc) fp).weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩)
    (by decide) (by decide)

/-- Exact committed accounting for the unsigned market deposit. -/
theorem handleDepositInsurance_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (run : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 3 5 4 → CollateralPostGen splToken2022ProgId b 3 5 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleDepositInsurance at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
  obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
  obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
  svm_step_one run
  obtain ⟨hstatus, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
  svm_step_one run
  obtain ⟨⟨⟩, t, hXfer, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, _, fm, _, _, run⟩ := fieldStep (nd 1) a run
    (fun v t => Market.read_after_add_insurance (b.dataPtr 1) _ v _ t a.span)
  obtain ⟨_, _, _, _, fd', _, _, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_add_totalInsurance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, _, _, fv, _, _, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
  refine ⟨b, nd, fun inputs => ?_⟩
  exact exact_tail nd inputs (unsigned_exact hp ne b nd inputs hXfer)
    ((writes_join fm (fd'.trans_same fv)).weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩)
    (by decide) (by decide)

/-- Exact committed accounting for the unsigned market deposit. -/
theorem handleDepositBuffer_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (run : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 3 5 4 → CollateralPostGen splToken2022ProgId b 3 5 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleDepositBuffer at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
  obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
  obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
  svm_step_one run
  obtain ⟨hstatus, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
  svm_step_one run
  obtain ⟨⟨⟩, t, hXfer, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, _, fm, _, _, run⟩ := fieldStep (nd 1) a run
    (fun v t => Market.read_after_add_buffer (b.dataPtr 1) _ v _ t a.span)
  obtain ⟨_, _, _, _, fd', _, _, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_add_totalBuffer (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, _, _, fv, _, _, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
  refine ⟨b, nd, fun inputs => ?_⟩
  exact exact_tail nd inputs (unsigned_exact hp ne b nd inputs hXfer)
    ((writes_join fm (fd'.trans_same fv)).weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩)
    (by decide) (by decide)

/-- Exact committed accounting for the PDA-signed market outflow. -/
theorem handleWithdrawInsurance_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (run : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 5 3 4 → CollateralPostGen splToken2022ProgId b 5 3 4
        (byteArrayReadU64 ix 1) post) := by
  unfold handleWithdrawInsurance at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
  obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
  obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
  rw [b.sPreCpi_readPubkey] at hnon
  obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
  obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
  svm_step_one run
  obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
  rw [readCpi Market.read b] at hfund
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges (b.sPreCpi hCpi) :=
    ⟨hp.toAgave, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨_, _, _, _, fm, _, write, run⟩ := fieldStep (nd 1) a run
    (fun v t => Market.read_after_sub_insurance (b.dataPtr 1) _ _ v _ t a.span)
  have signer := signer.sub write
  obtain ⟨_, _, _, _, fd', _, write, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_sub_totalInsurance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  obtain ⟨_, _, _, _, fv, _, write, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  svm_peel_body run
  have fw := writes_join fm (fd'.trans_same fv)
  have pre : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [0, 1]) :=
    fun x outside => ((fw.weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩) x outside).trans
      (congrFun (b.sPreCpi_mem hCpi) x)
  exact ⟨b, nd, fun inputs => signed_exact hp ne b nd inputs (by decide) (by decide) signer pre run⟩

/-- Exact committed accounting for the PDA-signed market outflow. -/
theorem handleWithdrawBuffer_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (run : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 5 3 4 → CollateralPostGen splToken2022ProgId b 5 3 4
        (byteArrayReadU64 ix 1) post) := by
  unfold handleWithdrawBuffer at run
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
  obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
  obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
  rw [b.sPreCpi_readPubkey] at hnon
  obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
  obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
  svm_step_one run
  obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
  rw [readCpi Market.read b] at hfund
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges (b.sPreCpi hCpi) :=
    ⟨hp.toAgave, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨_, _, _, _, fm, _, write, run⟩ := fieldStep (nd 1) a run
    (fun v t => Market.read_after_sub_buffer (b.dataPtr 1) _ _ v _ t a.span)
  have signer := signer.sub write
  obtain ⟨_, _, _, _, fd', _, write, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_sub_totalBuffer (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  obtain ⟨_, _, _, _, fv, _, write, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  svm_peel_body run
  have fw := writes_join fm (fd'.trans_same fv)
  have pre : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [0, 1]) :=
    fun x outside => ((fw.weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩) x outside).trans
      (congrFun (b.sPreCpi_mem hCpi) x)
  exact ⟨b, nd, fun inputs => signed_exact hp ne b nd inputs (by decide) (by decide) signer pre run⟩

/-- Exact committed accounting for the PDA-signed market outflow. -/
theorem handleClaimReward_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (run : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 4 5 3 → CollateralPostGen splToken2022ProgId b 4 5 3
        (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
        else byteArrayReadU64 ix 1) post) := by
  unfold handleClaimReward at run
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
  obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
  obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨auth, run⟩ := checkedTransfer nd rewardSlots sig (by decide) run
  obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
  rw [b.sPreCpi_readPubkey] at hnon
  replace run := SvmPeel.bind_loadU64_ok run
  rw [amount_read b (of_decide_eq_true len)] at run
  svm_step_one run
  obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
  replace hpos := of_decide_eq_true hpos
  have hP1 : AccountView.dataPtr (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, (⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ : LeanSVM.ByteSlice),
      b.progIdPtr).2.fst = b.dataPtr 1 := rfl
  rw [hP1, readCpi Market.read b] at hpos hfund run
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges (b.sPreCpi hCpi) :=
    ⟨hp.toAgave, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨_, _, _, _, fm, _, write, run⟩ := fieldStep (nd 1) a run
    (fun v t => Market.read_after_sub_rewardAccrued (b.dataPtr 1) _ _ v _ t a.span)
  have signer := signer.sub write
  obtain ⟨_, _, _, _, fd', _, write, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_sub_totalRewards (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  obtain ⟨_, _, _, _, fv, _, write, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  svm_peel_body run
  have fw := writes_join fm (fd'.trans_same fv)
  have pre : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [0, 1]) :=
    fun x outside => ((fw.weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩) x outside).trans
      (congrFun (b.sPreCpi_mem hCpi) x)
  exact ⟨b, nd, fun inputs => signed_exact hp ne b nd inputs (by decide) (by decide) signer pre run⟩

/-- Op 7 exact committed Token-2022 accounting after the freshness and margin checks. -/
theorem handleWithdrawCollateral_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 5 3 4 → CollateralPostGen splToken2022ProgId b 5 3 4 (byteArrayReadU64 ix 1) post) := by
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, parsed, h⟩
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl parsed
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨hOwner, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  obtain ⟨fresh, prep, _, hSpLo, hSpHi, hCpiF, hCalF, hPrivF, hfresh, h⟩ := withdraw_fresh aFull.span h
  let amount := byteArrayReadU64 ix 1
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges fresh := 
    ⟨hp.toAgave, hCpiF, hCalF, hPrivF, hSpLo, hSpHi⟩
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  dsimp only [Fin.val_zero, Fin.val_one] at preP preD
  obtain ⟨sCap, hcap, hmargin, hpPost, signer, fp, hpWrite, h⟩ :=
    withdrawCollateral_margin_check b nd a signer preP h
  obtain ⟨sc, s4, ca, leD, va, leV, signer, fdv, h⟩ := withdrawCollateral_dex_fields b nd d signer h
  svm_peel_body h
  have fwCpi : MemStackOr fresh s4 (TxCommitFrame.dirtyData b [1, 0]) := writes_join fp fdv
  have fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (fwCpi x hnot).trans (prep x fun hOr => hOr.elim (hnot ∘ Or.inl) fun ⟨_, hi, _⟩ => by simp at hi)
  have pre : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [0, 1]) :=
    fw.weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩
  exact ⟨b, nd, fun inputs => signed_exact hp ne b nd inputs (by decide) (by decide) signer pre h⟩

/-- The checked word equations imply exact natural subtraction and addition in the committed database. -/
theorem CollateralPostGen.naturalAccounting {b : Slots c metas signers ix pid}
    {src dst mint : Fin 7} {amount : UInt64} {post : SvmState}
    (h : CollateralPostGen splToken2022ProgId b src dst mint amount post) :
    (∃ a, (commitTx c metas signers post).accts (b.key src) = some a ∧
      a.splAmount.toNat = (b.acct src).splAmount.toNat - amount.toNat) ∧
    (∃ a, (commitTx c metas signers post).accts (b.key dst) = some a ∧
      a.splAmount.toNat = (b.acct dst).splAmount.toNat + amount.toNat) := by
  obtain ⟨a, ha, _, _, _, _, _, _, funded, debit, _⟩ := h.srcCommit
  obtain ⟨d, hd, _, _, _, _, _, _, room, credit, _⟩ := h.dstCommit
  exact ⟨⟨a, ha, debit ▸ u64_sub_toNat_noWrap funded⟩,
    ⟨d, hd, credit ▸ u64_add_toNat_noWrap room⟩⟩

open Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqEnv4

/-- Liquidation permits the victim portfolio in addition to the dex and market state. -/
structure LiquidationTransferPost (dirty : List Nat) (tokenProg : Pubkey) (b : Slots c metas signers ix pid)
    (src dst mint : Fin 7) (amount : UInt64) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (DirtyData b dirty x ∨ CollateralTransferFootprint tokenProg (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = tokenProg
  dstOwner : (b.acct dst).owner = tokenProg
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0

structure LiquidationTransferRun (b : Slots c metas signers ix pid) (src dst mint : Fin 7)
    (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) where
  before : SvmState
  after : SvmState
  ixPtr : UInt64
  infosPtr : UInt64
  infosLen : UInt64
  seedsPtr : UInt64
  seedsLen : UInt64
  inv : CpiInvocation
  propMem : UInt64 → UInt8
  srcInfo : CpiAccountInfo
  mintInfo : CpiAccountInfo
  dstInfo : CpiAccountInfo
  authInfo : CpiAccountInfo
  handler : before.cpiHandler = h
  decode : inv = decodeCpiInvocation before.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    before.callerProgramId before.txDataAllocated before.callerSlotPrivileges
  syscall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen before = .ok 0 after
  infos : inv.infos = [srcInfo, mintInfo, dstInfo, authInfo]
  token2022 : isToken2022Inv before.mem inv
  opcode : before.mem inv.dataPtr = 12
  amountEncoded : memReadU64 before.mem (inv.dataPtr + 1) = amount
  call : h before.mem inv = (0, propMem)
  source : Token2022AccountReadback b src mint before.mem propMem srcInfo post
  destination : Token2022AccountReadback b dst mint before.mem propMem dstInfo post
  destinationDelegate : ∀ a', (commitTx c metas signers post).accts (b.key dst) = some a' →
    a'.splDelegateOpt = (b.acct dst).splDelegateOpt
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1, 2] x ∨
      CollateralTransferFootprint splToken2022ProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x

/-- Exact committed accounting follows from the Token-2022 policy and callee semantics.
    The run's caller readbacks contain no assumed balance change. -/
theorem liquidationTransfer_commit
    {hCpi : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64) (post : SvmState)
    (run : LiquidationTransferRun b src dst mint amount hCpi post) :
    LiquidationTransferPost [0, 1, 2] splToken2022ProgId b src dst mint amount post := by
  have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ run.token2022 run.call
  obtain ⟨source, mintInfo, dest, auth, infos, _, _, funded, room, debit, credit, _⟩ :=
    token2022_transferChecked_effect run.token2022 run.opcode canonical
  rw [run.infos] at infos
  simp only [List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
  rw [run.amountEncoded, run.source.amountPre] at funded debit
  rw [run.amountEncoded, run.destination.amountPre] at room credit
  obtain ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, balanceA, magicA⟩ :=
    run.source.committed
  obtain ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, _, balanceD, magicD⟩ :=
    run.destination.committed
  have debitWord : a.splAmount = (b.acct src).splAmount - amount := by
    apply UInt64.toNat_inj.mp
    rw [balanceA, debit, UInt64.toNat_sub_of_le]
    exact UInt64.le_iff_toNat_le.mpr funded
  have creditWord : d.splAmount = (b.acct dst).splAmount + amount := by
    apply UInt64.toNat_inj.mp
    rw [balanceD, credit, u64_add_toNat_noWrap room]
  exact ⟨(fun x hx hn => run.frame x hx fun h => hn (h.imp_left dirty_lift)),
    run.source.size, run.destination.size, run.source.owner, run.destination.owner,
    run.source.mintPre, run.destination.mintPre,
    ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, funded, debitWord, magicA⟩,
    ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, run.destinationDelegate d foundD,
      room, creditWord, magicD⟩⟩

theorem liquidation_preserves_token (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1, 2]) {s t : SvmState} {dirty : List (Fin 7)}
    (tail : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1, 2]) :
    ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      t.mem x = s.mem x := by
  intro x hx
  have hiInfo := b.slot_info (nd i)
  have hoOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hInI : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
    unfold inSlotFull inSpanNat
    rcases hx with hx | hx
    · unfold inSpan at hx
      omega
    · unfold inSpanNat at hx
      omega
  have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSlotFull inSpanNat at hInI
    exact Nat.le_trans hiInfo.1 hInI.1
  have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine tail x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hStackLt hLo), ?_⟩)
  rintro ⟨j, hj, ndj, hd⟩
  obtain ⟨j', hj', hEq⟩ := List.mem_map.mp hj
  have hjEq : j = j' := Fin.ext hEq.symm
  have hj01 := hjEq ▸ sub j' hj'
  have hne : j ≠ i := fun eq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj01
    rcases hj01 with rfl | rfl | rfl
    all_goals exact hiN (by simp [← eq])
  have hdBase := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by
    have := (b.slot_info ndj).2.1
    omega)
  change (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 at hdBase
  rcases TxCommitFrame.slotDisjoint hne ndj (nd i) with hsep | hsep
  all_goals
    unfold inSpanNat at hd
    unfold inSlotFull inSpanNat at hInI
    omega
noncomputable def liquidationTransferRun_of_signed
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1, 2]) (hdstN : dst.val ∉ [0, 1, 2])
    (hTok : b.key 6 = splToken2022ProgId) (_hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1, 2]))
    (hHand0 : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    LiquidationTransferRun b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  as_aux_lemma =>
    rw [tcs_def] at run
    obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    obtain ⟨hA, hAHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
    obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
    have hs2 := storeU64_ok_elim hW0
    obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
    have hs3 := storeU64_ok_elim hW1
    obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
    have hs4 := storeU64_ok_elim hW2
    obtain ⟨_, sA0, hW3, run⟩ := (bind_ok_iff ..).mp run
    have hsA0 := storeU64_ok_elim hW3
    have ha32 := ptr_add (b := a) 32 32 (by omega)
    rw [show a + 40 = a + 32 + 8 from (by
          rw [u64_add_assoc]
          rfl),
      show a + 88 = a + 32 + 56 from (by
          rw [u64_add_assoc]
          rfl)] at run
    obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) run
    have hsA0Eq : sA0 = writePubkey s1 a
        ⟨b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val⟩ := by
      rw [hsA0, hs4, hs3, hs2, u64_add_0]
      rfl
    have hS4 := store4_u64_spec (a := a) (v0 := b.slotPtr src.val) (v1 := b.slotPtr mint.val)
      (v2 := b.slotPtr dst.val) (v3 := b.slotPtr auth.val) (s := s1) (by omega)
    have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
      rw [hPdaOut x (fun hin => hx ⟨by
            unfold inSpanNat at hin
            omega, by
            unfold inSpanNat at hin
            omega⟩),
        hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by
            unfold inSpanNat at hin
            omega⟩), hs1]
    have hAbvA := stack_preserves_above_accLo (by omega) hAOut
    have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hPdaOut x (fun hin => by
            unfold inSpan at hx
            unfold inSpanNat at hin
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
    have hAEqState : sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
        sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
      rw [hAH, hAC, hAPriv, hASp, hsA0Eq, hs1]
      exact ⟨rfl, rfl, rfl, rfl⟩
    let signersPtr : Ptr := a + 88
    rw [show a + 32 + 56 = a + 88 from (by
      rw [u64_add_assoc]
      rfl)] at hExec
    have hAH := hAEqState.1
    have hAC := hAEqState.2.1
    have hAPriv := hAEqState.2.2.1
    have hASp := hAEqState.2.2.2
    have hALo : 344 ≤ a.toNat := by omega
    have hAHi : a.toNat ≤ STACK_MEM_HI.toNat := by omega
    have hA0 : sA.readU64 a = b.slotPtr src.val := by
      rw [hEq0 a (by omega), hsA0Eq]
      exact hS4.1
    have hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val := by
      rw [hEq0 _ (by
        rw [ptr_add 8 8 (by omega)]
        omega), hsA0Eq]
      exact hS4.2.1
    have hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val := by
      rw [hEq0 _ (by
        rw [ptr_add 16 16 (by omega)]
        omega), hsA0Eq]
      exact hS4.2.2.1
    have hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val := by
      rw [hEq0 _ (by
        rw [ptr_add 24 24 (by omega)]
        omega), hsA0Eq]
      exact hS4.2.2.2.1
    have hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId :=
      (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd 6))).1.trans hTok
    have infoOf (i : Fin 7) := b.slot_info (nd i)
    have hTok := infoOf 6
    have h6v : (6 : Fin 7).val = 6 := rfl
    rw [h6v] at hTok
    have hSrc := infoOf src
    have hDst := infoOf dst
    have hMint := infoOf mint
    have hAuth := infoOf auth
    dsimp only at hTok hSrc hDst hMint hAuth
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots pre (nd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (nd i) (hdrU i)
    unfold mirrorExecTransferChecked at hExec
    obtain ⟨v0, sL0, hL0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL0⟩ := loadU64_ok_elim hL0
    obtain ⟨v1, sL1, hL1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL1⟩ := loadU64_ok_elim hL1
    obtain ⟨v2, sL2, hL2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL2⟩ := loadU64_ok_elim hL2
    obtain ⟨v3, sL3, hL3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rfl, hsL3⟩ := loadU64_ok_elim hL3
    rw [hsL3, hsL2, hsL1, hsL0, u64_add_0, hA0, hA1, hA2, hA3] at hExec
    obtain ⟨buf, s1, hAlloc, hExec⟩ := (bind_ok_iff ..).mp hExec
    have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
    obtain ⟨_, sD0, hD0, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD0 := storeU8_ok_elim hD0
    obtain ⟨_, sD1, hD1, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD1 := storeU64_ok_elim hD1
    obtain ⟨_, sD2, hD2, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hsD2 := storeU8_ok_elim hD2
    obtain ⟨_, sM0, hM0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM1, hM1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM2, hM2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sM3, hM3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI0, hI0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI1, hI1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI2, hI2, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI3, hI3, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sPrep, hIx, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨rc, post', hSys, hReq⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨hRc0, hEqPost⟩ := require_ok_elim hReq
    subst hEqPost
    have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
    subst hRcEq
    simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
      show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
      show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
    have hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by
      have h344 : (344 : UInt64).toNat = 344 := rfl
      rw [← h344, hBufHi, hASp]
      exact hAHi
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have h80 : (80 : UInt64).toNat = 80 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h160 : (160 : UInt64).toNat = 160 := rfl
    have h216 : (216 : UInt64).toNat = 216 := rfl
    have h272 : (272 : UInt64).toNat = 272 := rfl
    have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
    have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hP : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
      fun c hc => u64_add_toNat_noWrap (by omega)
    have h328 := ptr_add (b := buf) 328 328 (by omega)
    have h329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
    have h337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
    have hWData : ∀ x, ¬ inSpanNat (buf + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
      rw [hsD2, hsD1, hsD0, hs1Eq, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
            rw [h, h337]
            omega, by
            rw [h, h337]
            omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega)
          (fun hin => hx ⟨by
              have := hin.1
              omega, by
              have := hin.2
              have : (8 : UInt64).toNat = 8 := rfl
              omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
            rw [h]
            omega, by
            rw [h]
            omega⟩)]
    have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 40 40 (by omega)]
      omega) hM0
    have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 56 56 (by omega)]
      omega) hM1
    have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 72 72 (by omega)]
      omega) hM2
    have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by
      rw [ptr_add 88 88 (by omega)]
      omega) hM3
    have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 104 104 (by omega)]
      omega) hI0
    have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 160 160 (by omega)]
      omega) hI1
    have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 216 216 (by omega)]
      omega) hI2
    have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by
      rw [ptr_add 272 272 (by omega)]
      omega) hI3
    have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
    have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 →
        ¬ inSpanNat buf 344 x → ¬ inSpanNat (buf + c) len x :=
      fun c len x hcl hx hin => hx ⟨by
          have := hin.1
          rw [hP c (by omega)] at this
          omega, by
          have := hin.2
          rw [hP c (by omega)] at this
          omega⟩
    have hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x := fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by
          unfold inSpanNat at hin
          omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx),
        hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx),
        hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
    have hAboveEq := stack_preserves_above_accLo hBufNW hPrepOut
    have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x :=
      fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
    have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
        (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = sA.mem x) →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = sA.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
      rw [h1 x fun hin => by
      unfold inSpanNat at hin
      rw [hP c (by omega)] at hin
      omega]
      exact h2 x hx
    have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2
      (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
        (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2
          (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 (stack_preserves_above_accLo (by omega) hWData))))
    have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
    have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
    have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
    have hRS0 := accHeader_eq_of_above hSrc.1 (by omega) hAbvM3
    have hRS1 := accHeader_eq_of_above hMint.1 (by omega) hAbvI0
    have hRS2 := accHeader_eq_of_above hDst.1 (by omega) hAbvI1
    have hRS3 := accHeader_eq_of_above hAuth.1 (by omega) hAbvI2
    have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 →
        c2.toNat + l2 ≤ 344 → (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) →
        ∀ x, inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x :=
      fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
        unfold inSpanNat at hx hin
        rw [hP c1 (by omega)] at hx
        rw [hP c2 (by omega)] at hin
        omega
    have hInfo0 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := sA) (ptr := buf + 104)
      (acc := b.slotPtr src.val) (by
        rw [ptr_add 104 104 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 104 104 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
          hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
          hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
      hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1
      hS_I0.2.2.2.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1)
      (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
    have hInfo1 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := sA) (ptr := buf + 160)
      (acc := b.slotPtr mint.val) (by
        rw [ptr_add 160 160 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 160 160 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
          hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
      hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1
      hS_I1.2.2.2.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1)
      (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
    have hInfo2 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := sA) (ptr := buf + 216)
      (acc := b.slotPtr dst.val) (by
        rw [ptr_add 216 216 (by omega)]
        omega)
      (fun x hx => by
        rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 216 216 (by omega)] at hx
            omega),
          hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
      hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1
      hS_I2.2.2.2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1)
      (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
    have hInfo3 := decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI3) (s0 := sA) (ptr := buf + 272)
      (acc := b.slotPtr auth.val) (by
        rw [ptr_add 272 272 (by omega)]
        omega)
      (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x
        (fun hin => by
            unfold inSpanNat at hx hin
            rw [ptr_add 272 272 (by omega)] at hx
            omega))
      hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hRS3.1) hS_I3.2.2.2.2.2.2.2.1
      hS_I3.2.2.2.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.1)
      (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.2)
    obtain ⟨_, _, hPrivOk, proposedMem, hHandCall, hSpPost, hHandPost, hCallerPost, _, hMemPost, _, _⟩ :=
      sysInvokeSignedC_ok0_elim buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep post hSys
    have hPrepSp : sPrep.stackSp = buf := by
      rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hsD2, hsD1, hsD0, hs1Eq]
      rfl
    have hD2_st : sD2.cpiHandler = sA.cpiHandler ∧ sD2.callerProgramId = sA.callerProgramId ∧
        sD2.callerSlotPrivileges = sA.callerSlotPrivileges := by
      rw [hsD2, hsD1, hsD0, hs1Eq]
      exact ⟨rfl, rfl, rfl⟩
    have hPrepHand : sPrep.cpiHandler = hCpi := by
      rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1,
        hD2_st.1, hAH, hHand0]
    have hPrepCaller : sPrep.callerProgramId = s0.callerProgramId := by
      rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1,
        hS_M0.2.2.1, hD2_st.2.1, hAC]
    have hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := by
      rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI3,
        writeAccountInfo_callerSlotPrivileges hI2, writeAccountInfo_callerSlotPrivileges hI1,
        writeAccountInfo_callerSlotPrivileges hI0, writeMeta_callerSlotPrivileges hM3,
        writeMeta_callerSlotPrivileges hM2, writeMeta_callerSlotPrivileges hM1,
        writeMeta_callerSlotPrivileges hM0, hD2_st.2.2, hAPriv]
    rw [hPrepHand] at hHandCall
    let inv := decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
      sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr (b.slotPtr 6) := hS_Ix.2.2.2.2.1
    have hInvMetasPtr : inv.metasPtr = buf + 40 := hS_Ix.2.2.2.2.2.1
    have hInvMetasLen : inv.metasLen = 4 := hS_Ix.2.2.2.2.2.2.1
    have hInvInfos : inv.infos = [tcInfo sA (buf + 104) (b.slotPtr src.val),
        tcInfo sA (buf + 160) (b.slotPtr mint.val), tcInfo sA (buf + 216) (b.slotPtr dst.val),
        tcInfo sA (buf + 272) (b.slotPtr auth.val)] := by
      show decodeCpiInfos sPrep.mem (buf + 104) 4 = _
      unfold decodeCpiInfos
      rw [hInfo0, show buf + 104 + 56 = buf + 160 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo1, show buf + 160 + 56 = buf + 216 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo2, show buf + 216 + 56 = buf + 272 by
      rw [u64_add_assoc]
      rfl]
      unfold decodeCpiInfos
      rw [hInfo3]
      rfl
    have hProgKey22 : readPubkey sPrep inv.progKeyPtr = splToken2022ProgId := by
      rw [hInvProg]
      have hkp := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPrepAbv x (by
            unfold inSpan at hx
            omega)).trans hTok22
    have hDataEq : ∀ x, inSpanNat (buf + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
      rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by
            unfold inSpanNat at hx hin
            omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
    have hOp12 : sPrep.mem (buf + 328) = 12 := by
      rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hsD2, hsD1, hsD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by
          have := congrArg UInt64.toNat h
          omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
          unfold inSpan at hin
          omega), mem_writeU8_same]
    have hAmt : memReadU64 sPrep.mem (buf + 328 + 1) = amount := by
      rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
        unfold inSpan at hx
        have : (8 : UInt64).toNat = 8 := rfl
        rw [hDataEq x ⟨by omega, by omega⟩, hsD2, mem_writeU8_ne _ _ x _ (fun h => by
          subst h
          omega)]),
        hsD1, SvmState.readU64_writeU64_same]
    have h22 : isToken2022Inv sPrep.mem inv :=
      (isProgInv_iff_readPubkey splToken2022ProgId sPrep inv).mpr hProgKey22
    have hop : sPrep.mem inv.dataPtr = 12 := by
      rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]
      exact hOp12
    have hamount : memReadU64 sPrep.mem (inv.dataPtr + 1) = amount := by
      rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]
      exact hAmt
    have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ h22 hHandCall
    obtain ⟨si, mi, di, ai, infos, checks, proposed, funded, room, debit, credit,
      patchFrame, metadata, calleePrefix⟩ := token2022_transferChecked_effect h22 hop canonical
    clear funded room debit credit calleePrefix
    rw [hInvInfos] at infos
    simp only [List.cons.injEq, and_true] at infos
    obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
    have fields := checks
    simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fields
    simp only [and_assoc] at fields
    obtain ⟨_, _, _, _, _, _, _, w0, w2, _, ownS, ownD, lenS, lenD, stS, stD, rest⟩ := fields
    clear rest
    have sizeOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).data.size = 165 := by
      rcases hi with rfl | rfl
      · exact srcSize
      · exact dstSize
    have ownerOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).owner = splToken2022ProgId := by
      rcases hi with rfl | rfl
      · exact srcOwner
      · exact dstOwner
    have mintOf (i : Fin 7) (hi : i = src ∨ i = dst) : (b.acct i).splMint = b.key mint := by
      rcases hi with rfl | rfl
      · exact srcMint
      · exact dstMint
    have cleanOf (i : Fin 7) (hi : i = src ∨ i = dst) : i.val ∉ [0, 1, 2] := by
      rcases hi with rfl | rfl
      · exact hsrcN
      · exact hdstN
    have dpOff (i : Fin 7) (k : Nat) (hk : k ≤ 165) :
        (b.dataPtr i.val + UInt64.ofNat k).toNat = (b.slotPtr i.val).toNat + 88 + k := by
      have hi := infoOf i
      have hd := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hd
      rw [u64_add_ofNat_toNat_noWrap (by omega), hd]
    have beforeData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : sPrep.mem x = b.sPre.mem x := by
      have bounds := infoOf i
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      unfold inSpanNat at hx
      exact (hPrepAbv x (by omega)).trans
        (liquidation_preserves_token b nd (cleanOf i hi) pre (by decide) x (Or.inr ⟨by omega, by
          rw [sizeOf i hi]
          omega⟩))
    have preBytes (i : Fin 7) (hi : i = src ∨ i = dst) (k : Nat) (hk : k < 165) :
        byteArrayRead (b.acct i).data k = sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) := by
      have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      have kp := dpOff i k (by omega)
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have fit : k < (b.acct i).data.size := by
        rw [sizeOf i hi]
        exact hk
      have equal := (ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data k fit
      change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat k) = _ at equal
      exact equal.symm.trans (beforeData i hi _ ⟨by omega, by omega⟩).symm
    have propFrame (x : Ptr) (hx : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x) :
        proposedMem x = sPrep.mem x := by
      apply patchFrame
      intro patch member
      unfold Token2022Cpi.transferPatches at member
      dsimp only at member
      split at member
      · split at member
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with (rfl | rfl) | (rfl | rfl)
          · exact fun h => hx (Or.inl h)
          · exact fun h => hx (Or.inr (Or.inl h))
          · exact fun h => hx (Or.inr (Or.inr (Or.inr h)))
          · exact fun h => hx (Or.inr (Or.inr (Or.inl h)))
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with (rfl | rfl) | rfl
          · exact fun h => hx (Or.inl h)
          · exact fun h => hx (Or.inr (Or.inl h))
          · exact fun h => hx (Or.inr (Or.inr (Or.inr h)))
      · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact fun h => hx (Or.inl h)
        · exact fun h => hx (Or.inr (Or.inl h))
    have geometry : Token2022Cpi.transferGeometry
        (tcInfo sA (buf + 104) (b.slotPtr src.val)) (tcInfo sA (buf + 216) (b.slotPtr dst.val)) := by
      have f := checks
      simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, decide_eq_true_eq] at f
      exact f.1.2
    have separated := geometry.2.2
    change Token2022Cpi.apart (b.dataPtr src.val) 165 (b.dataPtr dst.val) 165 at separated
    have stable (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpan (b.dataPtr i.val) 64 x ∨ inSpan (b.dataPtr i.val + 108) 1 x ∨
          (i = dst ∧ inSpan (b.dataPtr i.val + 72) 4 x)) : proposedMem x = sPrep.mem x := by
      apply propFrame
      have s0 := dpOff src 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
      have s64 := dpOff src 64 (by decide)
      change (b.dataPtr src.val + 64).toNat = (b.slotPtr src.val).toNat + 88 + 64 at s64
      have s72 := dpOff src 72 (by decide)
      change (b.dataPtr src.val + 72).toNat = (b.slotPtr src.val).toNat + 88 + 72 at s72
      have s121 := dpOff src 121 (by decide)
      change (b.dataPtr src.val + 121).toNat = (b.slotPtr src.val).toNat + 88 + 121 at s121
      have d0 := dpOff dst 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at d0
      have d64 := dpOff dst 64 (by decide)
      change (b.dataPtr dst.val + 64).toNat = (b.slotPtr dst.val).toNat + 88 + 64 at d64
      have i0 := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at i0
      have i72 := dpOff i 72 (by decide)
      change (b.dataPtr i.val + 72).toNat = (b.slotPtr i.val).toNat + 88 + 72 at i72
      have i108 := dpOff i 108 (by decide)
      change (b.dataPtr i.val + 108).toNat = (b.slotPtr i.val).toNat + 88 + 108 at i108
      unfold Token2022Cpi.apart at separated
      change ¬ (inSpan (b.dataPtr src.val + 64) 8 x ∨ inSpan (b.dataPtr dst.val + 64) 8 x ∨
        inSpan (b.dataPtr src.val + 72) 36 x ∨ inSpan (b.dataPtr src.val + 121) 8 x)
      change ¬ ((_ ≤ _ ∧ _ < _ + 8) ∨ (_ ≤ _ ∧ _ < _ + 8) ∨
        (_ ≤ _ ∧ _ < _ + 36) ∨ (_ ≤ _ ∧ _ < _ + 8))
      change (_ ≤ _ ∧ _ < _ + 64) ∨ (_ ≤ _ ∧ _ < _ + 1) ∨
        (i = dst ∧ (_ ≤ _ ∧ _ < _ + 4)) at hx
      rcases hx with hx | hx | ⟨eq, hx⟩
      · rcases hi with rfl | rfl
        all_goals omega
      · rcases hi with rfl | rfl
        all_goals omega
      · subst i
        omega
    have postData (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.dataPtr i.val) 165 x) : post.mem x = proposedMem x := by
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have wr : cpiMetaAllowsWrite sPrep.mem inv (tcInfo sA (if i = src then buf + 104 else buf + 216)
          (b.slotPtr i.val)) = true := by
        rcases hi with hs | ht
        · subst i
          simpa only [↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
        · subst i
          by_cases he : dst = src
          · rw [he]
            simpa only [↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0
          · simpa only [he, ↓reduceIte] using cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2
      have own : memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) inv.progKeyPtr = true := by
        rcases hi with rfl | rfl
        · exact ownS
        · exact ownD
      have len : (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)).dataLen = 165 := by
        rcases hi with hs | ht
        · subst i
          exact lenS
        · subst i
          exact lenD
      have member : tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val) ∈ inv.infos := by
        rw [hInvInfos]
        rcases hi with rfl | rfl
        · simp
        · split
          · rename_i he
            simp [he]
          · simp
      have allowed := cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x member wr own
        (by rw [len]
            decide) (by rw [len]
                        decide) (by
          rw [len, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by exact hx.1)]
          change x.toNat - (b.dataPtr i.val).toNat < 165
          have lower := hx.1
          have upper := hx.2
          omega)
      rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _ allowed]
      rfl
    have metadataPost (i : Fin 7) (hi : i = src ∨ i = dst) :
        accOwner post (b.slotPtr i.val) = (b.acct i).owner ∧
        post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165 := by
      have bounds := infoOf i
      have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      have member : tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val) ∈ inv.infos := by
        rw [hInvInfos]
        rcases hi with hs | ht
        · subst i
          simp
        · subst i
          split
          · rename_i he
            simp [he]
          · simp
      have md := metadata _ member
      have ownerKeep : ∀ x, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x →
          post.mem x = s0.mem x := by
        intro x hx
        have hm := md.1 x hx
        have low : ACC_MEM_LO.toNat ≤ x.toNat := by
          exact Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)
        rw [hMemPost x, hm, ite_self]
        exact hPrepAbv x low
      have addr : b.slotPtr i.val + ABI.accLamportsOffset + 8 =
          b.slotPtr i.val + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      have lengthKeep : ∀ x, inSpan (b.slotPtr i.val + ABI.accDataLenOffset) 8 x →
          post.mem x = s0.mem x := by
        intro x hx
        have hm := md.2.2 x (addr.symm ▸ hx)
        have low : ACC_MEM_LO.toNat ≤ x.toNat := by
          exact Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)
        rw [hMemPost x, hm, ite_self]
        exact hPrepAbv x low
      refine ⟨(readPubkey_eq_of_memEqRange (by omega) ownerKeep).trans (hdr i).2.1, ?_⟩
      rw [readU64_eq_of_memEqRange (by omega) lengthKeep, (hdr i).2.2.1, sizeOf i hi]
      rfl
    have readback (i : Fin 7) (hi : i = src ∨ i = dst) :
        Token2022AccountReadback b i mint sPrep.mem proposedMem
          (tcInfo sA (if i = src then buf + 104 else buf + 216) (b.slotPtr i.val)) post ∧
        (i = dst → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
          a'.splDelegateOpt = (b.acct i).splDelegateOpt) := by
      have sz := sizeOf i hi
      have hd := dpOff i 0 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at hd
      have bounds := infoOf i
      have valid : SpanValid (b.dataPtr i.val) 165 := by
        constructor
        · exact Nat.le_trans (by decide) (Nat.le_trans bounds.1 (by omega))
        · change (b.dataPtr i.val).toNat + 165 < 2 ^ 64
          omega
      have writable : metaIsWritable metas (b.key i) = true := by
        rcases hi with rfl | rfl
        · exact srcWrite
        · exact dstWrite
      have rd := TxCommitFrame.readback_of_fields ⟨nd i, writable⟩ (metadataPost i hi).1
        ((congrArg UInt64.toNat (metadataPost i hi).2).trans sz.symm)
      let account := (commitTx c metas signers post).acctOrEmpty (b.key i)
      have bytes (k : Nat) (hk : k < 165) :
          byteArrayRead account.data k = proposedMem (b.dataPtr i.val + UInt64.ofNat k) := by
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ (by omega)]
        exact postData i hi _ ⟨by omega, by omega⟩
      have same (k : Nat) (hk : k < 165)
          (keep : proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k :=
        (bytes k hk).trans (keep.trans (preBytes i hi k hk).symm)
      have fieldPrefix (k : Nat) (hk : k < 64) :
          byteArrayRead account.data k = byteArrayRead (b.acct i).data k := by
        apply same k (by omega)
        apply stable i hi _ (Or.inl ?_)
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        change _ ≤ _ ∧ _ < _ + 64
        exact ⟨by omega, by omega⟩
      have mintEq : account.splMint = b.key mint :=
        (byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)).trans (mintOf i hi)
      have ownerEq : account.splOwner = (b.acct i).splOwner :=
        byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (32 + k) (by omega)
      have stateEq : account.splState = 1 := by
        rw [ChainAcct.splState, bytes 108 (by decide), show UInt64.ofNat 108 = 108 from rfl]
        have eq : proposedMem (b.dataPtr i.val + 108) = sPrep.mem (b.dataPtr i.val + 108) :=
          stable i hi _ (Or.inr (Or.inl ⟨Nat.le_refl _, by
            change _ < _ + 1
            omega⟩))
        rw [eq]
        rcases hi with rfl | rfl
        · exact stS
        · exact stD
      have amountPre : memReadU64 sPrep.mem (b.dataPtr i.val + 64) = (b.acct i).splAmount := by
        have read := rb_u64_of_mem (s := sPrep) (ba := (b.acct i).data)
          (p := b.dataPtr i.val) (sz := 165) (off := 64) (preBytes i hi) valid (by decide)
        exact (memReadU64_eq_readU64 sPrep _).trans read.symm
      have amountPost : account.splAmount = memReadU64 proposedMem (b.dataPtr i.val + 64) := by
        have read := rb_u64_of_mem (s := { mem := proposedMem }) (ba := account.data)
          (p := b.dataPtr i.val) (sz := 165) (off := 64) bytes valid (by decide)
        exact read.trans (memReadU64_eq_readU64 { mem := proposedMem } _).symm
      have delegateEq (keep : ∀ k : Nat, 72 ≤ k → k < 76 →
          proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
            sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
          account.splDelegateOpt = (b.acct i).splDelegateOpt := by
        apply byteArrayReadU32_eq_of_bytes
        intro k hk
        exact same (72 + k) (by omega) (keep (72 + k) (by omega) (by omega))
      have destinationDelegate (eq : i = dst) : account.splDelegateOpt = (b.acct i).splDelegateOpt := by
        apply delegateEq
        intro k hlo hhi
        have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        have kp := dpOff i k (by omega)
        have p72 := dpOff i 72 (by decide)
        change (b.dataPtr i.val + 72).toNat = (b.slotPtr i.val).toNat + 88 + 72 at p72
        have within : inSpan (b.dataPtr i.val + 72) 4 (b.dataPtr i.val + UInt64.ofNat k) := by
          change (b.dataPtr i.val + 72).toNat ≤ (b.dataPtr i.val + UInt64.ofNat k).toNat ∧
            (b.dataPtr i.val + UInt64.ofNat k).toNat < (b.dataPtr i.val + 72).toNat + 4
          omega
        exact stable i hi _ (Or.inr (Or.inr ⟨eq, within⟩))
      have delegateZero (zero : (b.acct i).splDelegateOpt = 0) : account.splDelegateOpt = 0 := by
        rcases hi with hs | ht
        · subst i
          have preZero : memReadU32 sPrep.mem (b.dataPtr src.val + 72) = 0 := by
            have eq := rb_u32_of_mem (s := sPrep) (ba := (b.acct src).data)
              (p := b.dataPtr src.val) (sz := 165) (off := 72) (preBytes src (Or.inl rfl)) valid (by decide)
            exact (memReadU32_eq_readU32 sPrep _).trans (eq.symm.trans zero)
          have notDelegated : Token2022Cpi.delegated sPrep.mem
              (tcInfo sA (buf + 104) (b.slotPtr src.val))
              (tcInfo sA (buf + 160) (b.slotPtr mint.val))
              (tcInfo sA (buf + 272) (b.slotPtr auth.val)) = false := by
            change ((!Token2022Cpi.permanentDelegate sPrep.mem
                (tcInfo sA (buf + 160) (b.slotPtr mint.val))
                (tcInfo sA (buf + 272) (b.slotPtr auth.val)) &&
              (memReadU32 sPrep.mem (b.dataPtr src.val + 72) == 1)) &&
              memEq32 sPrep.mem (b.dataPtr src.val + 76) (AccountView.keyPtr (b.slotPtr auth.val))) = false
            rw [preZero, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false, Bool.false_and]
          apply Eq.trans (delegateEq ?_) zero
          intro k hlo hhi
          rw [proposed]
          apply Token2022Cpi.applyPatches_frame
          intro patch member
          simp only [Token2022Cpi.transferPatches, notDelegated, Bool.false_eq_true, ↓reduceIte,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
          have kn : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
          have kp := dpOff src k (by omega)
          have s64 := dpOff src 64 (by decide)
          change (b.dataPtr src.val + 64).toNat = (b.slotPtr src.val).toNat + 88 + 64 at s64
          have d64 := dpOff dst 64 (by decide)
          change (b.dataPtr dst.val + 64).toNat = (b.slotPtr dst.val).toNat + 88 + 64 at d64
          have d0 := dpOff dst 0 (by decide)
          simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at d0
          have s0 := dpOff src 0 (by decide)
          simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at s0
          unfold Token2022Cpi.apart at separated
          rcases member with rfl | rfl
          · change ¬ ((b.dataPtr src.val + 64).toNat ≤ (b.dataPtr src.val + UInt64.ofNat k).toNat ∧
              (b.dataPtr src.val + UInt64.ofNat k).toNat < (b.dataPtr src.val + 64).toNat + 8)
            omega
          · change ¬ ((b.dataPtr dst.val + 64).toNat ≤ (b.dataPtr src.val + UInt64.ofNat k).toNat ∧
              (b.dataPtr src.val + UInt64.ofNat k).toNat < (b.dataPtr dst.val + 64).toNat + 8)
            omega
        · subst i
          exact (destinationDelegate rfl).trans zero
      refine ⟨⟨sz, ownerOf i hi, mintOf i hi, amountPre,
        ⟨account, rd.lookup, rd.owner_eq, rd.data_size_eq.trans sz, mintEq, ownerEq, stateEq, delegateZero,
          amountPost, byteArrayReadU32_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)⟩⟩, ?_⟩
      intro eq a' found
      have sameAccount : a' = account := Option.some.inj (found.symm.trans rd.lookup)
      rw [sameAccount]
      exact destinationDelegate eq
    have source := (readback src (Or.inl rfl)).1
    have destination := (readback dst (Or.inr rfl)).1
    have source' : Token2022AccountReadback b src mint sPrep.mem proposedMem
        (tcInfo sA (buf + 104) (b.slotPtr src.val)) post := by
      simpa only [↓reduceIte] using source
    have ne : dst ≠ src := by
      intro eq
      rw [eq] at separated
      unfold Token2022Cpi.apart at separated
      omega
    have destination' : Token2022AccountReadback b dst mint sPrep.mem proposedMem
        (tcInfo sA (buf + 216) (b.slotPtr dst.val)) post := by
      simpa only [ne, ↓reduceIte] using destination
    refine ⟨⟨sPrep, post, buf, buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1,
      inv, proposedMem, _, _, _, _, hPrepHand, rfl, hSys, hInvInfos, h22, hop, hamount, hHandCall,
      source', destination', (readback dst (Or.inr rfl)).2 rfl, ?_⟩⟩
    intro x hx hn
    have outside : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x := by
      intro h
      apply hn
      exact Or.inr h
    have eq := propFrame x outside
    rw [hMemPost x, eq, ite_self]
    exact (hPrepAbv x hx).trans (pre x (by
      refine not_or.mpr ⟨?_, ?_⟩
      · exact Nat.not_lt.mpr (Nat.le_trans (by decide) hx)
      · exact fun h => hn (Or.inl h)))


private theorem liquidation_exact_tail {b : Slots c metas signers ix pid}
    (nd : ∀ i, b.nonDup i = true) {amount : UInt64} {s post : SvmState} {dirty : List Nat}
    (inputs : TokenInputs b 5 3 4)
    (accounting : LiquidationTransferPost [0, 1, 2] splToken2022ProgId b 5 3 4 amount s)
    (tail : MemStackOr s post (DirtyData b dirty)) (sub : ∀ i ∈ [0, 1, 2], i ∈ dirty)
    (clean3 : 3 ∉ dirty) (clean5 : 5 ∉ dirty) :
    LiquidationTransferPost dirty splToken2022ProgId b 5 3 4 amount post := by
  have clean (i : Fin 7) (hi : i.val ∉ dirty) (size : (b.acct i).data.size = 165) :
      AccMemUnchanged post s (b.slotPtr i.val) 253 := by
    intro x hx
    apply mem_clean (b := b) (ds1 := [])
      (tail.weaken fun _ h => Or.inl (Or.inl h))
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) (by simp) (Or.inl hi)
    · change 253 ≤ 88 + (b.acct i).data.size
      omega
    · exact hx
  obtain ⟨a, ha, oa, za, restA⟩ := accounting.srcCommit
  obtain ⟨d, hd, od, zd, restD⟩ := accounting.dstCommit
  refine ⟨?_, accounting.srcSize, accounting.dstSize, accounting.srcOwner, accounting.dstOwner,
    accounting.srcMintPre, accounting.dstMintPre,
    ⟨a, committed_tail b (nd 5) inputs.srcWrite ha za (clean 5 clean5 inputs.srcSize), oa, za, restA⟩,
    ⟨d, committed_tail b (nd 3) inputs.dstWrite hd zd (clean 3 clean3 inputs.dstSize), od, zd, restD⟩⟩
  intro x hx outside
  have notDirty : ¬ DirtyData b dirty x := fun h => outside (Or.inl h)
  have before : ¬ (DirtyData b [0, 1, 2] x ∨
      CollateralTransferFootprint splToken2022ProgId (b.slotPtr 5) (b.slotPtr 3) x) := by
    rintro (⟨j, hj, mem, ndj, hit⟩ | hit)
    · exact notDirty ⟨j, hj, sub j mem, ndj, hit⟩
    · exact outside (Or.inr hit)
  exact (tail x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide) hx), notDirty⟩)).trans
    (accounting.frame x hx before)

private theorem liquidation_fee_above6 {b : Slots c metas signers ix pid}
    (nd : ∀ i, b.nonDup i = true) {s : SvmState}
    (frame : MemStackOr b.sPre s (fun x => (b.inDirtyDataSlots [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat)) :
    ∀ x : Ptr, (b.slotPtr 6).toNat ≤ x.toNat → s.mem x = (b.sPreCpi hCpi).mem x := by
  intro x hx
  have above := Nat.le_trans (b.slot_info (nd 6)).1 hx
  apply frame x
  refine not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide) above), ?_⟩
  refine not_or.mpr ⟨?_, Nat.not_lt_of_ge above⟩
  intro hit
  have full : b.inDirtySlots [0, 1, 2, 5, 3] x := by
    rcases hit with hit | ⟨j, hj, nj, hjx⟩
    · obtain ⟨j, hj, nj, hjx⟩ := b.inDirtyDataSlots_sub_inDirtySlots hit
      exact ⟨j, List.mem_append_left [5, 3] hj, nj, hjx⟩
    · exact ⟨j, List.mem_append_right [0, 1, 2] hj, nj, hjx⟩
  obtain ⟨j, hj, nj, start, stop⟩ := full
  have earlier : j.val < 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have mono := slotPtr_mono b (Nat.le_of_lt earlier) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
  have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt earlier) nj (nd 6)
  change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
  omega


private theorem liquidation_finish {b : Slots c metas signers ix pid}
    (nd : ∀ i, b.nonDup i = true) (P : DMPCtx c metas signers ix pid)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    {idx n shortfall rawClose cur mid fresh fee : UInt64} {mode side : UInt8} {feeOut post : SvmState}
    (hi : idx.toNat < 8)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (inputs : TokenInputs b 5 3 4)
    (accounting : LiquidationTransferPost [0, 1, 2] splToken2022ProgId b 5 3 4 fee feeOut)
    (feeFrame : MemStackOr b.sPre feeOut
      (fun x => (b.inDirtyDataSlots [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat))
    (roomOut : StackRoom feeOut 456)
    (tail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall mode side
      rawClose cur mid fresh idx feeOut = .ok () post) :
    LiquidationTransferPost (if mode = 1 then [0, 1, 2, 7] else [0, 1, 2])
      splToken2022ProgId b 5 3 4 fee post := by
  by_cases mode1 : mode = 1
  · subst mode
    simp only [ite_true]
    obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ :=
      liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have key0 : readPubkey feeOut (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := by
      have hdr : AccMemUnchanged feeOut b.sPre (b.slotPtr 0) 88 := by
        intro x hx
        exact mem_clean (b := b) (ds0 := [0, 1, 2]) (ds1 := [5, 3])
          (feeFrame.weaken fun _ h => h.imp_left (Or.imp_left dirty_lift))
          (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) (b.hNonDup 0 (nd 0)) (by decide)
          (Or.inr rfl) (Nat.le_add_right _ _) hx
      have same : readPubkey feeOut (AccountView.keyPtr (b.slotPtr 0)) =
          readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) := hdr.readPubkey (off := 8)
        (FrameAuto.slot_spanValid (slotPrefix (b := b) (i := 0) (w := 88)) (nd 0)) (by decide)
      exact same.trans (b.lift_read_keyPtr (i := 0) (nd 0))
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b nd (sF := feeOut)
      (liquidation_fee_above6 (hCpi := hCpi) nd feeFrame) key0 num nine pf
      (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    have h8 := b8.hLen
    have size7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat := by
      obtain ⟨a, ha, typed, _, _⟩ := ts.account
      change (b8.acct 7).data.size = PflOff.size.toNat
      have old : b8.acct 7 = a := acctOrEmpty_eq_of_lookup ha
      rw [old]
      exact portfolioLayout_totalSize ▸ typed.2.1
    have out := mode1_rest pf hi ts.frame roomOut rest
    have victim {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, mem, nj, hit⟩ := dirty_lift (pflFoot_inDirty b nd P h)
      exact ⟨j, hj, List.mem_append_left [7] mem, nj, hit⟩
    have tailFrame : MemStackOr feeOut post (DirtyData b [0, 1, 2, 7]) :=
      out.1.2.2.2.weaken fun x h => h.elim victim fun h => h.elim (victim ∘ Or.inl) fun h =>
        h.elim (victim ∘ Or.inr ∘ Or.inl) (span7_dirty b8 ts.canonical size7)
    exact liquidation_exact_tail nd inputs accounting tailFrame (by simp_all) (by decide) (by decide)
  · simp only [mode1, ↓reduceIte]
    rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ idx mode1] at tail
    have frame := (mode0_id_frame_gsum pf hi side _ cur (roomOut.mono (by omega)) tail).2.2.1
    exact liquidation_exact_tail nd inputs accounting
      (frame.weaken fun _ h => dirty_lift (pflFoot_inDirty b nd P h))
      (fun _ h => h) (by decide) (by decide)


/-- The actual fee trace and exact Token-2022 accounting in both liquidation modes.
    The only token premises concern input layouts, ownership, mints and writable privileges. -/
theorem handleLiquidate_token2022_fee_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ (b : Slots c metas signers ix pid), (∀ i, b.nonDup i = true) ∧
      ∃ (mode side : UInt8) (slice : LeanSVM.ByteSlice) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
        (sIn sSettle sFresh : SvmState) (fee : UInt64) (feeIn feeOut : SvmState),
      LiqPrefix ACC_MEM_LO (b.sPreCpi hCpi) post (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2)
        (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        slice b.progIdPtr mode side n reqQty rawB slotIdx curSlot mid shortfall freshCtx
        sIn sSettle sFresh ∧
      StepOK sFresh feeIn 56 ∧ TypedLiqMeta.MPq (b.sPreCpi hCpi) feeIn ∧
      liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
        (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm fee
        (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
        (AccountView.keyPtr (b.slotPtr 0)) feeIn = .ok () feeOut ∧
      liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall mode side
        (liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB)
        curSlot mid freshCtx slotIdx feeOut = .ok () post ∧
      (fee = 0 ∨ (0 < fee.toNat ∧ (TokenInputs b 5 3 4 →
        LiquidationTransferPost (if mode = 1 then [0, 1, 2, 7] else [0, 1, 2])
          splToken2022ProgId b 5 3 4 fee post))) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pidPtr, mode, side, n, reqQty, rawB, idx,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  have trace := parsed
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    fee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi unpack checks md pd
  refine ⟨b, nd, mode, side, slice, n, reqQty, rawB, idx, cur, mid, shortfall, fresh, sIn, sSettle, sFresh,
    fee, feeIn, feeOut, trace, feeStep, metadata, feeRun, tail, ?_⟩
  by_cases zero : fee = 0
  · exact Or.inl zero
  have positive : 0 < fee.toNat := by
    apply Nat.pos_of_ne_zero
    intro h
    exact zero (UInt64.toNat_inj.mp h)
  refine Or.inr ⟨positive, fun inputs => ?_⟩
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, _⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have room : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨_, sD, H, L, ctx, _, _, _, _, _, _, _, _, metaD, spD, transfer⟩ :=
    (liqFeeBlock_readback pf hi _ _ _ _ _ _ _ _
      (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs idx hi)) bound feeRun).resolve_left
      (fun h => zero h.1)
  have dirtyPre : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b [0, 1, 2]) :=
    (cert.1.trans_same (ctx.w.weaken fun _ h => wall_pflFoot pf hi h)).weaken
      fun _ h => pflFoot_inDirty b nd P h
  have hand : sD.cpiHandler = hCpi := metaD.cpi.trans metadata.cpi
  have caller : sD.callerProgramId = pubkeyToBytes pid := metaD.caller.trans metadata.caller
  have priv : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := metaD.priv.trans metadata.priv
  have roomD : StackRoom sD 904 := room.of_sp_eq spD
  have accounting := liquidationTransfer_commit hp b 5 3 4 fee feeOut
    (liquidationTransferRun_of_signed hp b nd (src := 5) (dst := 3) (mint := 4) (auth := 5)
      (by decide) (by decide) inputs.program ne
      inputs.srcSize inputs.dstSize inputs.srcOwner inputs.dstOwner inputs.srcMint inputs.dstMint
      inputs.srcWrite inputs.dstWrite dirtyPre hand caller
      (Nat.le_trans (by decide) roomD.1) roomD.2 transfer)
  have hdrD (i : Fin 7) : AccMemUnchanged b.sPre sD (b.slotPtr i.val) 88 := by
    intro x hx
    exact (mem_clean (b := b) (ds0 := [0, 1, 2]) (ds1 := [])
      (dirtyPre.weaken fun _ h => Or.inl (Or.inl (dirty_lift h)))
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) (by simp)
      (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  have tokenKey : accKey sD (b.slotPtr 6) = splToken2022ProgId :=
    (b.slot_hdr_info_of_unchanged (nd 6) (hdrD 6)).1.trans inputs.program
  obtain ⟨stackFee, _, _, cpiFrame, _, _, _⟩ := tokenTransferCheckedSigned_tok22_frame b nd
    (src := 5) (dst := 3) (mint := 4) (auth := 5)
    (by decide) (by decide) (by decide) (Or.inl rfl) hp.toAgave ne dirtyPre hand caller priv
    (Nat.le_trans (by decide) roomD.1) roomD.2
    (Nat.le_trans (b.slot_info (nd 0)).1 (by
      have keyOff := u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accKeyOffset)
        (by
          change (b.slotPtr 0).toNat + 8 < 2 ^ 64
          have info := (b.slot_info (nd 0)).2.1
          change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at info
          omega)
      change (b.slotPtr 0).toNat ≤ (b.slotPtr 0 + ABI.accKeyOffset).toNat
      rw [keyOff]
      omega)) (b.keyPtr_spanValid (nd 0)).2 tokenKey transfer
  have feeFrame : MemStackOr b.sPre feeOut
      (fun x => (b.inDirtyDataSlots [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat) := by
    intro x outside
    have above : ACC_MEM_LO.toNat ≤ x.toNat := by
      exact Nat.le_of_not_lt fun h => outside (Or.inr (Or.inr h))
    exact (cpiFrame x above fun h => outside (Or.inr (Or.inl (Or.inr h)))).trans
      (dirtyPre x fun h => outside (h.imp_right (Or.inl ∘ Or.inl)))
  have roomOut : StackRoom feeOut 456 := by
    have low := roomD.1
    have stackNat := congrArg UInt64.toNat stackFee
    rw [MathAuto.toNat_sub_eq (Nat.le_trans (by decide) low)] at stackNat
    change feeOut.stackSp.toNat = sD.stackSp.toNat - 448 at stackNat
    refine ⟨by omega, ?_⟩
    exact Nat.le_trans (Nat.le_of_eq stackNat) (Nat.le_trans (Nat.sub_le _ _) roomD.2)
  exact liquidation_finish nd P pf hi num inputs accounting feeFrame roomOut tail


end Percolator.Verify.TypedToken2022Ops

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedToken2022Ops."
