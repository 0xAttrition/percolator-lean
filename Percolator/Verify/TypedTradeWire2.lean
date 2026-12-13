/- Liquidation preservation across settlement, the optional SPL fee, and both liquidation modes. -/
import Percolator.Verify.TypedVaultSpecs
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.AgaveAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqEnv4
namespace Percolator.Verify.TypedTradeWire2
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedVaultSpecs (VaultTokenFields token_slot_present kernel_checkToken_iff)
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedVaultWire (DirtyOK)
/-- The canonical slot `i` of the transaction is not a duplicate. -/
abbrev NdSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) (hi : i < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[i]'(by rwa [txAccSpecs_length])).isDup = false
section Liquidation
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
abbrev DirtyData (b : TxSlotBundle c metas signers ix progId 7) (ds : List Nat) (x : Ptr) : Prop :=
  ∃ (j : Nat) (hj : j < metas.length), j ∈ ds ∧ NdSlot c metas signers j hj ∧
    inSpanNat (b.dataPtr j) ((c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) x
theorem dirty_lift {b : TxSlotBundle c metas signers ix progId 7} {ds : List Nat} {x : Ptr}
    (h : b.inDirtyDataSlots ds x) : DirtyData b ds x := by
  obtain ⟨i, mem, nd, lo, hi⟩ := h
  exact ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, mem, b.hNonDup i nd, lo, hi⟩
theorem span7_dirty {b : TxSlotBundle c metas signers ix progId 7}
    (b8 : TxSlotBundle c metas signers ix progId 8) (canon : b8.nonDup 7 = true)
    (hz7 : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size = PflOff.size.toNat)
    {x : Ptr} (hx : inSpan (AccountView.dataPtr (b8.slotPtr 7)) PflOff.size x) : DirtyData b [0, 1, 2, 7] x := by
  have h8 := b8.hLen
  have eqD : AccountView.dataPtr (b8.slotPtr 7) = b.dataPtr 7 := rfl
  rw [eqD] at hx
  exact ⟨7, by omega, by decide, b8.hNonDup 7 canon, hx.1,
    Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq hz7.symm) (Nat.le_add_right _ _)) _)⟩
theorem slot_avoid (b : TxSlotBundle c metas signers ix progId 7) {ds0 ds1 : List Nat} {j : Nat}
    (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (c1 : j ∉ ds1)
    {x : Ptr} (hxF : inSlotFull (b.slotPtr j) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (hx0 : j ∉ ds0 ∨ x.toNat < (b.slotPtr j).toNat + 88) :
    ¬ ((DirtyData b ds0 x ∨ b.inDirtySlots ds1 x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
  have info := serializeTx_slot_info c metas signers ix progId b.hB hj ndj
  have hsj : b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := rfl
  rintro ((⟨i, hi, mi, ndi, hit⟩ | ⟨i, mi, ndi, hit⟩) | low)
  · have ihi : (b.slotPtr i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (serializeTx_slot_info c metas signers ix progId b.hB hi ndi).2.1
    have hd : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    unfold inSpanNat at hit
    rw [hd] at hit
    by_cases eq : i = j
    · subst eq
      exact hx0.elim (· mi) fun h88 => by omega
    · exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB hi hj eq ndi ndj (hsj ▸ hxF)
        (show inSlotFull (b.slotPtr i) _ x from ⟨by omega, by omega⟩)
  · exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) hj
      (fun eq => c1 (eq ▸ mi)) (b.hNonDup i ndi) ndj (hsj ▸ hxF) hit
  · exact Nat.not_lt_of_ge (Nat.le_trans info.1 (hsj ▸ hxF).1) low
theorem mem_clean {b : TxSlotBundle c metas signers ix progId 7} {ds0 ds1 : List Nat} {s0 s1 : SvmState}
    (fr : MemStackOr s0 s1 (fun x => (DirtyData b ds0 x ∨ b.inDirtySlots ds1 x) ∨ x.toNat < ACC_MEM_LO.toNat))
    {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (c1 : j ∉ ds1)
    {w : Nat} (nw : j ∉ ds0 ∨ w = 88) (fit : w ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size)
    {x : Ptr} (hx : inSpanNat (b.slotPtr j) w x) : s1.mem x = s0.mem x :=
  fr x fun h => h.elim (fun st => Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    (Nat.le_trans (serializeTx_slot_info c metas signers ix progId b.hB hj ndj).1 hx.1)) st)
    (slot_avoid b hj ndj c1 ⟨hx.1, Nat.lt_of_lt_of_le hx.2
      (Nat.add_le_add_left (Nat.le_trans fit (Nat.le_add_right _ _)) _)⟩
      (nw.elim Or.inl fun hw => Or.inr (hw ▸ hx.2)))
private theorem data_clear {b : TxSlotBundle c metas signers ix progId 7} {i : Fin 7} {ds : List Nat}
    (nd : b.nonDup i = true) (clean : i.val ∉ ds) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size)
    (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) : ¬ (b.inDirtySlots ds x ∨ x.toNat < ACC_MEM_LO.toNat) :=
  have r := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) clean
    ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) (Or.imp_left Or.inr h)
private theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega
theorem size_le {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n} {a : ChainAcct} {N : Nat}
    (e : c.accts (b.key i) = some a) (z : a.data.size = N) : N ≤ (b.acct i).data.size :=
  Nat.le_of_eq (by rw [← z, show b.acct i = a from acctOrEmpty_eq_of_lookup e])
private theorem key_ne {w : TypedWorld} (hInv : w.Inv c) {k : Pubkey} {a : ChainAcct} (e : c.accts k = some a)
    {N : Nat} (z : a.data.size = N) : (N ≠ 165 → k ≠ w.vaultKey) ∧ (N ≠ 136 → k ≠ w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  refine ⟨fun hv => ?_, fun hd => ?_⟩ <;> rintro rfl
  · exact hv (z ▸ Option.some.inj (hvA.symm.trans e) ▸ hvI.2.1)
  · exact hd (z ▸ Option.some.inj (hdA.symm.trans e) ▸ hDexA.2.1)
private theorem portfolio_dirty {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    {t : SvmState} {a : ChainAcct} (old : c.accts (b.key i) = some a) (typed : IsPflAcct w.progId a)
    (rd : TxCommitFrame.SlotReadback b t i) (link : (PortfolioHeader.read t (b.dataPtr i.val)).dex = (pflOf a).dex)
    (sum : (pflOf a).dex = w.dexKey → GSum t (b.dataPtr i.val)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  obtain ⟨hdr, legs⟩ := rd.readArray portfolioLayout (eq ▸ Nat.le_of_eq typed.2.1.symm)
  exact .of_lookups old rd.lookup
    (fun hm => absurd (hm.2.1.symm.trans ((rd.data_size_eq.trans (congrArg (·.data.size) eq)).trans typed.2.1))
      (by decide))
    (fun _ key => TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hdr legs
      (sum ((congrArg PortfolioHeader.dex hdr).trans link ▸ key)))
    (fun hm => absurd (hm.2.1.symm.trans typed.2.1) (by decide))
    (fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide))
private def TrackedPost (d m p : Ptr) (s t : SvmState) (fee : Nat) : Prop :=
  MktGlobalInv (Market.read t m) ∧ DexBucketsConserved (Dex.read t d) ∧ GSum t p ∧
    mktFrozenFields (Market.read t m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read t d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read t d).vaultPda = (Dex.read s d).vaultPda ∧
    (Dex.read t d).vaultBalance.toNat + fee = (Dex.read s d).vaultBalance.toNat
structure FeeStage (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (sFee : SvmState) (slotIdx : UInt64) (dsS : List Nat) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers sPost).accts w.dexKey = some d' ∧
        d'.owner = dA.owner ∧ d'.data = dA.data)
  splCommit : ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key) ∧
    (∀ vA : ChainAcct, c.accts w.vaultKey = some vA →
      ((∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.vaultKey) →
        ∃ a', (commitTx c metas signers sPost).accts w.vaultKey = some a' ∧
          a'.owner = vA.owner ∧ a'.data = vA.data) →
      vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
        v'.splMint = vA.splMint ∧ v'.splOwner = vA.splOwner ∧ v'.splDelegateOpt = 0 ∧
        (if b.key 0 = w.dexKey then v'.splAmount.toNat + fee = vA.splAmount.toNat
         else vA.splAmount.toNat ≤ v'.splAmount.toNat))
  foot : MemStackOr (b.sPreCpi hCpi) sFee (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨
    x.toNat < ACC_MEM_LO.toNat)
  id : DMId (b.sPreCpi hCpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  keeps : MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
    DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) → GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
    TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee
  act : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0
  room : StackRoom sFee 456
theorem fee_stage {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas) (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    ∃ ds fee, FeeStage w b hCpi sFee slotIdx ds fee := by
  obtain ⟨hF, hI, hK, prefixSum⟩ := cert
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    hF.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe hFeeBlk with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, magic, dexKey, active, _, locked, leg, C, V, runtime, hspD, hCPI⟩
  · refine ⟨[], 0, nofun, fun _ {_ _} _ _ => Or.inl (fun _ _ h => nomatch h),
      fun _ _ => ⟨nofun, fun vA _ keepV init del => ?_⟩,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), hI, fun mk dx gs =>
        ⟨(hK mk dx).1, (hK mk dx).2.2.2.2.2, prefixSum gs, (hK mk dx).2.1, (hK mk dx).2.2.1, (hK mk dx).2.2.2.1,
          congrArg UInt64.toNat (hK mk dx).2.2.2.2.1⟩, hAct, room.mono (by omega)⟩
    obtain ⟨v', hv', ow, da⟩ := keepV nofun
    obtain ⟨t, m, ow', dl, bl⟩ := TypedVaultWire.spl_eq_of_data_eq ow da
    exact ⟨v', hv', t.mpr init, m, ow', dl.trans del, by split <;> simp [bl]⟩
  · have sum := gsum_of_delta pf hi ctxD rfl rfl hAct active fun _ => by
      have := congrArg UInt64.toNat lockedMm
      omega
    have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨hTok, hOwn5, hVltOff⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have vaultKey : b.key 0 = w.dexKey → b.key 5 = w.vaultKey := fun sameDex => by
      obtain ⟨dA, _, hdA, _, hVk, -⟩ := id hInv
      obtain rfl : dA = accounts.oD := Option.some.inj (hdA.symm.trans (sameDex ▸ accounts.hD))
      exact hVltOff.symm.trans ((congrArg Dex.vaultPda ((dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix
        w.progId hCpi) (b.dataPtr 0)).trans accounts.rdD.symm)).trans hVk)
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCallerD, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (hdrU i)
    have hdrEq (i : Fin 7) := WireAuto.CpiBufAuto.HdrEq.of_unchanged
      ((WireAuto.CpiBufAuto.inAccMem_slot (b := b) (hnd i)).spanValid (sz := 88)
        (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))) (hdrU i)
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    have clr {i : Fin 7} := data_clear (b := b) (i := i) (ds := [5, 3]) (hnd i)
    have mkKeeps {sPost : SvmState}
        (cpiMem : MemStackOr sD sPost (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat)) :
        MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) →
        GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
        TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sPost liqFee.toNat := by
      intro market dex gs
      have keep := hK market dex
      have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
      have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
      obtain ⟨eH, -⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
      have bck {D : Dex} (C : liqFee.toNat ≤ D.totalCapital.toNat) (V : liqFee.toNat ≤ D.vaultBalance.toNat) :
          (feeDex D liqFee).vaultBalance.toNat + liqFee.toNat = D.vaultBalance.toNat ∧
            (DexBucketsConserved D → DexBucketsConserved (feeDex D liqFee)) := by
        simp only [feeDex, DexBucketsConserved]
        svm_u64_arith
      have eDf := eD.trans ctxD.rd
      exact ⟨(eM.trans ctxD.rm) ▸ keep.1, eDf ▸ (bck C V).2 keep.2.2.2.2.2, gsum_frame pf cpiMem
          (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP)) (sum (prefixSum gs)),
        (eM.trans ctxD.rm) ▸ keep.2.1, eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1,
        (congrArg (·.vaultBalance.toNat + liqFee.toNat) eDf).trans
          ((bck C V).1.trans (congrArg UInt64.toNat keep.2.2.2.2.1))⟩
    rcases hTok with hTok | hTok22
    · let slots : TxCommitFrame.TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨post, cpiFrame, priv, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨hSW, hDW, ownsSrc, ownsDst, lenSrc, lenDst, -, -, mintSrc, mintDst⟩ := post.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have wr {i : Fin 7} (hiw : accCallerWritable sD (b.slotPtr i.val) = true) :
          metaIsWritable metas (b.key i) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix w.progId b.hB hPrivD
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp hiw
      have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
      have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
      obtain ⟨eH, eL⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
      refine ⟨[5, 3], liqFee.toNat, fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
        (fun _ {_ _} _ _ => Or.inl fun j hj mem eq => by
          rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
          · exact (key_ne hInv (token_slot_present z5) z5).2 (by decide) eq
          · exact (key_ne hInv (token_slot_present z3) z3).2 (by decide) eq), ?_,
        (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
        hI.trans (DMId.trans ⟨ctxD.rd ▸ rfl, ctxD.rm ▸ rfl, ctxD.rm ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
          (dmid_of_reads eD eM eH)), mkKeeps cpiMem,
        by rwa [eL slotIdx hi, congrArg Leg.active ctxD.rl, active],
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
            cpiFrame.spLe⟩⟩
      · intro sPost ds tail ds37
        have hdr253 {i : Fin 7} (hz : (b.acct i).data.size = 165) (cT : i.val ∉ ds) :
            AccMemUnchanged sPost sFee (b.slotPtr i.val) 253 := fun _ hx =>
          mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le i.isLt b.hLen)
            (b.hNonDup i (hnd i)) nofun (Or.inl cT) (hz ▸ (by decide : 253 ≤ 88 + 165)) hx
        have cl5 : 5 ∉ ds := fun h => absurd (ds37 5 h) (by omega)
        have cl3 : 3 ∉ ds := fun h => absurd (ds37 3 h) (by omega)
        obtain ⟨r5, sA, hsGet, hsInit, hsMint, hsWl, hsAm, hsDl, hsDok⟩ := TypedVaultWire.spl_tok_commit
          (w := w) (hnd 5) frameD (hdr253 z5 cl5) (by decide) z5 (wr hSW) ownsSrc mintSrc post.srcLen
          post.srcOwner post.srcState post.srcMint
        obtain ⟨r3, dA2, hdGet, hdInit, hdMint, hdWl, hdAm, hdDl, hdDok⟩ := TypedVaultWire.spl_tok_commit
          (w := w) (hnd 3) frameD (hdr253 z3 cl3) (by decide) z3 (wr hDW) ownsDst mintDst post.dstLen
          post.dstOwner post.dstState post.dstMint
        obtain ⟨-, funded, noOv, debit, credit⟩ := post.effect.2.resolve_left (fun h => ctx.distinct h.1)
        rw [show splBalance sD (b.slotPtr slots.source.val) = _
          from congrArg VaultTokenFields.amount r5] at funded debit
        rw [show splBalance sD (b.slotPtr slots.destination.val) = _
          from congrArg VaultTokenFields.amount r3] at noOv credit
        refine ⟨fun j _ hj => ?_, fun vA hvA keepV init del => ?_⟩
        · rcases (by simpa using hj : j = 5 ∨ j = 3) with rfl | rfl
          · assumption
          · assumption
        by_cases same : b.key 0 = w.dexKey
        · have k5 := vaultKey same
          obtain rfl : b.acct 5 = vA := (congrArg c.acctOrEmpty k5).trans (acctOrEmpty_eq_of_lookup hvA)
          simp only [same, ↓reduceIte]
          refine ⟨sA, k5 ▸ hsGet, hsInit, hsMint,
            hsWl.trans (post.srcOwnerKept.trans (congrArg VaultTokenFields.wallet r5)),
            hsDl.trans (post.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt r5).trans del)), ?_⟩
          rw [hsAm.trans debit, MathAuto.toNat_sub_eq funded]
          exact Nat.sub_add_cancel funded
        have srcNe : b.key 5 ≠ w.vaultKey := fun k5 => by
          have nsig : accCallerSigner sD (b.slotPtr slots.authority.val) = false :=
            Bool.eq_false_iff.mpr fun h => (k5 ▸ w.vaultKey_not_mem_signers hSig)
              ((SplTokenSpecs.accCallerSigner_iff_mem_signers c metas signers ix w.progId b.hB hPrivD
                (Nat.lt_of_lt_of_le slots.authority.isLt b.hLen)
                (b.hNonDup slots.authority (hnd slots.authority))).mp h)
          obtain ⟨der, -⟩ := priv.2.2 nsig
          have dom := hScope rfl (Nat.lt_of_lt_of_le (by decide) b.hLen) (Dex.read sFeeIn (b.dataPtr 0)).vaultBump
          change w.vaultSeedDomain _ at dom
          have s0 : readPubkey sD (b.slotPtr (0 : Fin 7).val + ABI.accKeyOffset) = b.key 0 := (hdr 0).1
          have hAuth : accKey sD (b.slotPtr slots.authority.val) = b.key 5 := (hdr 5).1
          rw [s0, hCallerD, hAuth, k5] at der
          exact same (w.vaultPdaTargetSeedUnique _ _ dom der).1
        simp only [same, ↓reduceIte]
        by_cases k3 : b.key 3 = w.vaultKey
        · obtain rfl : b.acct 3 = vA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hvA)
          refine ⟨dA2, k3 ▸ hdGet, hdInit, hdMint,
            hdWl.trans (post.dstOwnerKept.trans (congrArg VaultTokenFields.wallet r3)),
            hdDl.trans (post.dstDelegate.trans ((congrArg VaultTokenFields.delegateOpt r3).trans del)), ?_⟩
          rw [hdAm.trans credit, MathAuto.toNat_add_eq noOv]
          exact Nat.le_add_right _ _
        · obtain ⟨v', hv', ow, da⟩ := keepV fun j _ hj => by
            rcases (by simpa using hj : j = 5 ∨ j = 3) with rfl | rfl
            · exact srcNe
            · exact k3
          obtain ⟨t, m, ow', dl, bl⟩ := TypedVaultWire.spl_eq_of_data_eq ow da
          exact ⟨v', hv', t.mpr init, m, ow', dl.trans del, bl ▸ Nat.le_refl _⟩
    · have dexNe0 : b.key 0 ≠ w.dexKey := fun sameDex => by
        obtain ⟨_, vA, -, -, -, -, hvA, hvI, -⟩ := id hInv
        have eq5 : b.acct 5 = vA := (congrArg c.acctOrEmpty (vaultKey sameDex)).trans (acctOrEmpty_eq_of_lookup hvA)
        exact (by decide : splToken2022ProgId ≠ splTokenProgId)
          (hTok22.symm.trans (hOwn5.symm.trans (eq5 ▸ hvI.1)))
      obtain ⟨hstk, _, _, hFr, hKeep, hGuard, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) hCallerD hPrivD hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
      have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
      obtain ⟨eH, eL⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
      have slotsRes {sPost : SvmState} {ds : List Nat} (tail : MemStackOr sFee sPost (DirtyData b ds))
          (ds37 : ∀ k ∈ ds, k < 3 ∨ k = 7) :=
        TypedVaultWire.tok22_fee_slots b hnd hInv h22 (fun i => (hdr i).2.1) hOwn5 hTok22 hKeep hGuard
          (fun j hj x hx => mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
            (Or.inl fun h => absurd (ds37 j.val h) (hj.elim (· ▸ by decide) (· ▸ by decide))) (Nat.le_refl _) hx)
          (fun j hj x hx => mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
            (Or.inl fun h => absurd (lt3 h) (hj.elim (· ▸ by decide) (· ▸ by decide))) (Nat.le_refl _) hx)
          dexNe0 (fee := liqFee.toNat)
      refine ⟨[5, 3], liqFee.toNat, fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
        fun _ _ _ tail ds37 => (slotsRes tail ds37).1, fun tail ds37 => (slotsRes tail ds37).2,
        (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
        hI.trans (DMId.trans ⟨ctxD.rd ▸ rfl, ctxD.rm ▸ rfl, ctxD.rm ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
          (dmid_of_reads eD eM eH)), mkKeeps cpiMem,
        by rwa [eL slotIdx hi, congrArg Leg.active ctxD.rl, active],
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
            Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
              (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩⟩
/-- The established fee frame agrees with serialization at and above the token-program slot. -/
theorem FeeStage.agree6 {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee : SvmState} {slotIdx : UInt64} {dsS : List Nat} {fee : Nat}
    (FS : FeeStage w b hCpi sFee slotIdx dsS fee) (hnd : ∀ i, b.nonDup i = true)
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact FS.foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (FS.hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)
/-- Finish liquidation after the optional fee transfer across both liquidation modes. -/
private theorem finish_tail {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee sPost : SvmState} {dsS : List Nat} {fee : Nat}
    {slotIdx n shortfall rawClose curSlot mid freshCtx : UInt64} {mode side : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : slotIdx.toNat < 8)
    (hN : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (FS : FeeStage w b hCpi sFee slotIdx dsS fee)
    (hTail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall
      mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    StepFacts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have preMem : (b.sPreCpi hCpi).mem = b.sPre.mem := rfl
  have agP : DataAgrees (b.sPreCpi hCpi) (b.dataPtr 2) P.oP := P.agP
  have dexRead : dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
    P.rdD.trans (dmp_dex_mem preMem (b.dataPtr 0)).symm
  have marketRead := P.rdM.trans (dmp_mkt_mem preMem (b.dataPtr 1)).symm
  have pflRead := chain_hdr_eq_read pf.vp agP
  have mdex := (congrArg Market.dex (dmp_mkt_mem preMem (b.dataPtr 1))).trans P.mktDex
  have pdex := (congrArg PortfolioHeader.dex (dmp_hdr_mem preMem (b.dataPtr 2))).trans P.pflDex
  have hL := b.hLen
  have nd (i : Nat) (hi : i < 7) : NdSlot c metas signers i (by omega) := b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have charged (same : b.key 0 = w.dexKey) :
      TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee := by
    obtain ⟨a, _, hd, _, _, cons, _, _, _, _, _, _, markets, portfolios⟩ := id hInv
    obtain rfl : a = P.oD := Option.some.inj (hd.symm.trans (same ▸ P.hD))
    exact FS.keeps (marketRead ▸ markets _ _ P.hM ⟨P.ownM, P.szM, P.magM⟩
        ((congrArg Market.dex marketRead).trans mdex |>.trans same))
      (dexRead ▸ cons) (dmp_gsum_of_pflMmExact pflRead (fun j hj => chain_leg_eq_read pf.vp agP hj)
        (portfolios _ _ P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
          ((congrArg PortfolioHeader.dex pflRead).trans pdex |>.trans same)))
  have feeHdr {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (clean : j ∉ dsS) :
      AccMemUnchanged b.sPre sFee (b.slotPtr j) 88 := fun _ hx =>
    (mem_clean FS.foot hj ndj clean (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  suffices body : ∃ ex, MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)) ∧ (∀ j ∈ ex, j = 7) ∧
      (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ w.vaultKey ∧
        (b.key 0 ≠ w.dexKey → (metas[j]'hj).key ≠ w.dexKey) ∧
        ((NdSlot c metas signers j hj → AccMemUnchanged b.sPre sPost (b.slotPtr j) 88) →
          DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key)) ∧
      DMId (b.sPreCpi hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      (b.key 0 = w.dexKey → TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sPost fee) by
    obtain ⟨ex, tail, ex7, extra, ident, kept⟩ := body
    let post := commitTx c metas signers sPost
    have hdr (j : Nat) (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (noFee : j < 3 ∨ j = 7) :
        AccMemUnchanged b.sPre sPost (b.slotPtr j) 88 :=
      (feeHdr hj ndj fun h => absurd (FS.hdsS j h) (by omega)).trans fun _ hx =>
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun (Or.inr rfl)
          (Nat.le_add_right _ _) hx).symm
    have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
      (TxCommitFrame.readback_of_header (b := b) (i := i) ⟨hnd i, wr⟩
        (hdr i.val (by omega) (nd i.val i.isLt) (.inl small))).1
    have rd := read 0 (by decide) P.wD
    obtain ⟨splDok, splOut⟩ := FS.splCommit tail fun j h =>
      (List.mem_append.mp h).elim (.inl ∘ lt3) fun e => .inr (ex7 j e)
    have all {Q : ∀ j, j < metas.length → Prop} (q0 : Q 0 (by omega)) (q1 : Q 1 (by omega)) (q2 : Q 2 (by omega))
        (qe : ∀ j hj, j ∈ ex → Q j hj) (qs : ∀ j hj, j ∈ dsS → Q j hj) :
        ∀ j hj, j ∈ [0, 1, 2] ++ ex ++ dsS → Q j hj := fun j hj mem =>
      (List.mem_append.mp mem).elim (fun mem => (List.mem_append.mp mem).elim (fun small => by
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact q0
        · exact q1
        · exact q2) (qe j hj)) (qs j hj)
    have size := rd.data_size_eq.trans ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hD)).trans P.szD)
    have good := all (Q := fun j hj => DirtyOK w c post (metas[j]'hj).key)
      (.sized P.hD rd.lookup (P.szD ▸ by decide) (size ▸ by decide) (size ▸ by decide)
        fun hr => absurd (P.magD.symm.trans hr.2.2) (by decide))
      (TypedVaultWire.market_dirty (b := b) (i := 1) P.hM ⟨P.ownM, P.szM, P.magM⟩ (read 1 (by decide) P.wM)
        (ident.2.2.1.trans (congrArg Market.dex marketRead.symm))
        (ident.2.1.trans (congrArg Market.magic marketRead.symm)) fun key =>
        let out := kept (mdex.symm.trans ((congrArg Market.dex marketRead).symm.trans key))
        ⟨out.1, out.2.2.2.1.trans (congrArg mktFrozenFields marketRead.symm)⟩)
      (portfolio_dirty (b := b) (i := 2) P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
        (read 2 (by decide) P.wP) (ident.2.2.2.2.trans (congrArg PortfolioHeader.dex pflRead.symm))
        fun key => (kept (pdex.symm.trans ((congrArg PortfolioHeader.dex pflRead).symm.trans key))).2.2.1)
      (fun j hj e => (extra j hj e).2.2 fun ndj => hdr j hj ndj (.inr (ex7 j e))) splDok
    have avoidDirty : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun j hj ndj clean x hx => slot_avoid b hj ndj (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
    have ac := (accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl · avoidDirty)
      ((FS.foot.trans tail).weaken fun _ h => h.elim (Or.imp_left
        (Or.imp_left fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl))
    apply TypedVaultWire.stepFacts_core hInv _ (fun k a clean ha =>
      (ac.present k a clean ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ac.absent
      fun _ ⟨j, hj, mem, keyEq⟩ => keyEq ▸ good j hj mem
    intro dA vA hdA hvA typed vaultKey buckets init mint owner delegate back
    obtain ⟨v', hv', typedV, mintV, ownerV, delV, balV⟩ := splOut vA hvA (fun nSpl =>
      (ac.present w.vaultKey vA (fun ⟨j, hj, mem, eq⟩ => all (Q := fun j hj => (metas[j]'hj).key ≠ w.vaultKey)
        ((key_ne hInv P.hD P.szD).1 (by decide)) ((key_ne hInv P.hM P.szM).1 (by decide))
        ((key_ne hInv P.hP P.szP).1 (by decide)) (fun j hj e => (extra j hj e).1) nSpl
        j hj mem eq) hvA).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) init delegate
    by_cases same : b.key 0 = w.dexKey
    · obtain rfl : dA = P.oD := Option.some.inj (hdA.symm.trans (same ▸ P.hD))
      obtain ⟨_, cons, _, _, quote, pda, vbal⟩ := kept same
      have dr : dexOf (post.acctOrEmpty (b.key 0)) = Dex.read sPost (b.dataPtr 0) :=
        rd.readStruct (svm_codec Dex) (size_le P.hD P.szD)
      have orig : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
      have dx : IsDexAcct w.progId (post.acctOrEmpty (b.key 0)) :=
        ⟨rd.owner_eq.trans (orig ▸ P.ownD), rd.data_size_eq.trans (orig ▸ P.szD),
          (congrArg Dex.magic dr).trans (ident.1.trans ((congrArg Dex.magic dexRead.symm).trans P.magD))⟩
      rw [ite_eq_left same] at balV
      have eqQ := (congrArg Dex.quoteMint dr).trans (quote.trans (congrArg Dex.quoteMint dexRead.symm))
      refine ⟨_, v', same ▸ rd.lookup, dx, (congrArg Dex.vaultPda dr).trans
        (pda.trans ((congrArg Dex.vaultPda dexRead.symm).trans vaultKey)), dr ▸ cons, eqQ,
        hv', typedV, mintV.trans (mint.trans eqQ.symm), ownerV.trans owner, delV, ?_, ?_, nofun⟩
      rw [dexRead] at back
      all_goals simp only [dr, dexRead]
      all_goals omega
    · obtain ⟨d', hd', dow, dda⟩ : ∃ d', post.accts w.dexKey = some d' ∧
          d'.owner = dA.owner ∧ d'.data = dA.data := by
        rcases FS.dexNe same tail (fun j h => (List.mem_append.mp h).elim (.inl ∘ lt3)
            fun e => .inr (ex7 j e)) with hDexNe | hDexKeep
        · obtain ⟨d', hd', dow, dda, _⟩ := ac.present w.dexKey dA (fun ⟨j, hj, mem, eq⟩ =>
            all (Q := fun j hj => (metas[j]'hj).key ≠ w.dexKey) same ((key_ne hInv P.hM P.szM).2 (by decide))
              ((key_ne hInv P.hP P.szP).2 (by decide)) (fun j hj e => (extra j hj e).2.1 same)
              hDexNe j hj mem eq) hdA
          exact ⟨d', hd', dow, dda⟩
        · exact hDexKeep dA hdA
      have dexEq : dexOf d' = dexOf dA := congrArg Dex.readBytes dda
      rw [ite_eq_right same] at balV
      exact ⟨d', v', hd', ⟨dow.trans typed.1, dda ▸ typed.2.1, (congrArg Dex.magic dexEq).trans typed.2.2⟩,
        dexEq ▸ vaultKey, dexEq ▸ buckets, congrArg Dex.quoteMint dexEq,
        hv', typedV, (congrArg Dex.quoteMint dexEq).symm ▸ mintV.trans mint, ownerV.trans owner, delV,
        Nat.le_trans (congrArg Dex.vaultBalance dexEq ▸ back) balV,
        Nat.add_le_add balV (Nat.le_of_eq (congrArg (·.vaultBalance.toNat) dexEq)), nofun⟩
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have agree6 := FS.agree6 hnd
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr (by omega) (nd 0 (by decide))
        fun h => absurd (FS.hdsS 0 h) (by decide))).1 hN hn9 pf (size_le P.hD P.szD) (size_le P.hM P.szM)
      (size_le P.hP P.szP) hlq hG
    have h8 := b8.hLen
    have nd7 : NdSlot c metas signers 7 (by omega) := b8.hNonDup 7 ts.canonical
    obtain ⟨oQ, eQ, typed, hdrQ, legsQ⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typed.2.1
    obtain ⟨n7, n7d⟩ := (key_ne hInv eQ zQ).imp (· (by decide)) (· (by decide))
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ zQ
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, mem, nj, lo, hi⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
      ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi⟩
    refine ⟨[7], hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ .inl) fun h =>
        h.elim (victim ∘ .inr ∘ .inl) (span7_dirty b8 ts.canonical hz7),
      fun _ => List.mem_singleton.mp, fun j hj mem => ?_, FS.id.trans hU2.1, fun same => ?_⟩
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨n7, fun _ => n7d, fun header => portfolio_dirty eQ typed (TxCommitFrame.readback_of_header (b := b8)
        (i := 7) ⟨ts.canonical, ts.writable⟩ (header nd7)).1
        (hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hdrQ.symm)) fun key => ?_⟩
      have kept := charged (ts.dex.symm.trans ((congrArg PortfolioHeader.dex hdrQ).symm.trans key))
      exact hQgs kept.1 kept.2.1 (dmp_gsum_of_pflMmExact hdrQ legsQ ((uPred_old w hInv _ _ eQ).2 ⟨typed, key⟩))
    · obtain ⟨m1, c1, g1, k1, q1, v1, balance⟩ := charged same
      obtain ⟨m2, c2, k2, q2, v2⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.act g1, k2.trans k1, q2.trans q1, v2.trans v1,
        (congrArg (·.toNat + fee) hU2.2.2.1).trans balance⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, _, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    refine ⟨[], tMem.weaken fun x h => dirty_lift (pflFoot_inDirty b hnd P h), nofun, nofun, FS.id.trans tId,
      fun same => ?_⟩
    obtain ⟨m1, c1, g1, k1, mint, pda, balance⟩ := charged same
    obtain ⟨m2, k2, _⟩ := mode0_conditional pf hi side _ curSlot (FS.room.mono (by omega)) hTail m1 c1
    exact ⟨m2, tDex ▸ c1, tG FS.act g1, k2.trans k1, tDex ▸ mint, tDex ▸ pda,
      (congrArg (·.vaultBalance.toNat + fee) tDex).trans balance⟩
end Liquidation

/-- End-to-end preservation for the liquidate handler across settlement, fee, and liquidation modes. -/
theorem handleLiquidate_pres (w : TypedWorld) : HandlerPres w .liquidate := by
  intro c metas signers ix hCpi sPost hB hInv hPol h22 hSig hRun hScope
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have hAct : (Leg.read sFeeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).active ≠ 0 := by
    rwa [hLeg slotIdx hi, hact]
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, fee, FS⟩ := fee_stage accounts pf hnd hInv hPol h22 hSig hScope hi room cert hAct
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  exact finish_tail (b := b) (hCpi := hCpi) (sFee := sFee) (mode := mode) (side := side)
    hnd hInv accounts pf hi hN FS hTail
#print axioms handleLiquidate_pres
end Percolator.Verify.TypedTradeWire2
