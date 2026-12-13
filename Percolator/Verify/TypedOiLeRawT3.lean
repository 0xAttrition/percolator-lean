import Percolator.Verify.TypedOiLeRawTradeCore

/-! Op 11 (`trade`) preserves `AllMarketsOiLeRaw` (Issue #135). -/

namespace Percolator.Verify.TypedOiLeRawT3

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_mkt_mem)
open TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT3
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedPoolBucketTradeRules TypedOiLeRawBase TypedOiLeRawTradeRules TypedOiLeRawTradeCore

private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right

private theorem trade_oi (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    OiLeRawMkt (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)) →
      OiLeRawMkt (Market.read sPost ((fullBundle hB w.progId).dataPtr 1)) := by
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  svm_symexec +split hRun using [core_oi_top, netted_oi_top]
  all_goals
    intro pre
    have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have p0 : OiLeRawMkt (Market.read s₁₅ (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1))) :=
      ((QOiRaw.of_stackOnly qf'.pfL.vm (mem0.to_memStackOr hHi)).toEq qf'.pfL.vm).toOiLeRaw pre
    first
      | exact htradeCore_1.1 p0
      | exact htradeNettedCore_1.1 p0

/-- Op 11 (`trade`) preserves `AllMarketsOiLeRaw`. -/
theorem trade_preserves_oiLeRaw (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) := by
  obtain ⟨len, _, dex, mkt, left, right, body, _⟩ := handleTrade_credit_spec w hB run
  let b := fullBundle hB w.progId
  have qf := owned_quad dex mkt left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have oiCpi := trade_oi w hB run qf
  obtain ⟨_, mp, _⟩ := body.effect
  have mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex mkt left right)
  have hm := dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)
  have fr := TypedMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.of_dirtyDataSlots (b := b)
    (slots := [0, 1, 2, 4])
    (dirty := fun k => k = b.key ⟨0, by omega⟩ ∨ k = b.key ⟨1, by omega⟩ ∨
      k = b.key ⟨2, by omega⟩ ∨ k = b.key ⟨4, by omega⟩)
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with e | e | e | e
      · exact Or.inl (congrArg b.key (Fin.ext e))
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (congrArg b.key (Fin.ext e)))))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem dex.nd)).1
  have rm := (readback_of_header (b := b) ⟨mkt.nd, mkt.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem mkt.nd)).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem left.nd)).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem right.nd)).1
  intro k
  by_cases eM : k = b.key ⟨1, by omega⟩
  · subst k
    intro a ha
    have postRd : mktOf a = Market.read sPost (b.dataPtr 1) := by
      have eqA : a = _ := Option.some.inj (ha.1.symm.trans rm.lookup)
      subst eqA
      exact rm.readStruct (svm_codec Market) mkt.fits
    have preRd : Market.read b.sPre (b.dataPtr 1) = mktOf (b.acct ⟨1, by omega⟩) :=
      TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits
    have preDex : (mktOf (b.acct ⟨1, by omega⟩)).dex = w.dexKey := by
      have hd := ha.2.2
      rw [postRd, mp.2.1, preRd] at hd
      exact hd
    have preMkt : MarketAt w.progId w.dexKey c (b.key ⟨1, by omega⟩) (b.acct ⟨1, by omega⟩) :=
      ⟨mkt.old, mkt.is, preDex⟩
    have preOi : OiLeRawMkt (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) := by
      rw [hm, preRd]
      exact h _ _ preMkt
    rw [postRd]
    exact oiCpi preOi
  by_cases eD : k = b.key ⟨0, by omega⟩
  · subst k
    exact oiKey_of_sized rd.lookup (rd.data_size_eq.trans dex.is.2.1) (by decide)
  by_cases eL : k = b.key ⟨2, by omega⟩
  · subst k
    exact oiKey_of_sized rl.lookup (rl.data_size_eq.trans left.is.2.1) (by decide)
  by_cases eR : k = b.key ⟨4, by omega⟩
  · subst k
    exact oiKey_of_sized rr.lookup (rr.data_size_eq.trans right.is.2.1) (by decide)
  exact oiKey_of_framed h fr (not_or.mpr ⟨eD, not_or.mpr ⟨eM, not_or.mpr ⟨eL, eR⟩⟩⟩)

#print axioms trade_preserves_oiLeRaw

end Percolator.Verify.TypedOiLeRawT3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOiLeRawT3."
