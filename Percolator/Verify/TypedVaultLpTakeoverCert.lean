import Percolator.Verify.TypedVaultLpMode1Pres

/-!
Takeover-keeper liquidation certificate types and `commitTx` data-frame helper (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverCert

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedOpenOwnerScopedNi
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Compiled liquidation-trigger and fee-bound certificate for a victim distinct from `lpPflKey`. -/
inductive VictimLiqCert (w : TypedWorld) (c : AccountDb) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
    (sPost : SvmState) (lpPflKey : Pubkey) : Prop where
  | mk (bundle : TxSlotBundle c metas signers ix w.progId 7) (victimNe : bundle.key 2 ≠ lpPflKey)
      (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () sPost)
      (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8) (n reqQty rawB idx slot mid sf freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState)
      (head : LiqHead ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi)
        dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB idx slot mid sf freshCtx
        sIn sSettle sD4 sFresh)
      (trigger : LiquidationTrigger (PortfolioHeader.read sSettle victim.dataPtr).capital
        (Leg.read sSettle (legPtrAt victim.dataPtr idx)) sf)
      (feeBound : liqFeeExact (min reqQty.toNat rawB.toNat) (Market.read sIn mkt.dataPtr).markPrice.toNat
        (Market.read sIn mkt.dataPtr).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat) ≤
        (PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat)

/-- Rule-bounded takeover-keeper delta on an LP portfolio (`slot 7` of Core Op 12 `mode = 1`):
preserves `OpenPortfolioAt` and `matcherCtx`, enforces Core's post-takeover IM check on the keeper,
and certifies compiled victim `LiquidationTrigger` + exact fee bound on the distinct victim slot. -/
inductive TakeoverKeeperDelta (w : TypedWorld) (ownerKey lpPflKey : Pubkey)
    (c post : AccountDb) (before after : ChainAcct) : Prop where
  | mk (preLookup : c.accts lpPflKey = some before) (postLookup : post.accts lpPflKey = some after)
      (openPost : OpenPortfolioAt w.progId w.dexKey ownerKey post lpPflKey)
      (matcherKept : (pflOf after).matcherCtx = (pflOf before).matcherCtx)
      (postImOk : (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
      (sPost : SvmState) (committed : post = commitTx c metas signers sPost)
      (victimCert : VictimLiqCert w c metas signers ix cpi sPost lpPflKey)

theorem TakeoverKeeperDelta.preserves_open {w : TypedWorld} {ownerKey lpPflKey : Pubkey}
    {c post : AccountDb} {before after : ChainAcct}
    (h : TakeoverKeeperDelta w ownerKey lpPflKey c post before after) :
    OpenPortfolioAt w.progId w.dexKey ownerKey post lpPflKey ∧
    (pflOf after).matcherCtx = (pflOf before).matcherCtx ∧
    (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat := by
  cases h with
  | mk _ _ hOpen hCtx hIm _ _ _ _ _ _ _ => exact ⟨hOpen, hCtx, hIm⟩

/-- `commitTx` preserves `owner` and `data` of any account untouched by the liquidation tail and
preserving `owner`, `dataLen`, and `data` across the fee-stage slots `dsS`. -/
theorem commitDataClean {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix w.progId 7} {cpi : VerifyCpiHandler}
    {sFee post : SvmState} {dsS ex : List Nat} {k : Pubkey} {a : ChainAcct}
    (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (hFoot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (hk : c.accts k = some a)
    (hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
    (hNot012 : ∀ j (hj : j < metas.length), j ∈ [0, 1, 2] ++ ex → (metas[j]'hj).key ≠ k)
    (hFeeClean : ∀ j : Fin 7, j.val ∈ dsS → b.key j = k →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sFee.mem x = b.sPre.mem x) :
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data := by
  obtain ⟨a', ha', ho, hd, _⟩ := commitTx_data_unchanged_of_mem_agree
    c metas signers ix w.progId post k a b.hB hk (by
      intro j hj key nd
      have orig : c.acctOrEmpty (metas[j]'hj).key = a := acctOrEmpty_eq_of_lookup (key ▸ hk)
      have hClean : j ∉ [0, 1, 2] ++ ex := fun mem => hNot012 j hj mem key
      have hBnd := (serializeTx_slot_info c metas signers ix w.progId b.hB hj nd).2.1
      rw [orig] at hBnd
      change (b.slotPtr j).toNat + 88 + a.data.size + _ < 2 ^ 64 at hBnd
      have hFit : 88 + a.data.size ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size :=
        orig ▸ Nat.le_refl _
      have hBoth {x : Ptr} (hSp : inSpanNat (b.slotPtr j) (88 + a.data.size) x)
          (hSub : inSpan (AccountView.ownerPtr (b.slotPtr j)) 32 x ∨
            inSpanNat (b.slotPtr j + ABI.accDataLenOffset) (8 + a.data.size) x) :
          post.mem x = (serializeTx c metas signers ix w.progId).mem x := by
        have hT := mem_clean (ds1 := []) (hTailF.weaken fun _ => Or.inl ∘ Or.inl)
          hj nd nofun (Or.inl hClean) hFit hSp
        by_cases hInDs : j ∈ dsS
        · have hLt7 : j < 7 := by
            rcases hdsS j hInDs with rfl | rfl
            all_goals decide
          have hEqJ : b.acct ⟨j, hLt7⟩ = a := orig
          exact hT.trans (hFeeClean ⟨j, hLt7⟩ hInDs key x (hEqJ.symm ▸ hSub))
        · exact hT.trans (mem_clean hFoot hj nd hInDs
            (Or.inl fun m => hClean (List.mem_append_left ex m)) hFit hSp)
      have hLt (d : UInt64) (hd : d.toNat ≤ 88) : (b.slotPtr j + d).toNat = (b.slotPtr j).toNat + d.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hSub (d : UInt64) (w' : Nat) (hOff : (b.slotPtr j + d).toNat = (b.slotPtr j).toNat + d.toNat)
          (hLe : d.toNat + w' ≤ 88 + a.data.size) {x : Ptr} (hx : inSpanNat (b.slotPtr j + d) w' x) :
          inSpanNat (b.slotPtr j) (88 + a.data.size) x := by
        unfold inSpanNat at hx ⊢
        rw [hOff] at hx
        omega
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h80 : (80 : UInt64).toNat = 80 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hOff80 : (b.slotPtr j + 80).toNat = (b.slotPtr j).toNat + 80 := hLt 80 (by decide)
      have hOff88 : (AccountView.dataPtr (b.slotPtr j)).toNat = (b.slotPtr j).toNat + 88 :=
        dataPtr_toNat_of_lt (by omega)
      refine ⟨fun x hx => hBoth (hSub 40 32 (hLt 40 (by decide)) (h40 ▸ by omega) hx) (Or.inl hx),
        fun x hx => hBoth (hSub 80 8 hOff80 (h80 ▸ by omega) hx)
          (Or.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_add_right 8 _) _)⟩),
        fun x hx => hBoth (hSub 88 a.data.size hOff88 (h88 ▸ by omega) hx) (Or.inr (by
          change inSpanNat (AccountView.dataPtr (b.slotPtr j)) a.data.size x at hx
          change inSpanNat (b.slotPtr j + 80) (8 + a.data.size) x
          unfold inSpanNat at hx ⊢
          rw [hOff88] at hx
          rw [hOff80]
          omega))⟩)
  exact ⟨a', ha', ho, hd⟩

#print axioms TakeoverKeeperDelta.preserves_open
#print axioms commitDataClean

end Percolator.Verify.TypedVaultLpTakeoverCert

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverCert."
