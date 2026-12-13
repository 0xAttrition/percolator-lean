import Percolator.Verify.TypedVaultOpenDelayedWitness

/-!
Concrete dispatcher inputs for the slot-100 delayed open-leg vault fixture.
The stable Core CPI read certificate and final dispatch witness remain to be proved.
-/
namespace Percolator.Verify.TypedVaultOpenDelayedWitnessRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge
open Percolator.Verify.TypedVaultOpenDelayedWitness
/-- Resolve the imported private fixture without copying its state or changing its source. -/
elab "fixture%" n:ident : term => do
  let wanted := `Percolator.Verify.TypedVaultOpenDelayedWitness ++ n.getId
  for (name, _) in (← Lean.getEnv).constants.toList do
    if Lean.privateToUserName? name == some wanted then
      return Lean.mkConst name
  throwError "Missing imported fixture declaration {wanted}"

private abbrev witnessState : SvmState := fixture% witnessState
private abbrev witnessAccs : Accs := fixture% witnessAccs
private abbrev witnessAcc : Nat → AccountView := fixture% witnessAcc
private abbrev pvAccounts := fixture% pvAccounts
private abbrev fixtureSpecs := fixture% fixtureSpecs

abbrev s0 : SvmState := witnessState
abbrev a : Accs := witnessAccs
abbrev mkts : List AccountView := [witnessAcc 11]
abbrev ix : LeanSVM.ByteSlice := ⟨17180018352, 9⟩
abbrev progId : Ptr := 17180018361

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance

private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance

private theorem valid : ValidSerializedInput s0 ACC_MEM_LO (fixtureSpecs pvAccounts) 9 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have slots : ∀ j : Fin 14, ValidAccSlot s0 (accPtr ACC_MEM_LO (fixtureSpecs pvAccounts) j.val)
      ((fixtureSpecs pvAccounts)[j.val]'(by exact j.isLt)) := by decide +kernel
  exact slots ⟨k, hk⟩

private theorem hdr_hp :
    Input.parseIxOnly ACC_MEM_LO s0 = .ok (14, a.vault, ix, progId) s0 := by
  have parsed := valid.parseIxOnly_valid
  have endPtr : afterAccsPtr ACC_MEM_LO (fixtureSpecs pvAccounts) = 17180018344 := by decide +kernel
  rw [endPtr] at parsed
  exact parsed

private theorem hdr_c1 :
    AccountView.nextCursor a.vault s0 = .ok a.receipt s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c2 :
    AccountView.nextCursor a.receipt s0 = .ok a.owner s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c3 :
    AccountView.nextCursor a.owner s0 = .ok a.destTok s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c4 :
    AccountView.nextCursor a.destTok s0 = .ok a.dex s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c5 :
    AccountView.nextCursor a.dex s0 = .ok a.vaultPfl s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c6 :
    AccountView.nextCursor a.vaultPfl s0 = .ok a.vaultAuthPda s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c7 :
    AccountView.nextCursor a.vaultAuthPda s0 = .ok a.mint s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c8 :
    AccountView.nextCursor a.mint s0 = .ok a.dexVault s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c9 :
    AccountView.nextCursor a.dexVault s0 = .ok a.tokProg s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_c10 :
    AccountView.nextCursor a.tokProg s0 = .ok a.percProg s0 := by
  apply (nextCursor_ok_iff ..).mpr
  exact ⟨rfl, by decide +kernel⟩

private theorem hdr_g0 :
    (decide (14 ≥ 11) && decide (ix.len ≥ 9)) = true := by decide +kernel

private theorem hdr_g1 :
    (s0.readU8 a.vault == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g2 :
    (s0.readU8 a.receipt == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g3 :
    (s0.readU8 a.owner == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g4 :
    (s0.readU8 a.destTok == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g5 :
    (s0.readU8 a.dex == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g6 :
    (s0.readU8 a.vaultPfl == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g7 :
    (s0.readU8 a.vaultAuthPda == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g8 :
    (s0.readU8 a.mint == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g9 :
    (s0.readU8 a.dexVault == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g10 :
    (s0.readU8 a.tokProg == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g11 :
    (s0.readU8 a.percProg == ABI.nonDupMarker) = true := by decide +kernel

private theorem hdr_g12 :
    (s0.readU8 (a.owner + ABI.accIsSignerOffset) != 0) = true := by decide +kernel

private theorem hdr_g13 :
    (s0.readU8 (a.vault + ABI.accIsWritableOffset) != 0) = true := by decide +kernel

private theorem hdr_g14 :
    (s0.readU8 (a.receipt + ABI.accIsWritableOffset) != 0) = true := by decide +kernel

private theorem hdr_g15 :
    (s0.readU8 (a.owner + ABI.accIsWritableOffset) != 0) = true := by decide +kernel

private theorem hdr_g16 :
    (!decide (readPubkey s0 a.receipt.keyPtr = readPubkey s0 a.owner.keyPtr)) = true := by decide +kernel

private theorem hdr_g17 :
    decide (readPubkey s0 a.vault.ownerPtr = readPubkey s0 progId) = true := by decide +kernel

private theorem hdr_g18 :
    (s0.readU64 (a.vault + ABI.accDataLenOffset) == PvOff.size) = true := by decide +kernel

private theorem hdr_g19 :
    (s0.readU32 (a.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true := by decide +kernel

private theorem hdr_g20 :
    decide (readPubkey s0 a.percProg.keyPtr = readPubkey s0 (a.vault.dataPtr + PvOff.percProg)) = true := by
  decide +kernel

private theorem hdr_g21 :
    decide (readPubkey s0 a.dex.keyPtr = readPubkey s0 (a.vault.dataPtr + PvOff.dex)) = true := by decide +kernel

private theorem hdr_g22 :
    (s0.readU64 (a.tokProg.keyPtr + 0) == SPL_TOK_W0 && s0.readU64 (a.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
    s0.readU64 (a.tokProg.keyPtr + 16) == SPL_TOK_W2 && s0.readU64 (a.tokProg.keyPtr + 24) == SPL_TOK_W3) = true := by
  decide +kernel

private theorem hdr_g23 :
    decide (readPubkey s0 a.receipt.ownerPtr = readPubkey s0 progId) = true := by decide +kernel

private theorem hdr_g24 :
    (s0.readU64 (a.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true := by decide +kernel

private theorem hdr_g25 :
    (s0.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true := by decide +kernel

private theorem hdr_g26 :
    decide (readPubkey s0 (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s0 a.vault.keyPtr) = true := by
  decide +kernel

private theorem hdr_g27 :
    decide (readPubkey s0 (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s0 a.owner.keyPtr) = true := by
  decide +kernel

private theorem hdr : HdrN 14 ACC_MEM_LO a ix progId s0 :=
  {
    hp := hdr_hp
    c1 := hdr_c1
    c2 := hdr_c2
    c3 := hdr_c3
    c4 := hdr_c4
    c5 := hdr_c5
    c6 := hdr_c6
    c7 := hdr_c7
    c8 := hdr_c8
    c9 := hdr_c9
    c10 := hdr_c10
    g0 := hdr_g0
    g1 := hdr_g1
    g2 := hdr_g2
    g3 := hdr_g3
    g4 := hdr_g4
    g5 := hdr_g5
    g6 := hdr_g6
    g7 := hdr_g7
    g8 := hdr_g8
    g9 := hdr_g9
    g10 := hdr_g10
    g11 := hdr_g11
    g12 := hdr_g12
    g13 := hdr_g13
    g14 := hdr_g14
    g15 := hdr_g15
    g16 := hdr_g16
    g17 := hdr_g17
    g18 := hdr_g18
    g19 := hdr_g19
    g20 := hdr_g20
    g21 := hdr_g21
    g22 := hdr_g22
    g23 := hdr_g23
    g24 := hdr_g24
    g25 := hdr_g25
    g26 := hdr_g26
    g27 := hdr_g27
  }

private theorem lay : LayTrail a ix mkts := by
  constructor
  · constructor
    all_goals decide +kernel
  all_goals
    simp only [mkts, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem nav : NavHyp a ix s0.slot s0 := by
  constructor
  all_goals decide +kernel

private theorem burn : B1HypFull a ix s0 := by
  constructor
  · decide +kernel
  · intro _
    decide +kernel
  · decide +kernel

private theorem payout : payoutOfFull a ix s0 = 1 := by decide +kernel

/-- Concrete dispatcher inputs and payout arithmetic, reusing the imported open fixture exactly. -/
theorem open_delayed_fixture_dispatch_inputs :
    HdrN 14 ACC_MEM_LO a ix progId s0 ∧ LayTrail a ix mkts ∧ NavHyp a ix s0.slot s0 ∧
    B1HypFull a ix s0 ∧ WithdrawSafety a mkts 14 s0 ∧ payoutOfFull a ix s0 = 1 :=
  ⟨hdr, lay, nav, burn, open_delayed_fixture_withdrawSafety, payout⟩

end Percolator.Verify.TypedVaultOpenDelayedWitnessRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenDelayedWitnessRun."
