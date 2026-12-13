import Percolator.Verify.TypedRewardAccountDbComplete

namespace Percolator.Verify.TypedRewardAccountDbFinal

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete

deriving instance DecidableEq for ChainAcct

private theorem db_ext {c d : AccountDb} (accounts : c.accts = d.accts)
    (slot : c.slot = d.slot) (start : c.epochStartTimestamp = d.epochStartTimestamp)
    (epoch : c.epoch = d.epoch) (leader : c.leaderScheduleEpoch = d.leaderScheduleEpoch)
    (time : c.unixTimestamp = d.unixTimestamp) (rent : c.rent = d.rent) : c = d := by
  cases c
  cases d
  cases accounts
  cases slot
  cases start
  cases epoch
  cases leader
  cases time
  cases rent
  rfl

private def witnessKey (n : Nat) : Pubkey := ⟨UInt64.ofNat n, 0, 0, 0⟩

private def witnessCfg : ByteArray :=
  ⟨#[
    82, 69, 87, 77, 2, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 221, 246, 225, 215, 101, 161, 147,
    217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessOldEpoch : ByteArray :=
  ⟨#[
    69, 80, 67, 72, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessFreshEpoch : ByteArray :=
  ⟨#[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessQuote : ByteArray :=
  ⟨#[
    11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 26, 15, 196, 75, 14, 89, 217, 125, 213, 103, 81, 60, 65, 142, 226, 158,
    153, 90, 48, 4, 151, 184, 202, 214, 7, 90, 233, 16, 138, 1, 241, 183, 10, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessTarget : ByteArray :=
  ⟨#[
    5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 26, 15, 196, 75, 14, 89, 217, 125, 213, 103, 81, 60, 65, 142, 226, 158,
    153, 90, 48, 4, 151, 184, 202, 214, 7, 90, 233, 16, 138, 1, 241, 183, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessCfg1 : ByteArray :=
  ⟨#[
    82, 69, 87, 77, 2, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 221, 246, 225, 215, 101, 161, 147,
    217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    11, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessCfg2 : ByteArray :=
  ⟨#[
    82, 69, 87, 77, 2, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 221, 246, 225, 215, 101, 161, 147,
    217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    11, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessEpoch1 : ByteArray :=
  ⟨#[
    69, 80, 67, 72, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessEpoch2 : ByteArray :=
  ⟨#[
    69, 80, 67, 72, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessMint : ByteArray :=
  ⟨#[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def witnessAuthority : Pubkey :=
  ⟨9068377242622758682, 11448869613565208533, 15477386028161981081, 13254376870828923399⟩

private def witnessDbAt (phase : Nat) : AccountDb :=
  { accts := fun key => some
      { key := key
        owner := if key = witnessKey 8 ∨ key = witnessKey 4 ∨ key = witnessKey 5 ∨ key = witnessKey 11
          then splTokenProgId else Pubkey.zero
        lamports := 0
        data := if key = witnessKey 1 then
          if phase = 0 then witnessCfg else if phase = 1 then witnessCfg1 else witnessCfg2
          else if key = witnessKey 2 then
            if phase = 0 then witnessOldEpoch else witnessEpoch1
          else if key = witnessKey 7 then
            if phase = 2 then witnessEpoch2 else witnessFreshEpoch
          else if key = witnessKey 8 then witnessQuote
          else if key = witnessKey 4 then witnessTarget
          else if key = witnessKey 5 ∨ key = witnessKey 11 then witnessMint
          else ByteArray.empty }
    keysConsistent := by
      intro key acct same
      cases same
      rfl }

private def witnessDb : AccountDb := witnessDbAt 0

private def witnessLayout : RewardDbLayout :=
  { progId := Pubkey.zero
    cfgKey := witnessKey 1
    quoteVaultKey := witnessKey 8
    targetEscrowKey := witnessKey 4
    activeEpoch? := some (witnessKey 2)
    activeReceipts := []
    settledEpochs := [] }

private def witnessSettleTx : RewardDbTxn :=
  { metas := [⟨witnessKey 1, true⟩, ⟨witnessKey 2, true⟩, ⟨witnessAuthority, false⟩,
      ⟨witnessKey 4, false⟩, ⟨witnessKey 5, false⟩, ⟨splTokenProgId, false⟩]
    signers := []
    ix := ⟨#[3]⟩ }

private def witnessResultOk : SvmStep Unit → Bool
  | .ok () _ => true
  | .err _ _ => false

private theorem witnessSettleOk :
    witnessResultOk (RewardModule.dispatch ACC_MEM_LO (witnessSettleTx.serialize witnessLayout witnessDb)) =
      true := by
  decide +kernel

private def witnessLayout1 : RewardDbLayout := witnessLayout.settle (witnessKey 2)

private def witnessDb1 : AccountDb := witnessDbAt 1

private def witnessStartTx : RewardDbTxn :=
  { metas := [⟨witnessKey 1, true⟩, ⟨witnessKey 7, true⟩, ⟨witnessKey 9, false⟩,
      ⟨witnessKey 10, false⟩, ⟨witnessAuthority, false⟩, ⟨witnessKey 11, false⟩,
      ⟨witnessKey 12, false⟩, ⟨witnessKey 8, false⟩, ⟨splTokenProgId, false⟩,
      ⟨witnessKey 14, false⟩]
    signers := []
    ix := ⟨#[1]⟩ }

private theorem witnessStartOk :
    witnessResultOk (RewardModule.dispatch ACC_MEM_LO (witnessStartTx.serialize witnessLayout1 witnessDb1)) =
      true := by
  decide +kernel

private def witnessLayout2 : RewardDbLayout := witnessLayout1.start (witnessKey 7)

private def witnessDb2 : AccountDb := witnessDbAt 2

private theorem witnessInitialInv : RewardDbInv witnessLayout witnessDb := by
  constructor
  · decide +kernel
  · intro ep active
    change some (witnessKey 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (witnessKey 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (witnessKey 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro idle
    change some (witnessKey 2) = none at idle
    cases idle
  · intro p member
    change p ∈ [] at member
    cases member
  · exact Nat.zero_le _
  · decide +kernel
  · exact List.nodup_nil
  · intro _
    rfl
  · constructor
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Or.inl (by decide +kernel)
    · intro ep active
      change some (witnessKey 2) = some ep at active
      cases Option.some.inj active
      decide +kernel
    · intro p hp
      cases hp
    · intro rc hr
      cases hr
    · decide +kernel
    · decide +kernel

private theorem witnessSettleAccount1 :
    (witnessSettleTx.execute witnessLayout witnessDb).accts (witnessKey 1) = witnessDb1.accts (witnessKey 1) := by
  decide +kernel

private theorem witnessSettleAccount2 :
    (witnessSettleTx.execute witnessLayout witnessDb).accts (witnessKey 2) = witnessDb1.accts (witnessKey 2) := by
  decide +kernel

private theorem witnessSettleSucceeds : witnessSettleTx.Succeeds witnessLayout witnessDb witnessDb1 := by
  have ok := witnessSettleOk
  cases run : RewardModule.dispatch ACC_MEM_LO (witnessSettleTx.serialize witnessLayout witnessDb) with
  | ok value post =>
    cases value
    refine ⟨rfl, post, run, ?_⟩
    have accts : (commitTx witnessDb witnessSettleTx.metas witnessSettleTx.signers post).accts = witnessDb1.accts := by
      funext key
      by_cases h1 : key = witnessKey 1
      · subst key
        have computed := witnessSettleAccount1
        have success : witnessSettleTx.Succeeds witnessLayout witnessDb
            (commitTx witnessDb witnessSettleTx.metas witnessSettleTx.signers post) := ⟨rfl, post, run, rfl⟩
        exact (congrArg (fun db : AccountDb => db.accts (witnessKey 1)) success.execute).symm.trans computed
      by_cases h2 : key = witnessKey 2
      · subst key
        have computed := witnessSettleAccount2
        have success : witnessSettleTx.Succeeds witnessLayout witnessDb
            (commitTx witnessDb witnessSettleTx.metas witnessSettleTx.signers post) := ⟨rfl, post, run, rfl⟩
        exact (congrArg (fun db : AccountDb => db.accts (witnessKey 2)) success.execute).symm.trans computed
      have readonly : metaIsWritable witnessSettleTx.metas key = false := by
        simp [metaIsWritable, witnessSettleTx, List.any_cons, Ne.symm h1, Ne.symm h2]
      rw [commitTx_readOnly_eq _ _ _ _ readonly]
      simp only [witnessDb, witnessDb1, witnessDbAt, h1, h2, ↓reduceIte,
        show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide]
    exact (db_ext accts rfl rfl rfl rfl rfl rfl).symm
  | err code failed =>
    rw [run] at ok
    cases ok

private theorem witnessSettleBound : witnessSettleTx.Bound witnessLayout witnessDb := by
  constructor
  · unfold AgaveTxBounds
    refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    intro m hm
    simp only [witnessSettleTx, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _
    rfl
  · decide +kernel
  · exact defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _

/-- A concrete persistent database executes a real, freshly serialized compiled settlement. -/
private theorem witnessStartAccount1 :
    (witnessStartTx.execute witnessLayout1 witnessDb1).accts (witnessKey 1) = witnessDb2.accts (witnessKey 1) := by
  decide +kernel

private theorem witnessStartAccount7 :
    (witnessStartTx.execute witnessLayout1 witnessDb1).accts (witnessKey 7) = witnessDb2.accts (witnessKey 7) := by
  decide +kernel

private theorem witnessStartSucceeds : witnessStartTx.Succeeds witnessLayout1 witnessDb1 witnessDb2 := by
  have ok := witnessStartOk
  cases run : RewardModule.dispatch ACC_MEM_LO (witnessStartTx.serialize witnessLayout1 witnessDb1) with
  | ok value post =>
    cases value
    refine ⟨rfl, post, run, ?_⟩
    have accts : (commitTx witnessDb1 witnessStartTx.metas witnessStartTx.signers post).accts = witnessDb2.accts := by
      funext key
      by_cases h1 : key = witnessKey 1
      · subst key
        have computed := witnessStartAccount1
        have success : witnessStartTx.Succeeds witnessLayout1 witnessDb1
            (commitTx witnessDb1 witnessStartTx.metas witnessStartTx.signers post) := ⟨rfl, post, run, rfl⟩
        exact (congrArg (fun db : AccountDb => db.accts (witnessKey 1)) success.execute).symm.trans computed
      by_cases h7 : key = witnessKey 7
      · subst key
        have computed := witnessStartAccount7
        have success : witnessStartTx.Succeeds witnessLayout1 witnessDb1
            (commitTx witnessDb1 witnessStartTx.metas witnessStartTx.signers post) := ⟨rfl, post, run, rfl⟩
        exact (congrArg (fun db : AccountDb => db.accts (witnessKey 7)) success.execute).symm.trans computed
      have readonly : metaIsWritable witnessStartTx.metas key = false := by
        simp [metaIsWritable, witnessStartTx, List.any_cons, Ne.symm h1, Ne.symm h7]
      rw [commitTx_readOnly_eq _ _ _ _ readonly]
      simp only [witnessDb1, witnessDb2, witnessDbAt, h1, h7, ↓reduceIte,
        show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide]
    exact (db_ext accts rfl rfl rfl rfl rfl rfl).symm
  | err code failed =>
    rw [run] at ok
    cases ok

private theorem witnessFinalCfgOwner : dbOwner witnessDb2 (witnessKey 1) = Pubkey.zero := by
  decide +kernel

private theorem witnessFinalQuoteOwner : dbOwner witnessDb2 (witnessKey 8) = splTokenProgId := by
  decide +kernel

private theorem witnessFinalTargetOwner : dbOwner witnessDb2 (witnessKey 4) = splTokenProgId := by
  decide +kernel

private theorem witnessFinalActiveOwner : dbOwner witnessDb2 (witnessKey 7) = Pubkey.zero := by
  decide +kernel

private theorem witnessFinalSettledOwner : dbOwner witnessDb2 (witnessKey 2) = Pubkey.zero := by
  decide +kernel

private theorem witnessFinalQuoteKey :
    dbPubkey witnessDb2 (witnessKey 1) RewOff.quoteVault = witnessKey 8 := by
  decide +kernel

private theorem witnessFinalTargetKey :
    dbPubkey witnessDb2 (witnessKey 1) RewOff.targetEscrow = witnessKey 4 := by
  decide +kernel

private theorem witnessFinalBinding : RewardDbBinding witnessLayout2 witnessDb2 := by
  constructor
  · decide +kernel
  · decide +kernel
  · exact witnessFinalCfgOwner
  · exact witnessFinalQuoteOwner
  · exact Or.inl witnessFinalTargetOwner
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    exact witnessFinalActiveOwner
  · intro p hp
    change p ∈ [(witnessKey 2, [])] at hp
    have eq := List.mem_singleton.mp hp
    subst p
    exact witnessFinalSettledOwner
  · intro rc hr
    cases hr
  · exact witnessFinalQuoteKey
  · exact witnessFinalTargetKey

private theorem witnessFinalInv : RewardDbInv witnessLayout2 witnessDb2 := by
  constructor
  · decide +kernel
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro idle
    cases idle
  · intro p member
    change p ∈ [(witnessKey 2, [])] at member
    have eq := List.mem_singleton.mp member
    subst p
    constructor
    · constructor
      all_goals decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact List.nodup_nil
  · intro _
    rfl
  · exact witnessFinalBinding

private theorem witnessStartBound : witnessStartTx.Bound witnessLayout1 witnessDb1 := by
  constructor
  · unfold AgaveTxBounds
    refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    intro m hm
    simp only [witnessStartTx, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · rfl
  · intro opcode
    have impossible : (1 : UInt8) = 0 := opcode
    cases impossible
  · intro opcode
    have impossible : (1 : UInt8) = 0 := opcode
    cases impossible
  · intro _
    rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _


private theorem witnessNoReceiptMagic (rc : Pubkey) :
    (dbWord witnessDb rc BidOff.magic).toUInt32 ≠ MAGIC_BID := by
  intro magic
  change (byteArrayReadU64 (if rc = witnessKey 1 then witnessCfg
    else if rc = witnessKey 2 then
      witnessOldEpoch
    else if rc = witnessKey 7 then witnessFreshEpoch
    else if rc = witnessKey 8 then witnessQuote
    else if rc = witnessKey 4 then witnessTarget
    else if rc = witnessKey 5 ∨ rc = witnessKey 11 then witnessMint
    else ByteArray.empty) 0).toUInt32 = MAGIC_BID at magic
  repeat' first | split at magic
  all_goals revert magic
  all_goals decide +kernel

private theorem witnessNoReceipt (rc ep : Pubkey) (epId : UInt64) :
    ¬ RewardReceiptBound witnessLayout witnessDb rc ep epId := by
  intro bound
  exact witnessNoReceiptMagic rc bound.2.1

private theorem witnessInitialReceipts : RewardReceiptExact witnessLayout witnessDb := by
  constructor
  · intro ep active rc
    constructor
    · intro member
      cases member
    · intro bound
      exact False.elim (witnessNoReceipt rc ep _ bound)
  · intro ep active rc epId bound
    exact False.elim (witnessNoReceipt rc ep epId bound)
  · intro _
    rfl
  · intro p member
    cases member
  · intro p member
    cases member
  · intro ep inactive untracked rc epId
    exact witnessNoReceipt rc ep epId

private theorem witnessInitialEpochs : RewardEpochBinding witnessLayout witnessDb := by
  constructor
  · decide +kernel
  · intro ep active
    change some (witnessKey 2) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro p member
    cases member
  · exact List.nodup_nil

private theorem witnessInitialCustody : RewardDbCustody witnessAuthority witnessLayout witnessDb := by
  constructor
  · decide +kernel
  · change ed25519IsOffCurve witnessAuthority = true
    decide +kernel
  all_goals decide +kernel

private theorem witnessInitialComplete : CompleteRewardDbInv witnessAuthority witnessLayout witnessDb :=
  ⟨witnessInitialInv, witnessInitialReceipts, witnessInitialEpochs, witnessInitialCustody⟩

private theorem witnessFinalMagic :
    (dbWord witnessDb2 (witnessKey 1) BidOff.magic).toUInt32 ≠ MAGIC_BID ∧
    (dbWord witnessDb2 (witnessKey 2) BidOff.magic).toUInt32 ≠ MAGIC_BID ∧
    (dbWord witnessDb2 (witnessKey 7) BidOff.magic).toUInt32 ≠ MAGIC_BID := by
  decide +kernel

private theorem witnessFinalNoReceiptMagic (rc : Pubkey) :
    (dbWord witnessDb2 rc BidOff.magic).toUInt32 ≠ MAGIC_BID := by
  by_cases h1 : rc = witnessKey 1
  · subst rc
    exact witnessFinalMagic.1
  by_cases h2 : rc = witnessKey 2
  · subst rc
    exact witnessFinalMagic.2.1
  by_cases h7 : rc = witnessKey 7
  · subst rc
    exact witnessFinalMagic.2.2
  have startReadonly : metaIsWritable witnessStartTx.metas rc = false := by
    simp [metaIsWritable, witnessStartTx, List.any_cons, Ne.symm h1, Ne.symm h7]
  have settleReadonly : metaIsWritable witnessSettleTx.metas rc = false := by
    simp [metaIsWritable, witnessSettleTx, List.any_cons, Ne.symm h1, Ne.symm h2]
  have second : dbData witnessDb2 rc = dbData witnessDb1 rc := by
    obtain ⟨_, post, _, eq⟩ := witnessStartSucceeds
    rw [eq]
    exact witnessStartTx.committed_readonly witnessDb1 post startReadonly
  have first : dbData witnessDb1 rc = dbData witnessDb rc := by
    obtain ⟨_, post, _, eq⟩ := witnessSettleSucceeds
    rw [eq]
    exact witnessSettleTx.committed_readonly witnessDb post settleReadonly
  simpa only [dbWord, second, first] using witnessNoReceiptMagic rc

private theorem witnessFinalReceipts : RewardReceiptExact witnessLayout2 witnessDb2 := by
  have absent (rc ep : Pubkey) (epId : UInt64) :
      ¬ RewardReceiptBound witnessLayout2 witnessDb2 rc ep epId := by
    intro bound
    exact witnessFinalNoReceiptMagic rc bound.2.1
  constructor
  · intro ep active rc
    constructor
    · intro member
      cases member
    · intro bound
      exact False.elim (absent rc ep _ bound)
  · intro ep active rc epId bound
    exact False.elim (absent rc ep epId bound)
  · intro _
    rfl
  · intro p member
    change p ∈ [(witnessKey 2, [])] at member
    have eq := List.mem_singleton.mp member
    subst p
    refine ⟨List.nodup_nil, ?_⟩
    intro rc
    constructor
    · intro impossible
      cases impossible
    · intro bound
      exact False.elim (absent rc (witnessKey 2) _ bound)
  · intro p member rc epId bound
    exact False.elim (absent rc p.1 epId bound)
  · intro ep inactive untracked rc epId
    exact absent rc ep epId

private theorem witnessFinalEpochs : RewardEpochBinding witnessLayout2 witnessDb2 := by
  constructor
  · decide +kernel
  · intro ep active
    change some (witnessKey 7) = some ep at active
    cases Option.some.inj active
    decide +kernel
  · intro p member
    change p ∈ [(witnessKey 2, [])] at member
    have eq := List.mem_singleton.mp member
    subst p
    decide +kernel
  · decide +kernel

private theorem witnessFinalCustody : RewardDbCustody witnessAuthority witnessLayout2 witnessDb2 := by
  constructor
  · decide +kernel
  · change ed25519IsOffCurve witnessAuthority = true
    decide +kernel
  all_goals decide +kernel

private theorem witnessFinalComplete : CompleteRewardDbInv witnessAuthority witnessLayout2 witnessDb2 :=
  ⟨witnessFinalInv, witnessFinalReceipts, witnessFinalEpochs, witnessFinalCustody⟩

/-- Custodied vaults survive compiled settlement and a fresh serialization that starts a different epoch. -/
theorem completeRewardDbTrace_multi_tx_witness :
    CompleteRewardDbInv witnessAuthority witnessLayout witnessDb ∧
    CompleteRewardDbTrace witnessAuthority witnessLayout witnessDb witnessLayout2 witnessDb2 ∧
    CompleteRewardDbInv witnessAuthority witnessLayout2 witnessDb2 ∧ witnessKey 7 ≠ witnessKey 2 ∧
    witnessSettleTx.Succeeds witnessLayout witnessDb witnessDb1 ∧
    witnessStartTx.Succeeds witnessLayout1 witnessDb1 witnessDb2 := by
  have settle : CompleteRewardDbStep witnessAuthority witnessLayout witnessDb witnessLayout1 witnessDb1 :=
    .settleEpoch (tx := witnessSettleTx) (witnessKey 2) (by decide +kernel) rfl rfl
      (by decide +kernel) witnessSettleBound witnessSettleSucceeds
  have start : CompleteRewardDbStep witnessAuthority witnessLayout1 witnessDb1 witnessLayout2 witnessDb2 :=
    .startEpoch (tx := witnessStartTx) (witnessKey 7) (by decide +kernel) rfl (by decide +kernel) rfl
      (by decide +kernel) witnessStartBound witnessStartSucceeds
  exact ⟨witnessInitialComplete, ((CompleteRewardDbTrace.refl _ _).step settle).step start,
    witnessFinalComplete, by decide +kernel, witnessSettleSucceeds, witnessStartSucceeds⟩

end Percolator.Verify.TypedRewardAccountDbFinal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbFinal."
