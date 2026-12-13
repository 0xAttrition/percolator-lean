/- Insurance share pricing, Core market transitions, compiled handler contracts, and directed rounding. -/
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedSimpleSpecs

namespace Percolator.Verify.TypedModuleMathAndIns
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open InsuranceModule TypedInsuranceSpecs SharePool SharePoolMath Percolator.Core.Kernels.Specs

/-! ### Share pricing -/
theorem virtual_offset_share_bounds (amount shares assets assetOffset shareOffset burn : Nat) (ha : 0 < assetOffset)
    (hs : 0 < shareOffset) (hb : burn ≤ shares) (hBacking : shares * assetOffset ≤ assets * shareOffset) :
    let A := assets + assetOffset
    let S := shares + shareOffset
    let mint := sharesOf amount S A
    let payout := redemptionOf burn S A
    mint * A ≤ amount * S ∧ A * (S + mint) ≤ (A + amount) * S ∧ payout ≤ assets ∧ payout * S ≤ burn * A ∧
      A * (S - burn) ≤ (A - payout) * S ∧ redemptionOf mint (S + mint) (A + amount) ≤ amount :=
  ⟨sharesOf_mul_le _ _ _, mint_nav_monotone _ _ _ (by omega) (by omega), redeemAssets_le_assets ⟨shareOffset,
    assetOffset⟩ burn shares assets hb hBacking, redemptionOf_mul_le _ _ _, burn_nav_monotone _ _ _ (by omega)
    (by omega), lp_roundtrip_no_profit _ _ _ (by omega) (by omega)⟩
theorem virtual_offset_donation_no_profit (amount assets shares assetOffset shareOffset donation : Nat)
    (ha : 0 < assetOffset) (hs : 0 < shareOffset) :
    let A := assets + assetOffset
    let S := shares + shareOffset
    let mint := sharesOf amount S A
    redemptionOf mint (S + mint) (A + amount + donation) ≤ amount + donation := by
  intro A S mint
  refine mulDivNat_le_of_mul_le (d := S + mint) (by omega) ?_
  have hm : mint * A ≤ amount * S := floorMulDiv_mul_le amount S A (Nat.add_pos_right _ ha)
  simp only [Nat.mul_add, Nat.add_mul] at ⊢ hm
  rw [Nat.mul_comm amount mint, Nat.mul_comm donation mint]
  omega
theorem one_atom_donation_preserves_positive_mint (amount effectiveShares : Nat) (hAmount : 2 ≤ amount)
    (hShares : 0 < effectiveShares) : 1 ≤ sharesOf amount effectiveShares (effectiveShares + 1) :=
  (Nat.le_div_iff_mul_le (by omega : 0 < effectiveShares + 1)).mpr
    (Nat.le_trans (by omega) (Nat.mul_le_mul_right effectiveShares hAmount))
theorem virtual_offset_seed_donate_victim_no_profit (seed donation victim virtualShares : Nat)
    (hVirtual : 0 < virtualShares) :
    let attacker := seed * virtualShares
    let assets := seed + donation + 1
    let total := attacker + virtualShares
    let mint := sharesOf victim total assets
    redemptionOf attacker (total + mint) (assets + victim) ≤ seed + donation := by
  simpa only [mintShares, redeemAssets, Nat.zero_add, Nat.div_one, sharesOf, redemptionOf, mulDivNat, Nat.add_right_comm
    _ virtualShares, Nat.add_right_comm _ 1] using (safeOffset_inflation_no_profit ⟨virtualShares, 1⟩ seed donation
    victim ⟨hVirtual, Nat.zero_lt_one, hVirtual⟩).1
theorem first_ins_deposit_locks_donation (donation amount : Nat) (h : DEAD_INS_SHARES.toNat < amount) :
    let S := donation + amount
    let mint := insDepositMintNat 0 donation amount
    0 < mint ∧ DEAD_INS_SHARES.toNat ≤ S - mint ∧ redemptionOf mint S S = mint := by
  change 0 < amount - DEAD_INS_SHARES.toNat ∧ _ ≤ donation + amount - (amount - DEAD_INS_SHARES.toNat) ∧ _
  exact ⟨Nat.sub_pos_of_lt h, by omega, (first_deposit_dead_shares_lock donation amount DEAD_INS_SHARES.toNat h).1⟩
theorem insurance_burn_preserves_backing (cash fronted total burn : Nat) (ht : 0 < total) (hb : burn ≤ total) :
    let payout := redemptionOf burn total cash
    payout ≤ cash ∧ cash * (total - burn) ≤ (cash - payout) * total ∧ (cash + fronted) * (total - burn) ≤
      (cash - payout + fronted) * total ∧ (0 < fronted → 0 < burn →
      (cash + fronted) * (total - burn) < (cash - payout + fronted) * total) :=
  withdraw_cash_only_preserves_both cash fronted total burn ht hb
theorem insurance_mint_preserves_backing (cash fronted total amount : Nat) (ht : 0 < total)
    (hn : 0 < cash + fronted) : let mint := sharesOf amount total (cash + fronted)
    (cash + fronted) * (total + mint) ≤ (cash + amount + fronted) * total ∧ cash * (total + mint) ≤ (cash + amount) *
      total := by
  simpa only [sharesOf, Nat.add_right_comm cash amount fronted] using
    deposit_at_combined_nav_preserves_both cash fronted total amount hn ht

/-! ### Late-depositor floor across interleaved pool and Core transitions -/
private theorem capFloor {a b bps : Nat} (hc : b * 10_000 ≤ (a + b) * bps) :
    (a + b) * (10_000 - bps) ≤ a * 10_000 := by
  rw [Nat.mul_sub, Nat.add_mul]
  omega
private theorem traceBacking {cash fronted total cap : Nat} (_hb : cap ≤ 10_000) (ht : 0 < total)
    (hc : fronted * 10_000 ≤ (cash + fronted) * cap) {last : Nat × Nat × Nat × Bool} (h : InsPoolTrace cap (cash,
    fronted, total, false) last) : 0 < last.2.2.1 ∧ (last.2.2.2 = false → (cash + fronted) * last.2.2.1 ≤ (last.1 +
    last.2.1) * total) ∧ ((cash + fronted) * (10_000 - cap)) * last.2.2.1 ≤ (last.1 * 10_000) * total := by
  have stepC {I S J T : Nat} (hS : 0 < S) (hB : ((cash + fronted) * (10_000 - cap)) * S ≤ (I * 10_000) * total)
      (hSt : I * T ≤ J * S) : ((cash + fronted) * (10_000 - cap)) * T ≤ (J * 10_000) * total :=
    nav_monotone_trans hB (by simpa only [Nat.mul_right_comm _ 10_000] using Nat.mul_le_mul_right 10_000 hSt) hS
  induction h with
  | refl => exact ⟨ht, fun _ => Nat.le_refl _, Nat.mul_le_mul_right _ (capFloor hc)⟩
  | @snoc pre post _ step ih =>
    rcases pre with ⟨I, F, S, res⟩
    rcases post with ⟨J, G, T, res'⟩
    obtain ⟨hS, hNav, hCash⟩ := ih
    dsimp only at hS hNav hCash ⊢
    cases step with
    | deposit _ _ _ amt _ hn =>
      have ⟨hN, hC⟩ := deposit_at_combined_nav_preserves_both I F S amt hn hS
      exact ⟨Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _), fun hR => nav_monotone_trans (hNav hR)
        (Nat.add_right_comm I F amt ▸ hN) hS, stepC hS hCash hC⟩
    | donate _ _ _ amt => exact ⟨hS, fun hR => Nat.le_trans (hNav hR) (Nat.mul_le_mul_right _ (by omega)),
        stepC hS hCash (Nat.mul_le_mul_right _ (Nat.le_add_right _ amt))⟩
    | withdraw _ _ _ b p _ hL hP =>
      obtain ⟨_, hC, hN⟩ := withdraw_capped_preserves_both I F S b p hS (Nat.le_of_lt hL) hP
      exact ⟨by omega, fun hR => nav_monotone_trans (hNav hR) hN hS, stepC hS hCash hC⟩
    | fronting _ _ _ mv _ hCap =>
      have hE : I - mv + (F + mv) = I + F := by omega
      have hFl := capFloor (hE ▸ hCap)
      rw [hE] at hFl ⊢
      exact ⟨hS, fun _ => hNav rfl, Nat.le_trans (Nat.mul_right_comm (I + F) total (10_000 - cap) ▸
        Nat.mul_right_comm (cash + fronted) S (10_000 - cap) ▸ Nat.mul_le_mul_right (10_000 - cap) (hNav rfl))
        (Nat.mul_le_mul_right total hFl)⟩
    | repay _ _ _ rep => exact ⟨hS, fun hR => (show I + rep + (F - rep) = I + F by omega) ▸ hNav hR,
        stepC hS hCash (Nat.mul_le_mul_right _ (Nat.le_add_right _ rep))⟩
    | resolveSweep => exact ⟨hS, fun hR => Bool.noConfusion hR, hCash⟩
private theorem lateFloor {cash fronted total finalCash finalTotal : Nat} (amount scale retained : Nat) (ht : 0 < total)
    (hFinal : 0 < finalTotal) (hNav : 0 < cash + fronted) (h : ((cash + fronted) * retained) * finalTotal ≤ finalCash
    * (scale * total)) (hScale : 0 < scale) : (sharesOf amount total (cash + fronted) * (cash + fronted) * retained) /
    (scale * total) ≤ redemptionOf (sharesOf amount total (cash + fronted)) finalTotal finalCash ∧ amount * total <
    (sharesOf amount total (cash + fronted) + 1) * (cash + fronted) ∧ retained * (amount * total) * finalTotal ≤ scale *
    (sharesOf amount total (cash + fronted) * finalCash) * total + retained * (cash + fronted) * finalTotal := by
  let m := sharesOf amount total (cash + fronted)
  have hd := (floorMulDiv_exact_sandwich amount total (cash + fronted) hNav).2
  have ha : retained * ((m + 1) * (cash + fronted)) * finalTotal = m * ((cash + fronted) * retained * finalTotal) +
      retained * (cash + fronted) * finalTotal := by
    rw [Nat.add_mul m 1, Nat.one_mul, Nat.mul_add, Nat.add_mul]
    ac_rfl
  have hb : m * (finalCash * (scale * total)) + retained * (cash + fronted) * finalTotal = scale * (m * finalCash) *
      total + retained * (cash + fronted) * finalTotal := by ac_rfl
  have hp : (m * (cash + fronted) * retained) / (scale * total) ≤ redemptionOf m finalTotal finalCash := by
    simpa [redemptionOf, Nat.mul_assoc] using SharePool.nav_monotone_implies_redemption_monotone _ (Nat.mul_pos hScale
      ht) hFinal h
  exact ⟨hp, hd, Nat.le_trans (ha ▸ Nat.mul_le_mul_right finalTotal (Nat.mul_le_mul_left retained (Nat.le_of_lt hd)))
    (hb ▸ Nat.add_le_add_right (Nat.mul_le_mul_left m h) _)⟩
theorem insModule_late_depositor_unconditional_cash_floor {cash fronted total finalCash finalFronted finalTotal cap
    amount : Nat} {resolved : Bool} (hCapBps : cap ≤ 10_000) (hCap : fronted * 10_000 ≤ (cash + fronted) * cap)
    (hTotal : 0 < total) (hNav : 0 < cash + fronted) (hTrace : InsPoolTrace cap (cash, fronted, total, false)
    (finalCash, finalFronted, finalTotal, resolved)) : let minted := sharesOf amount total (cash + fronted)
    0 < finalTotal ∧ (resolved = false → (cash + fronted) * finalTotal ≤ (finalCash + finalFronted) * total) ∧
      (minted * (cash + fronted) * (10_000 - cap)) / (10_000 * total) ≤ redemptionOf minted finalTotal finalCash ∧
      amount * total < (minted + 1) * (cash + fronted) ∧ (10_000 - cap) * (amount * total) * finalTotal ≤
        10_000 * (minted * finalCash) * total + (10_000 - cap) * (cash + fronted) * finalTotal :=
  let ⟨hp, hn, hf⟩ := traceBacking hCapBps hTotal hCap hTrace
  ⟨hp, hn, lateFloor amount _ _ hTotal hp hNav (by simpa [Nat.mul_assoc] using hf) (by decide)⟩
theorem insModule_late_depositor_ins5000_floor {cash fronted total finalCash finalFronted finalTotal cap amount : Nat}
    {resolved : Bool} (hCapBps : cap ≤ 5000) (hCap : fronted * 10_000 ≤ (cash + fronted) * cap) (hTotal : 0 < total)
    (hNav : 0 < cash + fronted) (hTrace : InsPoolTrace cap (cash, fronted, total, false) (finalCash, finalFronted,
    finalTotal, resolved)) : let minted := sharesOf amount total (cash + fronted)
    0 < finalTotal ∧ (minted * (cash + fronted)) / (2 * total) ≤ redemptionOf minted finalTotal finalCash ∧
      (amount * total) * finalTotal ≤ 2 * (minted * finalCash) * total + (cash + fronted) * finalTotal :=
  let ⟨hp, _, hf⟩ := traceBacking (by omega : cap ≤ 10_000) hTotal hCap hTrace
  have h5 : (cash + fronted) * finalTotal ≤ finalCash * (2 * total) := Nat.le_of_mul_le_mul_left (by
    rw [← Nat.mul_assoc, Nat.mul_comm 5000, Nat.mul_left_comm 5000 finalCash, ← Nat.mul_assoc 5000, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right finalTotal (Nat.mul_le_mul_left _ (by omega))) hf) (by decide)
  let ⟨hP, _, hT⟩ := lateFloor (finalCash := finalCash) (finalTotal := finalTotal) amount 2 1 hTotal hp hNav (by
    simpa only [Nat.mul_one] using h5) (by decide)
  ⟨hp, by simpa only [Nat.mul_one] using hP, by simpa only [Nat.one_mul] using hT⟩

/-! ### Committed market transitions for vault operations and open-PnL resolution -/
section CoreMktInsLaw
open Percolator.Verify.TypedVaultSpecs Percolator.Core.VaultOps Percolator.Core.SimpleOps
open Percolator.Verify.TypedSimpleSpecs (handleResolveMarket_spec)
def CoreMktInsStep (progId : Pubkey) (signers : List Pubkey) (c c' : Chain) : Prop :=
  ∀ k m1 m2, c.accts k = some m1 → c'.accts k = some m2 → MktInsStepLaw progId signers m1 m2
def CoreMktTouched (progId : Pubkey) (c c' : Chain) (P : ChainAcct → ChainAcct → Prop) : Prop :=
  ∃ k m1 m2, c.accts k = some m1 ∧ c'.accts k = some m2 ∧ isLiveMktAcct progId m1 ∧ isLiveMktAcct progId m2 ∧ P m1 m2
private theorem u64SubEq {x a b : UInt64} (hx : x = a - b) (h : b ≤ a) : x.toNat + b.toNat = a.toNat :=
  hx ▸ (congrArg (· + b.toNat) (UInt64.toNat_sub_of_le a b h)).trans (Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp h))
private theorem law_mono {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct} (hS : acctMktStatus m2 = acctMktStatus
    m1) (hF : (acctMktInsFronted m2).toNat ≤ (acctMktInsFronted m1).toNat) (hI : (acctMktInsurance m1).toNat ≤
    (acctMktInsurance m2).toNat) (hSum : (acctMktInsurance m1).toNat + (acctMktInsFronted m1).toNat ≤
    (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) : MktInsStepLaw pid sg m1 m2 := fun _ _ =>
  (show acctMktStatus m2 = acctMktStatus m1 from hS) ▸ ⟨id, fun h1 h2 => Nat.eq_zero_of_le_zero ((h2.resolve_left
    (not_not_intro h1)) ▸ hF), Or.inr ⟨fun _ => ⟨hSum, Or.inl ⟨hI, hF⟩⟩, fun _ _ => hI⟩⟩
private theorem law_keep {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct} (hS : acctMktStatus m2 = acctMktStatus
    m1) (hF : acctMktInsFronted m2 = acctMktInsFronted m1) (hI : (acctMktInsurance m1).toNat ≤ (acctMktInsurance
    m2).toNat) : MktInsStepLaw pid sg m1 m2 :=
  law_mono hS (Nat.le_of_eq (congrArg _ hF)) hI (hF ▸ Nat.add_le_add_right hI _)
private theorem law_inst {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} (hNe22 : pid ≠ splToken2022ProgId) {b : TxSlotBundle c metas signers ix pid 7}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : Market → Market} {post : SvmState}
    {Q : ChainAcct → ChainAcct → Prop} (Pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (P : PostGen (svm_codec Market) b src dst mint amount du au hCpi post) (hMag : ∀ m, (au m).magic = m.magic)
    (hQ : ∀ a, Market.readBytes a.data = au (Market.readBytes (b.acct 1).data) → Q (b.acct 1) a) (hLaw : ∀ m1 m2, Q m1
    m2 → MktInsStepLaw pid signers m1 m2) : CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
    CoreMktTouched pid c (commitTx c metas signers post) Q := by
  obtain ⟨a, ha, hO, hS, hR⟩ := P.stateCommit
  have hQa := hQ a hR
  refine ⟨fun k m1 m2 h1 h2 => ?_, b.key 1, b.acct 1, a, Pre.stPresent, ha, ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩,
    ⟨hO.trans Pre.stOwner, hS.trans Pre.stSize, ((congrArg Market.magic hR).trans (hMag _)).trans Pre.stMagic⟩, hQa⟩
  by_cases k1 : k = b.key 1
  · exact (Option.some.inj (Pre.stPresent.symm.trans (k1 ▸ h1))) ▸ (Option.some.inj (ha.symm.trans (k1 ▸ h2))) ▸
      hLaw _ _ hQa
  by_cases k0 : k = b.key 0
  · exact (Option.some.inj (Pre.dexPresent.symm.trans (k0 ▸ h1))) ▸ fun hL _ =>
      absurd (hL.2.1.symm.trans Pre.dexSize) (by decide)
  have tokSlot (i : Fin 7) (hi : i = src ∨ i = dst) (hk : k = b.key i) : MktInsStepLaw pid signers m1 m2 := by
    rcases P.tokProg with hTok1 | hTok22
    · rcases hi with rfl | rfl
      · exact (P.spl hTok1).srcCommit.elim fun _ ⟨hP, _, hz, _⟩ => (Option.some.inj (hP.symm.trans (hk ▸ h2))) ▸
          fun _ hL => absurd (hL.2.1.symm.trans hz) (by decide)
      · exact (P.spl hTok1).dstCommit.elim fun _ ⟨hP, _, hz, _⟩ => (Option.some.inj (hP.symm.trans (hk ▸ h2))) ▸
          fun _ hL => absurd (hL.2.1.symm.trans hz) (by decide)
    · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
      · exact fun hL _ => absurd (hL.1.symm.trans ((congrArg (·.owner)
          (AgaveAuto.acctOrEmpty_eq_of_lookup (show c.accts (b.key i) = some m1 from hk ▸ h1))).symm.trans hOwn)) hNe22
      · obtain ⟨_, hP, _, hD⟩ := (P.tok22Keep hTok22 i hi hOwn).1 m1 (hk ▸ h1)
        exact (Option.some.inj (hP.symm.trans (hk ▸ h2))) ▸ law_keep (by simp only [acctMktStatus, hD])
          (by simp only [acctMktInsFronted, hD]) (by simp only [acctMktInsurance, hD, Nat.le_refl])
  exact if ks : k = b.key src then tokSlot src (Or.inl rfl) ks
    else if kd : k = b.key dst then tokSlot dst (Or.inr rfl) kd else
      let ⟨_, hP, _, hD⟩ := P.others k m1 k0 k1 ks kd h1
      (Option.some.inj (hP.symm.trans h2)) ▸ law_keep (by simp only [acctMktStatus, hD])
        (by simp only [acctMktInsFronted, hD]) (by simp only [acctMktInsurance, hD, Nat.le_refl])
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
theorem core_depositInsurance_mktInsStepLaw (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
    CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 => 0 < (byteArrayReadU64 ix 1).toNat ∧
    acctMktStatus m1 ≠ STATUS_RESOLVED ∧ (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat +
    (byteArrayReadU64 ix 1).toNat ∧ acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 :=
  let ⟨b, _, hPos, _, hSt, _, Pre, P, hNW⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 h
  let hRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
  law_inst hNe22 Pre P (fun _ => rfl) (fun _ hR => ⟨UInt64.lt_iff_toNat_lt.mp hPos, fun e => (hRd ▸ hSt).elim
    (fun h' => absurd (h'.symm.trans e) (by decide)) fun h' => absurd (h'.symm.trans e) (by decide), (congrArg
    UInt64.toNat (congrArg Market.insurance hR)).trans (u64_add_toNat_noWrap hNW), congrArg Market.insFronted hR,
    congrArg Market.status hR⟩) fun _ _ q => law_keep q.2.2.2.2 q.2.2.2.1 (by omega)
theorem core_withdrawInsurance_mktInsStepLaw (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
    CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 => acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧
    acctMktInsuranceAuth m1 ∈ signers ∧ 0 < (byteArrayReadU64 ix 1).toNat ∧ (acctMktInsurance m2).toNat +
    (byteArrayReadU64 ix 1).toNat = (acctMktInsurance m1).toNat ∧ acctMktInsFronted m2 = acctMktInsFronted m1 ∧
    acctMktStatus m2 = acctMktStatus m1 :=
  let ⟨b, auth, _, hNz, hAu, hPos, hLe, _, _, Pre, P⟩ := handleWithdrawInsurance_gen hB hPol hNe22 h
  law_inst hNe22 Pre P (fun _ => rfl) (fun _ hR => by
    have hRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
    rw [← hRd] at hNz hAu hLe
    let hA : acctMktInsuranceAuth (b.acct 1) = b.key 2 := hAu
    exact ⟨hNz, hA ▸ auth.signer, UInt64.lt_iff_toNat_lt.mp hPos, u64SubEq (congrArg Market.insurance hR) hLe,
      congrArg Market.insFronted hR, congrArg Market.status hR⟩)
    fun _ _ q _ _ => ⟨fun h => q.2.2.2.2.2.trans h,
    fun h2 h1 => congrArg UInt64.toNat q.2.2.2.2.1 ▸ h1.resolve_left fun hs => absurd (q.2.2.2.2.2.symm.trans h2) hs,
    Or.inl ⟨q.1, q.2.1, congrArg UInt64.toNat q.2.2.2.2.1, by omega⟩⟩
theorem core_depositBuffer_mktInsStepLaw (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
    CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 => acctMktInsurance m2 = acctMktInsurance m1 ∧
    acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 ∧
    0 < (byteArrayReadU64 ix 1).toNat ∧
    (Market.readBytes m2.data).buffer = (Market.readBytes m1.data).buffer + byteArrayReadU64 ix 1 :=
  let ⟨_, _, hPos, _, _, _, Pre, P⟩ := handleDepositBuffer_gen hB hPol hNe22 h
  law_inst hNe22 Pre P (fun _ => rfl) (fun _ hR => ⟨congrArg Market.insurance hR, congrArg Market.insFronted hR,
    congrArg Market.status hR, UInt64.lt_iff_toNat_lt.mp hPos, congrArg Market.buffer hR⟩) fun _ _ q =>
    law_keep q.2.2.1 q.2.1 (Nat.le_of_eq (congrArg _ q.1.symm))
theorem mktInsStepLaw_of_repayRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct} {capDeb : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      insFronted := (Market.readBytes m1.data).insFronted - minU capDeb (Market.readBytes m1.data).insFronted,
      insurance := (Market.readBytes m1.data).insurance + minU capDeb (Market.readBytes m1.data).insFronted,
      cumRepaid := (Market.readBytes m1.data).cumRepaid + minU capDeb (Market.readBytes m1.data).insFronted,
      realizedPool := (Market.readBytes m1.data).realizedPool + (capDeb - minU capDeb (Market.readBytes
        m1.data).insFronted) }) (hNW : (acctMktInsurance m1).toNat + (minU capDeb (acctMktInsFronted m1)).toNat < 2 ^
    64) : MktInsStepLaw pid sg m1 m2 :=
  let hr := minU_toNat capDeb (acctMktInsFronted m1)
  let hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat + (minU capDeb (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insurance hR)).trans (u64_add_toNat_noWrap hNW)
  let hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat - (minU capDeb (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)).trans
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hr ▸ Nat.min_le_right _ _)))
  law_mono (congrArg Market.status hR) (by omega) (by omega) (by omega)
theorem mktInsStepLaw_of_frontRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct} {posPnl rPool : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      realizedPool := (Market.readBytes m1.data).realizedPool - minU posPnl rPool,
      insurance := (Market.readBytes m1.data).insurance - (posPnl - minU posPnl rPool),
      insFronted := (Market.readBytes m1.data).insFronted + (posPnl - minU posPnl rPool),
      cumFronted := (Market.readBytes m1.data).cumFronted + (posPnl - minU posPnl rPool),
      totalPosPnl := (Market.readBytes m1.data).totalPosPnl - posPnl }) (hNR : acctMktStatus m1 ≠ STATUS_RESOLVED)
    (hLe : (posPnl - minU posPnl rPool).toNat ≤ (acctMktInsurance m1).toNat) (hNW : (acctMktInsFronted m1).toNat +
    (posPnl - minU posPnl rPool).toNat < 2 ^ 64) (hCap : (acctMktInsFronted m2).toNat * BPS_DEN.toNat ≤
    ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) * (acctMktMaxFrontBps m1).toNat) : MktInsStepLaw pid sg
    m1 m2 := fun _ _ =>
  let hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat - (posPnl - minU posPnl rPool).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insurance hR)).trans
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe))
  let hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat + (posPnl - minU posPnl rPool).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)).trans (u64_add_toNat_noWrap hNW)
  let f {α} (h : acctMktStatus m2 = STATUS_RESOLVED) : α := absurd ((congrArg Market.status hR).symm.trans h) hNR
  ⟨fun h => absurd h hNR, f, Or.inr ⟨fun _ => ⟨by omega, Or.inr ⟨by omega, hCap⟩⟩, f⟩⟩
theorem core_resolveMarket_mktInsStepLaw {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (run : handleResolveMarket ACC_MEM_LO
    (serializeTx c metas signers ix p) = .ok () t) : ∃ k m1, c.accts k = some m1 ∧ acctMktStatus m1 = STATUS_WINDDOWN
    ∧ ((Market.readBytes m1.data).totalPosPnl ≠ 0 → ∃ m2, (commitTx c metas signers t).accts k = some m2 ∧
    acctMktStatus m2 = STATUS_RESOLVED ∧ acctMktInsFronted m2 = 0 ∧ acctMktInsurance m2 = acctMktInsurance m1 ∧
    MktInsStepLaw p signers m1 m2) := by
  obtain ⟨b, _, m, _, hm, _, hSt, _, _, _, _, _, hRes⟩ := handleResolveMarket_spec bounds run
  refine ⟨b.mktKey, m, hm, hSt, fun hP => ?_⟩
  obtain ⟨-, m', -, hm', -, hR⟩ := hRes hP
  exact ⟨m', hm', congrArg Market.status hR, congrArg Market.insFronted hR, congrArg Market.insurance hR, fun _ _ =>
    ⟨fun _ => congrArg Market.status hR, fun _ _ => congrArg UInt64.toNat (congrArg Market.insFronted hR),
      Or.inr ⟨fun h => absurd (congrArg Market.status hR) h,
        fun _ _ => Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) hR.symm)⟩⟩⟩
theorem coreMktInsStep_combinedInsStep {poolKey : Pubkey} {c' : Chain} {k : Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hStep : CoreMktInsStep pid signers c c') (h1 : c.accts k = some m1) (h2 : c'.accts k = some m2)
    (hL1 : isLiveMktAcct pid m1) (hL2 : isLiveMktAcct pid m2) (hAuth : acctMktInsuranceAuth m1 = poolKey)
    (hPoolNZ : poolKey ≠ Pubkey.zero) (hNoSig : poolKey ∉ signers) : CombinedInsStep pid poolKey
    (acctMktMaxFrontBps m1).toNat ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide
    (acctMktStatus m1 = STATUS_RESOLVED)) ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide
    (acctMktStatus m2 = STATUS_RESOLVED)) := .coreMktStep (hStep k m1 m2 h1 h2) hL1 hL2 hAuth hPoolNZ hNoSig rfl
end CoreMktInsLaw
/-! ### Compiled initialization -/
svm_struct InsPoolHeader where
  magic : u32 @ 0
  bump : u8 @ 4
  poolKind : u8 @ 5
  cooldownSlots : u64 @ 8
  totalShares : u64 @ 16
  percProg : pubkey @ 24
  dex : pubkey @ 56
  market : pubkey @ 88
  quoteMint : pubkey @ 120
  withdrawDelaySlots : u64 @ 152
  marketId : u64 @ 160
def InitKeySpan (base src : Ptr) : Prop := SpanValid src 32 ∧ spansDisjoint base InsPoolHeader.size src 32
def initSystemCalls (pool payer mkt sysProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (bump : UInt8)
    (delay rent balance : UInt64) (kind : UInt8) : SolanaM Unit := do
  if balance < rent then CPI.systemTransfer sysProg payer pool (rent - balance)
  systemAllocateInsPoolSigned sysProg pool InsPoolOff.size mkt.keyPtr (ix.ptr + 2) delay bump (poolTag kind)
  systemAssignInsPoolSigned sysProg pool progId mkt.keyPtr (ix.ptr + 2) delay bump (poolTag kind)
private theorem of_unit_bind {f g : SolanaM Unit} {s t : SvmState} (h : (f >>= fun _ => g) s = .ok () t) :
    ∃ u, f s = .ok () u ∧ g u = .ok () t := (bind_ok_iff ..).mp h |>.elim fun _ => id
private theorem initPool_sys {input : Ptr} {s post : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} (hParse : parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, mkt,
    dex, mint, perc, sys, ix, progId) s) (hRun : handleInitPool input s = .ok () post) : let d := pool.dataPtr
    let bump := s.readU8 (ix.ptr + 1)
    let kind := if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0
    let delay := if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0
    s.readU8 (pool + ABI.accIsSignerOffset) = 0 ∧ ∃ sm, initSystemCalls pool payer mkt sys ix progId bump delay
      (s.readU64 (ix.ptr + 10)) (s.readU64 (pool + ABI.accLamportsOffset)) kind s = .ok () sm ∧ (CPI.zeroWords d 0
      (InsPoolOff.size >>> 3) >>= fun _ => storeU32 d InsPoolOff.magic MAGIC_INS_POOL >>= fun _ => storeU8 d
      InsPoolOff.bump bump >>= fun _ => storeU8 d InsPoolOff.poolKind kind >>= fun _ => storeU64 d
      InsPoolOff.cooldownSlots (s.readU64 (ix.ptr + 2)) >>= fun _ => storeU64 d InsPoolOff.totalShares 0 >>= fun _ =>
      storeU64 d InsPoolOff.withdrawDelaySlots delay >>= fun _ => storeU64 d InsPoolOff.marketId (s.readU64 (mkt.dataPtr
      + MktOff.marketId)) >>= fun _ => pubkeyCopy (d + InsPoolOff.percolatorProg) perc.keyPtr >>= fun _ => pubkeyCopy
      (d + InsPoolOff.dex) dex.keyPtr >>= fun _ => pubkeyCopy (d + InsPoolOff.market) mkt.keyPtr >>= fun _ =>
      pubkeyCopy (d + InsPoolOff.quoteMint) mint.keyPtr >>= fun _ => log64 EVT_INS_INIT (s.readU64 (ix.ptr + 2))
      bump.toUInt64 delay 0) sm = .ok () post := by
  unfold handleInitPool at hRun
  svm_symexec hRun
  rw [hParse] at hparse
  cases hparse
  replace hRun := peel_optLoadU8 (peel_optLoad hRun)
  svm_symexec hRun
  refine ⟨by simpa using hreq_4, of_unit_bind ?_⟩
  unfold initSystemCalls
  split at hRun <;> rename_i c
  all_goals simpa only [c, ↓reduceIte, pure_bind, bind_assoc] using hRun
theorem insModule_init_pins_authorities {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} (hParse : parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, mkt,
    dex, mint, perc, sys, ix, progId) s) (hRun : handleInitPool input s = .ok () s') (hPool : SpanValid
    (AccountView.dataPtr pool) InsPoolHeader.size) (hKeys : ∀ a ∈ [perc, dex, mkt, mint], InitKeySpan
    (AccountView.dataPtr pool) (AccountView.keyPtr a)) (hSystem : ∀ sm, initSystemCalls pool payer mkt sys ix progId
    (s.readU8 (ix.ptr + 1)) (if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0) (s.readU64 (ix.ptr + 10)) (s.readU64
    (pool + ABI.accLamportsOffset)) (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0) s = .ok () sm → ∀ a ∈ [perc,
    dex, mkt, mint], readPubkey sm (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a)) : InsPoolHeader.read s'
    (AccountView.dataPtr pool) = ⟨MAGIC_INS_POOL, s.readU8 (ix.ptr + 1), (if ix.len ≥ 27 then s.readU8 (ix.ptr + 26)
    else 0), s.readU64 (ix.ptr + 2), 0, readPubkey s (AccountView.keyPtr perc), readPubkey s (AccountView.keyPtr dex),
    readPubkey s (AccountView.keyPtr mkt), readPubkey s (AccountView.keyPtr mint), if ix.len ≥ 26 then s.readU64 (ix.ptr
    + 18) else 0, s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)⟩ := by
  obtain ⟨_, sm, hSys, h⟩ := initPool_sys hParse hRun
  have keys := hSystem sm hSys
  simp only [bind_ok_iff] at h
  obtain ⟨⟨⟩, _, hz, ⟨⟩, _, w1, ⟨⟩, _, w2, ⟨⟩, _, w3, ⟨⟩, _, w4, ⟨⟩, _, w5, ⟨⟩, _, w6, ⟨⟩, filled, w7, ⟨⟩, _, hP, ⟨⟩,
    _, hD, ⟨⟩, _, hM, ⟨⟩, sW, hMi, hl⟩ := h
  simp only [storeU8_ok_iff, storeU32_ok_iff, storeU64_ok_iff, InsPoolOff.magic, InsPoolOff.bump,
    InsPoolOff.poolKind, InsPoolOff.cooldownSlots, InsPoolOff.totalShares, InsPoolOff.withdrawDelaySlots,
    InsPoolOff.marketId] at w1 w2 w3 w4 w5 w6 w7
  have fillFrame : memEqOutside filled.mem sm.mem (inSpan pool.dataPtr InsPoolHeader.size) := by
    have zero := (InsPoolHeader.zeroInit _ hPool hz).2.1
    svm_frame_close
  have record : InsPoolHeader.read filled pool.dataPtr = { InsPoolHeader.zero with
      magic := MAGIC_INS_POOL, bump := s.readU8 (ix.ptr + 1), totalShares := 0,
      poolKind := if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0, cooldownSlots := s.readU64 (ix.ptr + 2),
      withdrawDelaySlots := if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0,
      marketId := s.readU64 (mkt.dataPtr + MktOff.marketId) } := by svm_struct_update
  cases hl
  have cp {u v off} {a : AccountView} (ha : a ∈ [perc, dex, mkt, mint]) (run : pubkeyCopy (pool.dataPtr + off) a.keyPtr
      u = .ok () v) (fit : off.toNat + 32 ≤ InsPoolHeader.size.toNat) (ku : ∀ a ∈ [perc, dex, mkt, mint], readPubkey u
      a.keyPtr = readPubkey s a.keyPtr) : v = writePubkey u (pool.dataPtr + off) (readPubkey s a.keyPtr) ∧ ∀ a ∈ [perc,
      dex, mkt, mint], readPubkey v a.keyPtr = readPubkey s a.keyPtr := ⟨(ku a ha) ▸ (pubkeyCopy_ok_iff _ _ _ _
    (spansDisjoint_sub_left hPool fit (hKeys a ha).2) (hPool.field_noWrap fit).2.1 (Nat.le_of_lt (hKeys a ha).1.2)).mp
    run, fun k hk => (readPubkey_eq_of_structWrites_disj (hKeys k hk).1 hPool (by simpa only [List.mem_singleton,
    forall_eq, UInt64.reduceToNat] using fit) (spansDisjoint_symm (hKeys k hk).2) (StructMemWrites.pubkeyCopy
    (hPool.field_noWrap fit).2.1 run)).trans (ku k hk)⟩
  have ⟨wp, kp⟩ := cp (by simp) hP (by decide) fun a ha => (readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt (hKeys a
    ha).1.2) fillFrame (WireAuto.CpiBufAuto.Avoids.span (spansDisjoint_symm (hKeys a ha).2))).trans (keys a ha)
  have ⟨wd, kd⟩ := cp (by simp) hD (by decide) kp
  have ⟨wm, km⟩ := cp (by simp) hM (by decide) kd
  change InsPoolHeader.read sW _ = _
  rw [(InsPoolHeader.read_after_set_quoteMint _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr (cp (by simp) hMi (by decide)
    km).1)).1, (InsPoolHeader.read_after_set_market _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr wm)).1,
    (InsPoolHeader.read_after_set_dex _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr wd)).1,
    (InsPoolHeader.read_after_set_percProg _ _ _ _ hPool ((storePubkeyAt_ok_iff ..).mpr wp)).1, record]
theorem compiled_initPool_pool_is_seed_pda {input : Ptr} {s s' : SvmState} {pool payer mkt dex mint perc sys :
    AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} (hParse : parseStrict7 input PErr.aliasedAccounts s = .ok
    (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s) (hRun : handleInitPool input s = .ok () s') (hSpLo : 512 <
    s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hPool : inAccMem pool 88) (hMkt : inAccMem mkt 88)
    (hCd : inAccMem (ix.ptr + 2) 8)
    (hSigC : SplTokenSpecs.accCallerSigner s pool = false)
    (hTopUp : ∀ amt sm, CPI.systemTransfer sys payer pool amt s = .ok () sm →
    sm.callerProgramId = s.callerProgramId ∧ s.stackSp.toNat ≤ sm.stackSp.toNat + 200 ∧ sm.stackSp.toNat ≤
    s.stackSp.toNat ∧ readPubkey sm (AccountView.keyPtr pool) = readPubkey s (AccountView.keyPtr pool) ∧ readPubkey sm
    (AccountView.keyPtr mkt) = readPubkey s (AccountView.keyPtr mkt) ∧ sm.readU64 (ix.ptr + 2) = s.readU64 (ix.ptr + 2)
    ∧ sm.readU8 (pool + ABI.accIsSignerOffset) = s.readU8 (pool + ABI.accIsSignerOffset) ∧
    sm.callerSlotPrivileges = s.callerSlotPrivileges) :
    let kind : UInt8 := if ix.len ≥ 27 then s.readU8 (ix.ptr + 26) else 0
    let delay : UInt64 := if ix.len ≥ 26 then s.readU64 (ix.ptr + 18) else 0
    pdaDerive (u64ToLeBytes (poolTag kind) ++ pubkeyToBytes (accKey s mkt) ++ u64ToLeBytes (s.readU64 (ix.ptr + 2)) ++
      (if delay = 0 then [] else u64ToLeBytes delay) ++ [s.readU8 (ix.ptr + 1)]) s.callerProgramId =
      pubkeyToBytes (accKey s pool) := by
  obtain ⟨-, _, hSys, _⟩ := initPool_sys hParse hRun
  unfold initSystemCalls at hSys
  have hMk : inAccMem mkt.keyPtr 32 := WireAuto.CpiBufAuto.inAccMem_sub (off := ABI.accKeyOffset) hMkt (by decide)
  by_cases hc : s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10)
  · rw [ite_eq_left hc] at hSys
    obtain ⟨_, _, hT, b⟩ := (do_bind_ok_iff ..).mp hSys
    obtain ⟨_, _, hA, _⟩ := (do_bind_ok_iff ..).mp b
    obtain ⟨ecp, _, _, ePool, eMkt, eCd, eNS, ePriv⟩ := hTopUp _ _ hT
    rw [accKey, accKey, ← ecp, ← eMkt, ← eCd]
    exact (systemAllocateInsPoolSigned_pda (by omega) (by omega) hPool hMk hCd (by
      unfold SplTokenSpecs.accCallerSigner at hSigC ⊢
      rw [ePriv]
      simp only [SvmState.readU8] at eNS
      rw [eNS]
      exact hSigC) hA).trans (congrArg pubkeyToBytes ePool)
  · rw [ite_eq_right hc] at hSys
    obtain ⟨_, _, hA, _⟩ := (do_bind_ok_iff ..).mp hSys
    exact systemAllocateInsPoolSigned_pda (by omega) hSpHi hPool hMk hCd hSigC hA

/-! ### Compiled deposits and withdrawals -/
theorem insModule_deposit_fresh_receipt_requires_signer {input : Ptr} {s s' : SvmState} (hStack : StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (hRun : handleDeposit input s = .ok () s') : ∃ a : InsLiquidityAccounts,
    a.Parsed input s ∧ let r := AccountView.dataPtr a.receipt
    let m := AccountView.dataPtr a.market
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
    let cap := (s.readU16 (m + MktOff.maxFrontBps)).toNat
    s.readU8 (m + MktOff.status) = STATUS_ACTIVE ∧ fronted * 10_000 ≤ (cash + fronted) * cap ∧ (inAccMem a.receipt 88 →
      inAccMem r InsRecOff.size.toNat → s.readU32 (r + InsRecOff.magic) = 0 → AccountView.isSigner a.receipt s =
      .ok true s) :=
  let ⟨n, p, r, o, d, m, t, mi, v, tp, c, ix, pr, hp, hc, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _,
    hAct, hSg, _, _, hCap, _, _⟩ := compiled_deposit_pricing_and_cpi hStack hK hRun
  ⟨⟨n, p, r, o, d, m, t, mi, v, tp, c, ix, pr⟩, ⟨hp, hc, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hAct, hCap, hSg⟩
theorem insModule_deposit_share_mint {input : Ptr} {s s' : SvmState} (hStack : 672 < s.stackSp.toNat) (hStackHi :
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok 0 s) (hRun : handleDeposit input s = .ok ()
    s') : InsDepositSpec input s s' := let ⟨a, p, f⟩ := depositSpec_of_run hStack hStackHi hK hRun
  ⟨a, p, fun l k c => (f l k c).1⟩
def InsWithdrawSpec (input : Ptr) (s s' : SvmState) : Prop := ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
  (accOwner s a.market = accKey s a.core → MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat →
    s.readU32 (AccountView.dataPtr a.market + MktOff.magic) = MAGIC_MARKET →
    s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId) →
    InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
    s.linkedCalleeProgs = [] → CoreInsWithdrawCpiContract (accKey s a.core) s.cpiHandler →
    let p := AccountView.dataPtr a.pool
    let r := AccountView.dataPtr a.receipt
    let m := AccountView.dataPtr a.market
    let burn := (s.readU64 (a.ix.ptr + 1)).toNat
    let shares := (s.readU64 (r + InsRecOff.shares)).toNat
    let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let cd := (s.readU64 (p + InsPoolOff.cooldownSlots)).toNat
    let payout := redemptionOf burn total cash
    0 < burn ∧ burn ≤ shares ∧ shares ≤ total ∧
    (0 < cd → (s.readU64 (r + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧ payout ≤ cash ∧
    (s'.readU64 (r + InsRecOff.shares)).toNat = shares - burn ∧
    (s'.readU64 (p + InsPoolOff.totalShares)).toNat = total - burn ∧
    ∃ pay : Nat, pay ≤ payout ∧ ((s.readU64 (p + InsPoolOff.withdrawDelaySlots)).toNat = 0 → pay = payout) ∧
      (s'.readU64 (m + MktOff.insurance)).toNat = cash - pay)
theorem insModule_withdraw_share_burn {input : Ptr} {s s' : SvmState} (hStack : 888 < s.stackSp.toNat) (hStackHi :
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok 0 s) (hRun : handleWithdraw input s = .ok ()
    s') : InsWithdrawSpec input s s' :=
  let ⟨n, p, r, o, d, m, t, mi, v, tp, c, ix, pr, hp, hc, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _,
    _, _, hRef⟩ := compiled_insWithdraw_refines_insPoolStep hStack hStackHi hK hRun
  ⟨⟨n, p, r, o, d, m, t, mi, v, tp, c, ix, pr⟩, ⟨hp, hc, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun hO hL hM hId hLa hLk hCo =>
      let ⟨pw, hB, hS, hLe, _, hCd, ⟨hPL, hPE, _⟩, _, hCa, _, hTo, _, hRe, _⟩ := hRef hO hL hM hId hLa hLk hCo
      ⟨hB, hS, hLe, hCd, redemptionOf_le_nav _ _ _ (by omega) (Nat.le_trans hS hLe), hRe, hTo, pw.toNat, hPL, hPE, hCa⟩⟩
theorem insModule_close_requires_empty_receipt {input : Ptr} {s s' : SvmState} (h : handleCloseReceipt input s = .ok ()
    s') : ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr), parseStrict2 input PErr.aliasedAccounts
      s = .ok (receipt, owner, ix, prog) s ∧ AccountView.isSigner owner s = .ok true s ∧ readPubkey s
      (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧ s.readU64 (AccountView.dataPtr receipt +
      InsRecOff.shares) = 0 := let ⟨r, o, ix, pr, hp, hs, _, _, hO, hE, _⟩ := compiled_closeReceipt_auth h
  ⟨r, o, ix, pr, hp, congrArg (SvmStep.ok · s) (bne_iff_ne.mpr hs), hO, hE⟩
theorem insModule_deposit_withdraw_share_conserved {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler} {sPost : SvmState} (hb : AgaveTxBounds c metas
    signers ix) (hRun : let s := serializeTxWithCpi c metas signers ix progId cpi
      (672 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ peekPoolKind ACC_MEM_LO s = .ok 0 s ∧
        handleDeposit ACC_MEM_LO s = .ok () sPost) ∨ (888 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        peekPoolKind ACC_MEM_LO s = .ok 0 s ∧ handleWithdraw ACC_MEM_LO s = .ok () sPost)) :
    (let s := serializeTxWithCpi c metas signers ix progId cpi
    InsDepositSpec ACC_MEM_LO s sPost ∨ InsWithdrawSpec ACC_MEM_LO s sPost) ∧ (∀ k, metaIsWritable metas k = false →
    (commitTx c metas signers sPost).accts k = c.accts k) ∧ (∀ k old, c.accts k = some old → (∀ j (hj : j <
    metas.length), (metas[j]'hj).key = k → ((txAccSpecs c metas signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false →
    ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + old.data.size) x
    → sPost.mem x = (serializeTxWithCpi c metas signers ix progId cpi).mem x) → (commitTx c metas signers sPost).accts k
    = some old) :=
  ⟨hRun.elim (fun ⟨l, hi, k, r⟩ => Or.inl (insModule_deposit_share_mint l hi k r)) (fun ⟨l, hi, k, r⟩ => Or.inr
    (insModule_withdraw_share_burn l hi k r)), fun _ h => commitTx_readOnly_eq c metas signers sPost h,
    fun k old hO hF => commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k old hb hO hF⟩
/-- Direct-mode compiled late-deposit cash floor (`s.linkedCalleeProgs = []` matches every top-level
    `serializeTxWithCpi` state; callee-linked hardening is covered separately in `TypedProofBAndD`). -/
theorem insModule_compiled_late_deposit_cash_floor {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
    {finalCash finalFronted finalTotal : Nat} {resolved : Bool} (hp : a.Parsed input s) (hStack : 672 < s.stackSp.toNat)
    (hStackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok 0 s) (hRun : handleDeposit input
    s = .ok () s') (hLayout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
    a.tokenProgram a.core) (hLink : s.linkedCalleeProgs = [])
    (hCore : CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler) :
    let p := AccountView.dataPtr a.pool
    let m := AccountView.dataPtr a.market
    let amount := (s.readU64 (a.ix.ptr + 1)).toNat
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
    let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
    let cap := (s.readU16 (m + MktOff.maxFrontBps)).toNat
    let mint := sharesOf amount total (cash + fronted)
    0 < total → cap ≤ 10_000 → CombinedInsTrace (accKey s a.core) (accKey s a.pool) cap ((s'.readU64 (m +
      MktOff.insurance)).toNat, (s'.readU64 (m + MktOff.insFronted)).toNat, (s'.readU64 (p +
      InsPoolOff.totalShares)).toNat, false) (finalCash, finalFronted, finalTotal, resolved) → 0 < mint ∧ 0 <
      finalTotal ∧ (mint * (cash + fronted) * (10_000 - cap)) / (10_000 * total) ≤
      redemptionOf mint finalTotal finalCash := by
  intro p m amount cash fronted total cap mint hTotal hBps hTail
  obtain ⟨_, hb, facts⟩ := insModule_deposit_share_mint hStack hStackHi hK hRun
  cases hp.unique hb
  obtain ⟨hMint, _, hPT, hPC, hPF⟩ := facts hLayout hLink hCore
  change 0 < insDepositMintNat total (cash + fronted) amount at hMint
  change (s'.readU64 (p + InsPoolOff.totalShares)).toNat = (if total = 0 then cash + fronted + amount else total +
    insDepositMintNat total (cash + fronted) amount) at hPT
  simp only [insDepositMintNat, Nat.ne_of_gt hTotal, ite_false] at hMint hPT
  have hNav : cash + fronted ≠ 0 := fun h0 => by simp [h0] at hMint
  simp only [hNav, ite_false] at hMint hPT
  rw [hPC, hPF, hPT] at hTail
  obtain ⟨_, hb', _, hCap, _⟩ := insModule_deposit_fresh_receipt_requires_signer ⟨by omega, hStackHi⟩ hK hRun
  cases hp.unique hb'
  have res := insModule_late_depositor_unconditional_cash_floor (amount := amount) hBps hCap hTotal
    (Nat.pos_of_ne_zero hNav) ((InsPoolTrace.single (.deposit cash fronted total amount false
    (Nat.pos_of_ne_zero hNav))).trans (combinedInsTrace_refines_insPoolTrace hTail nofun))
  exact ⟨hMint, res.1, res.2.2.1⟩

/-- Serialized top-level corollary: `serializeTxWithCpi` discharges `linkedCalleeProgs = []` and stack
    bounds automatically, leaving no direct-mode premise on the caller. -/
theorem insModule_compiled_late_deposit_cash_floor_serialized
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {cpi : VerifyCpiHandler} {s' : SvmState} {a : InsLiquidityAccounts}
    {finalCash finalFronted finalTotal : Nat} {resolved : Bool}
    (hp : a.Parsed ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi))
    (hK : peekPoolKind ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok 0 (serializeTxWithCpi c metas signers ix progId cpi))
    (hRun : handleDeposit ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok () s')
    (hLayout : InsDepositLayoutOk (serializeTxWithCpi c metas signers ix progId cpi) a.pool a.receipt a.owner
      a.dex a.market a.token a.mint a.vault a.tokenProgram a.core)
    (hCore : CoreInsDepositCpiContract (accKey (serializeTxWithCpi c metas signers ix progId cpi) a.core) cpi) :
    let s := serializeTxWithCpi c metas signers ix progId cpi
    let p := AccountView.dataPtr a.pool
    let m := AccountView.dataPtr a.market
    let amount := (s.readU64 (a.ix.ptr + 1)).toNat
    let cash := (s.readU64 (m + MktOff.insurance)).toNat
    let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
    let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
    let cap := (s.readU16 (m + MktOff.maxFrontBps)).toNat
    let mint := sharesOf amount total (cash + fronted)
    0 < total → cap ≤ 10_000 → CombinedInsTrace (accKey s a.core) (accKey s a.pool) cap ((s'.readU64 (m +
      MktOff.insurance)).toNat, (s'.readU64 (m + MktOff.insFronted)).toNat, (s'.readU64 (p +
      InsPoolOff.totalShares)).toNat, false) (finalCash, finalFronted, finalTotal, resolved) → 0 < mint ∧ 0 <
      finalTotal ∧ (mint * (cash + fronted) * (10_000 - cap)) / (10_000 * total) ≤
      redemptionOf mint finalTotal finalCash :=
  insModule_compiled_late_deposit_cash_floor hp (show 672 < STACK_MEM_HI.toNat by decide)
    (Nat.le_refl _) hK hRun hLayout rfl hCore

/-! ### Directed rounding and solvency -/
theorem compiled_floor_rounding {a b d q : UInt64} {s s' : SvmState} (hStack : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64 a b d s = .ok q s') : q.toNat * d.toNat ≤ a.toNat * b.toNat ∧ a.toNat * b.toNat <
    (q.toNat + 1) * d.toNat ∧ (a.toNat * b.toNat % d.toNat ≠ 0 → q.toNat * d.toNat < a.toNat * b.toNat) :=
  let ⟨hd, hq, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hStack h
  let ⟨hL, hU⟩ := floorMulDiv_exact_sandwich a.toNat b.toNat d.toNat hd
  ⟨hq ▸ hL, hq ▸ hU, fun hR => hq ▸ Nat.lt_of_le_of_ne hL fun he => hR (by rw [← he, Nat.mul_mod_left])⟩
theorem compiled_ceil_rounding {a b d q : UInt64} {s s' : SvmState} (hStack : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : a.toNat * b.toNat ≤ q.toNat * d.toNat ∧ q.toNat * d.toNat <
    a.toNat * b.toNat + d.toNat ∧ (a.toNat * b.toNat % d.toNat ≠ 0 → a.toNat * b.toNat < q.toNat * d.toNat) :=
  let ⟨hd, hq, _, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hStack h
  let ⟨hL, hU⟩ := ceilMulDiv_exact_sandwich a.toNat b.toNat d.toNat hd
  ⟨hq ▸ hL, hq ▸ hU, fun hR => hq ▸ Nat.lt_of_le_of_ne hL fun he => hR (by rw [he, Nat.mul_mod_left])⟩
theorem compiled_margin_rounds_up {eff mark bps q : UInt64} {s s' : SvmState} (hStack : StackRoom s 16)
    (h : Core.Kernels.computeMarginReq eff mark bps s = .ok q s') : eff.toNat * mark.toNat * bps.toNat ≤ q.toNat *
    (POS_SCALE.toNat * BPS_DEN.toNat) := by
  rw [(computeMarginReq_spec hStack h).1]
  unfold marginReqNat
  split
  · next hz => simp [hz]
  · exact ceilMulDiv_chained_ge _ _ _ _ _ (by decide) (by decide)
theorem compiled_loss_rounding {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hStack : StackRoom s 8)
    (h : Core.Kernels.mulDiv64CeilSat a b d s = .ok q s') : q.toNat = min (2 ^ 64 - 1) (ceilMulDiv a.toNat b.toNat
    d.toNat) ∧ (ceilMulDiv a.toNat b.toNat d.toNat ≤ 2 ^ 64 - 1 → a.toNat * b.toNat ≤ q.toNat * d.toNat) :=
  ⟨(mulDiv64CeilSat_spec hd hStack h).1, fun hFit => ((mulDiv64CeilSat_spec hd hStack h).1 ▸
    Nat.min_eq_right hFit) ▸ ceilMulDiv_mul_ge _ _ _ hd⟩
theorem compiled_gain_rounding {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hStack : StackRoom s 8)
    (h : Core.Kernels.mulDiv64Sat a b d s = .ok q s') : q.toNat = min (2 ^ 64 - 1) (floorMulDiv a.toNat b.toNat d.toNat)
    ∧ q.toNat * d.toNat ≤ a.toNat * b.toNat :=
  ⟨(mulDiv64Sat_spec hd hStack h).1, (mulDiv64Sat_spec hd hStack h).1 ▸ Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.min_le_right _ _)) (floorMulDiv_mul_le _ _ _ hd)⟩
theorem compiled_resolved_claim_le_realized_pool {input : Ptr} {s s' : SvmState}
    (h : Core.TradeAndLiqOps.handleClaimResolved input s = .ok () s') : ∃ (dex market portfolio : AccountView)
    (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed checked beforePay beforeZero afterZero afterFree : SvmState)
    (i pay : UInt64), Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack input s = .ok (dex, market, portfolio, slice,
    pid) parsed ∧ i.toNat < 8 ∧ (Market.read checked (AccountView.dataPtr market)).status = STATUS_RESOLVED ∧
    (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr portfolio) i).side = SIDE_FLAT ∧
    (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr portfolio) i).rawBasis = 0 ∧ (8 ≤ checked.stackSp.toNat
    → pay.toNat = TypedTradeAndLiqSpecs.resolvedPayout (Market.read checked (AccountView.dataPtr market))
    (TypedTradeAndLiqSpecs.legAt checked (AccountView.dataPtr portfolio) i)) ∧ pay.toNat ≤ (Market.read beforePay
    (AccountView.dataPtr market)).realizedPool.toNat ∧ Leg.set_posPnl (Core.Kernels.legPtrAt (AccountView.dataPtr
    portfolio) i) 0 beforeZero = .ok () afterZero ∧ Core.Kernels.freeLegIfEmpty (AccountView.dataPtr portfolio) i
    afterZero = .ok () afterFree ∧ Core.Kernels.sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr
    market) afterFree = .ok () s' :=
  let ⟨dex, mkt, pfl, sl, pid, pa, ch, i, hU, hI, hR, hS, hB, p, bp, bz, az, af, hFl, hBd, hSt, hFr, hD⟩ :=
    TypedTradeAndLiqSpecs.handleClaimResolved_spec h
  ⟨dex, mkt, pfl, sl, pid, pa, ch, bp, bz, az, af, i, p, hU, hI, hR, hS, hB, hFl, hBd, hSt, hFr, hD.1⟩
theorem rounded_losses_cover_gains (winners losers : List Nat) (winRate lossRate scale : Nat) (hScale : 0 < scale)
    (hCover : winners.sum * winRate ≤ losers.sum * lossRate) : (winners.map (fun shares => mulDivNat shares winRate
      scale)).sum ≤ (losers.map (fun shares => mulDivCeilNat shares lossRate scale)).sum :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (sum_mulDivNat_le winners winRate scale) (Nat.le_trans hCover
    (sum_le_mulDivCeilNat losers lossRate scale hScale))) hScale
theorem rounded_oracle_payments_zero_sum (scale oiWin oiLose rawWin rawLose delta : Nat) (hScale : 0 < scale)
    (hOi : oiWin ≤ oiLose) (hLose : 0 < rawLose) : let winRate := payStepWinDelta scale ADL_ONE.toNat oiWin rawWin delta
    let lossRate := payStepLoseDelta scale oiLose rawLose delta
    ∀ winners losers : List Nat, winners.sum ≤ rawWin → rawLose ≤ losers.sum → (winners.map (fun b => mulDivNat b
      winRate (POS_SCALE.toNat * scale))).sum ≤ (losers.map (fun b => mulDivCeilNat b lossRate (POS_SCALE.toNat *
      scale))).sum := (payStep_asymmetric_zero_sum scale ADL_ONE.toNat POS_SCALE.toNat oiWin oiLose rawWin rawLose delta
      hScale (by decide) (by decide) hOi hLose).2.2
theorem rounded_payouts_le_realized_pool (claims : List Nat) (realizedPool total : Nat) (ht : 0 < total)
    (hClaims : claims.sum ≤ total) : (claims.map (fun claim => mulDivNat claim realizedPool total)).sum ≤
      realizedPool := redemptionOf_sum_le_nav claims total realizedPool ht hClaims
theorem rounded_transfer_preserves_vault_bound (C I R F B V debit credit : Nat) (hSolvent : C + I + R + F + B ≤ V)
    (hDebit : debit ≤ C) (hCredit : credit ≤ debit) : (C - debit) + I + (R + credit) + F + B ≤ V := by omega
theorem compiled_loss_preserves_vault_bound {d m p lp : Ptr} {s s' : SvmState} {pnl loss : UInt64}
    {allowBankrupt : Bool} {ret : UInt64 × UInt64} (hFrame : Frame d m p lp) (hRun : Core.Kernels.settleFirewallLoss
    d m p lp pnl loss allowBankrupt s = .ok ret s') (hSolvent : bucketSum (Dex.read s d) ≤ (Dex.read
    s d).vaultBalance.toNat) : bucketSum (Dex.read s' d) ≤ (Dex.read s' d).vaultBalance.toNat :=
  let ⟨_, _, _, _, _, _, _, _, ctx, _, _, _, hV, _, _, hBuckets, _⟩ := settleFirewallLoss_spec hFrame pnl loss
    allowBankrupt s s' ret rfl rfl rfl rfl hRun
  ctx.rd ▸ hBuckets ▸ hV ▸ hSolvent
section
open Core.VaultOps TypedVaultSpecs in
theorem core_withdrawBuffer_mktInsStepLaw {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState} (h : handleWithdrawBuffer
    ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    CoreMktInsStep pid signers c (commitTx c metas signers post) ∧
    CoreMktTouched pid c (commitTx c metas signers post) fun m1 m2 => acctMktInsurance m2 = acctMktInsurance m1 ∧
    acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 ∧ 0 <
    (byteArrayReadU64 ix 1).toNat ∧ (Market.readBytes m2.data).buffer.toNat + (byteArrayReadU64 ix 1).toNat =
    (Market.readBytes m1.data).buffer.toNat :=
  let ⟨b, _, _, _, _, hPos, hLe, _, _, Pre, P⟩ := handleWithdrawBuffer_gen hB hPol hNe22 h
  let hRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
  law_inst hNe22 Pre P (fun _ => rfl) (fun _ hR => ⟨congrArg Market.insurance hR, congrArg Market.insFronted hR,
    congrArg Market.status hR, UInt64.lt_iff_toNat_lt.mp hPos, u64SubEq (congrArg Market.buffer hR) (hRd ▸ hLe)⟩)
    fun _ _ q => law_keep q.2.2.1 q.2.1 (Nat.le_of_eq (congrArg _ q.1.symm))
end
end Percolator.Verify.TypedModuleMathAndIns
