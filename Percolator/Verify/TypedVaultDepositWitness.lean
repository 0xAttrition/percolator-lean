import Percolator.Verify.TypedVaultDepositNavPost

/-!
A standalone serialized open-vault fixture. The account image is a sparse balanced tree of
64-bit words, including the unaligned instruction and Pyth fields. Absent words are zero.
The thirteen nonduplicate slots have data lengths
304, 152, 0, 165, 136, 976, 82, 165, 0, 0, 464, 1856, 133.
-/

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultDepositNavPost
open LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto

namespace Percolator.Verify.TypedVaultDepositWitness

private inductive FixtureWords where
  | empty
  | branch (off : Nat) (value : UInt64) (lo hi : FixtureWords)

private def readFixture : FixtureWords → Nat → UInt64
  | .empty, _ => 0
  | .branch off value lo hi, addr =>
    if addr < off then readFixture lo addr
    else if addr = off then value
    else readFixture hi addr

private def fixtureMem (words : FixtureWords) (addr : UInt64) : UInt8 :=
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else
    let rel := addr.toNat - ACC_MEM_LO.toNat
    u64Byte (readFixture words (rel / 8)) (rel % 8)

private def words : FixtureWords :=
  (.branch 7971 7
    (.branch 3942 12178014311288245306
      (.branch 1341 152
        (.branch 17 5
          (.branch 10 1
            (.branch 2 1
              (.branch 1 65791
                (.branch 0 13 .empty .empty)
                .empty)
              (.branch 6 200 .empty .empty))
            (.branch 12 1414288976
              (.branch 11 304 .empty .empty)
              (.branch 13 201 .empty .empty)))
          (.branch 1331 65791
            (.branch 33 202
              (.branch 31 1000
                (.branch 21 6 .empty .empty)
                .empty)
              (.branch 46 1000 .empty .empty))
            (.branch 1336 200
              (.branch 1332 2 .empty .empty)
              (.branch 1340 1 .empty .empty))))
        (.branch 2642 511
          (.branch 1352 100
            (.branch 1347 3
              (.branch 1343 1
                (.branch 1342 1380734544 .empty .empty)
                .empty)
              (.branch 1351 1000 .empty .empty))
            (.branch 1358 1000
              (.branch 1355 100 .empty .empty)
              (.branch 1360 100 .empty .empty)))
          (.branch 3935 4
            (.branch 2651 1
              (.branch 2643 3 .empty .empty)
              (.branch 3934 65791 .empty .empty))
            (.branch 3940 12428223917890587609
              (.branch 3939 10637895772709248262 .empty .empty)
              (.branch 3941 10463932726783620124 .empty .empty)))))
      (.branch 6556 65791
        (.branch 5252 201
          (.branch 3953 1000
            (.branch 3945 7
              (.branch 3944 165
                (.branch 3943 1 .empty .empty)
                .empty)
              (.branch 3949 3 .empty .empty))
            (.branch 5247 65791
              (.branch 3958 4294967296 .empty .empty)
              (.branch 5248 5 .empty .empty)))
          (.branch 5259 7
            (.branch 5257 136
              (.branch 5256 1 .empty .empty)
              (.branch 5258 1480934480 .empty .empty))
            (.branch 5269 1000
              (.branch 5263 8 .empty .empty)
              (.branch 5270 1000 .empty .empty))))
        (.branch 6581 10
          (.branch 6567 5625366096
            (.branch 6565 1
              (.branch 6561 201
                (.branch 6557 6 .empty .empty)
                .empty)
              (.branch 6566 976 .empty .empty))
            (.branch 6578 1000
              (.branch 6570 5 .empty .empty)
              (.branch 6580 1 .empty .empty)))
          (.branch 6592 4611686018427387904
            (.branch 6587 9
              (.branch 6585 16777473 .empty .empty)
              (.branch 6591 1000000 .empty .empty))
            (.branch 6596 100
              (.branch 6595 1 .empty .empty)
              (.branch 7970 255 .empty .empty))))))
    (.branch 13181 1347701581
      (.branch 9288 8
        (.branch 9274 8
          (.branch 7979 1
            (.branch 7977 10463932726783620124
              (.branch 7976 12428223917890587609
                (.branch 7975 10637895772709248262 .empty .empty)
                .empty)
              (.branch 7978 12178014311288245306 .empty .empty))
            (.branch 7986 1099511627776
              (.branch 7980 82 .empty .empty)
              (.branch 9273 65791 .empty .empty)))
          (.branch 9281 12178014311288245306
            (.branch 9279 12428223917890587609
              (.branch 9278 10637895772709248262 .empty .empty)
              (.branch 9280 10463932726783620124 .empty .empty))
            (.branch 9283 165
              (.branch 9282 1 .empty .empty)
              (.branch 9284 7 .empty .empty))))
        (.branch 11878 255
          (.branch 10588 12428223917890587609
            (.branch 10586 255
              (.branch 9297 4294967296
                (.branch 9292 1000 .empty .empty)
                .empty)
              (.branch 10587 10637895772709248262 .empty .empty))
            (.branch 10590 12178014311288245306
              (.branch 10589 10463932726783620124 .empty .empty)
              (.branch 10595 1 .empty .empty)))
          (.branch 13171 9
            (.branch 11887 1
              (.branch 11879 201 .empty .empty)
              (.branch 13170 255 .empty .empty))
            (.branch 13179 1
              (.branch 13175 201 .empty .empty)
              (.branch 13180 464 .empty .empty)))))
      (.branch 14579 257
        (.branch 14525 202
          (.branch 13209 1000000
            (.branch 13192 100
              (.branch 13191 1000000
                (.branch 13183 5 .empty .empty)
                .empty)
              (.branch 13207 1000000 .empty .empty))
            (.branch 14520 255
              (.branch 13213 4611686018427387904 .empty .empty)
              (.branch 14521 10 .empty .empty)))
          (.branch 14541 6
            (.branch 14530 1856
              (.branch 14529 1 .empty .empty)
              (.branch 14531 1413829197 .empty .empty))
            (.branch 14552 256
              (.branch 14545 5 .empty .empty)
              (.branch 14565 201 .empty .empty))))
        (.branch 16055 14840625886530892066
          (.branch 16045 11
            (.branch 14592 12
              (.branch 14588 203
                (.branch 14584 11 .empty .empty)
                .empty)
              (.branch 16044 255 .empty .empty))
            (.branch 16053 1
              (.branch 16049 203 .empty .empty)
              (.branch 16054 133 .empty .empty)))
          (.branch 16070 109951162777600
            (.branch 16064 256000000
              (.branch 16060 3073 .empty .empty)
              (.branch 16066 1099511626240 .empty .empty))
            (.branch 17354 256002
              (.branch 17353 9 .empty .empty)
              (.branch 17355 51200 .empty .empty)))))))

private def percKey : Pubkey := ⟨201, 0, 0, 0⟩

private def slots : List (Ptr × (Bool × Bool)) :=
  [(17179869264, (false, true)),
   (17179879904, (false, true)),
   (17179890392, (true, false)),
   (17179900728, (false, true)),
   (17179911232, (false, true)),
   (17179921704, (false, true)),
   (17179933016, (false, false)),
   (17179943440, (false, true)),
   (17179953944, (false, false)),
   (17179964280, (false, false)),
   (17179974616, (false, false)),
   (17179985416, (false, false)),
   (17179997608, (false, false))]

private def s0 : SvmState :=
  { mem := fixtureMem words
    slot := 100
    callerProgramId := pubkeyToBytes ⟨200, 0, 0, 0⟩
    callerSlotPrivileges := pinCpiCallerSlots fun p => slots.lookup p
    cpiHandler := calleeLinkedCpiHandler percKey (calleeEntryOfProgram Core.dispatch) defaultCpiHandler
    linkedCalleeProgs := [pubkeyToBytes percKey] }

private def vault : AccountView := 17179869192

private def receipt : AccountView := 17179879832

private def depositor : AccountView := 17179890320

private def token : AccountView := 17179900656

private def dex : AccountView := 17179911160

private def vaultPfl : AccountView := 17179921632

private def mint : AccountView := 17179932944

private def dexVault : AccountView := 17179943368

private def tokProg : AccountView := 17179953872

private def perc : AccountView := 17179964208

private def mkt : AccountView := 17179974544

private def amm : AccountView := 17179985344

private def feed : AccountView := 17179997536


private instance : DecidableEq LeanSVM.ByteSlice := by
  intro a b
  exact decidable_of_iff (a.ptr = b.ptr ∧ a.len = b.len) (by
    cases a
    cases b
    simp only [LeanSVM.ByteSlice.mk.injEq])

private def stepState {α : Type} : SvmStep α → SvmState
  | .ok _ s => s
  | .err _ s => s

private def stepHas {α : Type} [DecidableEq α] (v : α) : SvmStep α → Bool
  | .ok a _ => decide (a = v)
  | .err _ _ => false

private theorem step_checked {α : Type} [DecidableEq α] {v : α} {r : SvmStep α}
    (h : stepHas v r = true) : r = .ok v (stepState r) := by
  cases r with
  | ok a s =>
    have eq : a = v := of_decide_eq_true h
    cases eq
    rfl
  | err e s => contradiction

private theorem pure_checked {α : Type} [DecidableEq α] {v : α} {m : SolanaM α} {s : SvmState}
    (pureM : PureM m) (h : stepHas v (m s) = true) : m s = .ok v s := by
  have run := step_checked h
  rw [pureM.eq_state run] at run
  exact run

private def ready := stepState
  (depositReceiptBranch vault receipt depositor (s0.readU32 (receipt.dataPtr + PvRecOff.magic)) s0)

private def clock := stepState (PercolatorVault.getClockSlot ready)

private def counted := stepState (pvDepositMktCount vault.dataPtr vaultPfl 13 clock)

private def pre := stepState (Percolator.Verify.TypedVaultAmmRewards.pvNavCtx 1 perc counted)

private def mCtx : Ptr := pre.stackSp

private def navOut := stepState (loadFreshPvNav vault.dataPtr vaultPfl perc mCtx 100 1 pre)

private def aligned := stepState (pvCheckDepositSpotAligned vault.dataPtr vaultPfl perc mCtx false navOut)

private def sPre := stepState (Math.mulDiv64 1000 1000 1000 aligned)

private def sPost := stepState
  (pvApplyDepositReceipt receipt.dataPtr vault.dataPtr true 100 1000 1000 2000 sPre)

private def pricing : DepositPricingTrace ACC_MEM_LO s0 where
  n := 13
  vault := vault
  ix := ⟨17180008016, 9⟩
  progId := 17180008025
  receipt := receipt
  pfl := vaultPfl
  perc := perc
  depositor := depositor
  token := token
  dex := dex
  mint := mint
  dexVault := dexVault
  tokProg := tokProg
  mCtx := mCtx
  nMkts := 1
  slot := 100
  nav := 1000
  ready := ready
  clock := clock
  counted := counted
  pre := pre
  navOut := navOut
  aligned := aligned
  parse := by
    apply pure_checked (PureM.parseIxOnly _)
    decide +kernel
  cursor := by
    apply step_checked
    decide +kernel
  cursor1 := by
    apply step_checked
    decide +kernel
  cursor2 := by
    apply step_checked
    decide +kernel
  cursor3 := by
    apply step_checked
    decide +kernel
  cursor4 := by
    apply step_checked
    decide +kernel
  cursor5 := by
    apply step_checked
    decide +kernel
  cursor6 := by
    apply step_checked
    decide +kernel
  cursor7 := by
    apply step_checked
    decide +kernel
  cursor8 := by
    apply step_checked
    decide +kernel
  receiptRun := by
    apply step_checked
    decide +kernel
  clockRun := by
    apply step_checked
    decide +kernel
  countRun := by
    apply step_checked
    decide +kernel
  contextRun := by
    apply step_checked
    decide +kernel
  navRun := by
    apply step_checked
    decide +kernel
  spotRun := by
    apply step_checked
    decide +kernel

private theorem readLayout : DepositReadLayout s0 vault receipt vaultPfl := by
  constructor
  all_goals try simp only [SpanValid, spansDisjoint]
  all_goals decide +kernel

private theorem mintRun : Math.mulDiv64 1000 1000 1000 aligned = .ok 1000 sPre := by
  apply step_checked
  decide +kernel

private theorem receiptRun :
    pvApplyDepositReceipt receipt.dataPtr vault.dataPtr true 100 1000 1000 2000 sPre =
      .ok () sPost := by
  apply step_checked
  decide +kernel

private theorem marketFresh :
    Percolator.Verify.TypedVaultWithdrawFull.LegMarketFresh mkt
      (vaultPfl.dataPtr + PflOff.headerSize) perc.keyPtr 100 1 s0 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _
    exact ⟨by decide +kernel, by decide +kernel⟩
  · intro _
    exact Or.inr (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem scanInputs : NavScanInputs s0 vault.dataPtr vaultPfl perc [mkt] 100 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold WireAuto.CpiBufAuto.inAccMem
    decide +kernel
  · unfold WireAuto.CpiBufAuto.inAccMem
    decide +kernel
  · intro a ha
    have eq : a = mkt := List.mem_singleton.mp ha
    subst a
    unfold WireAuto.CpiBufAuto.inAccMem
    decide +kernel
  · intro a ha
    have eq : a = mkt := List.mem_singleton.mp ha
    subst a
    unfold WireAuto.CpiBufAuto.inAccMem
    decide +kernel
  · decide
  · intro a ha
    have eq : a = mkt := List.mem_singleton.mp ha
    subst a
    decide +kernel
  · intro j hj active side
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      have toNat_cases : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
          j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
      rcases toNat_cases with h | h | h | h | h | h | h | h
      all_goals first
        | exact Or.inl (UInt64.toNat_inj.mp h)
        | exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
        | exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · decide +kernel
      · decide +kernel
      · exact ⟨mkt, List.mem_singleton_self _, by decide +kernel⟩
      · intro m hm _
        have eq : m = mkt := List.mem_singleton.mp hm
        subst m
        exact marketFresh
    all_goals contradiction
  · decide +kernel

/-- A concrete pricing prefix reaches live spot alignment and mints exactly 1000 shares.
The unconditional final NAV theorem instantiation remains required for issue #108.
-/
theorem open_vault_deposit_pricing_witness :
    ∃ T : DepositPricingTrace ACC_MEM_LO s0,
      T.vault = vault ∧ T.pfl = vaultPfl ∧ T.perc = perc ∧ T.nMkts = 1 ∧ T.nav = 1000 ∧
      NavScanInputs s0 vault.dataPtr vaultPfl perc [mkt] 100 ∧
      DepositReadLayout s0 vault receipt vaultPfl ∧
      Math.mulDiv64 1000 1000 1000 T.aligned = .ok 1000 sPre ∧
      pvApplyDepositReceipt receipt.dataPtr vault.dataPtr true 100 1000 1000 2000 sPre =
        .ok () sPost := by
  exact ⟨pricing, rfl, rfl, rfl, rfl, rfl, scanInputs, readLayout, mintRun, receiptRun⟩

/-- The fixture has positive open margin and the intended pre-deposit supply and capital. -/
theorem open_vault_initial_words :
    s0.readU64 (vaultPfl.dataPtr + PflOff.totalIm) = 1 ∧
    s0.readU64 (vaultPfl.dataPtr + PflOff.capital) = 1000 ∧
    s0.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by
  decide +kernel

/-- The actual trailing market list supports fresh NAV replay from an empty stack. -/
theorem open_vault_fresh_nav :
    (match evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 with
    | .ok nav _ => decide (nav = (1000, 1000))
    | .err _ _ => false) = true := by
  decide +kernel

/-- Fresh NAV replay on the serialized initial state returns the intended symmetric NAV. -/
theorem open_vault_fresh_nav_run :
    ∃ before, evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 = .ok (1000, 1000) before := by
  have checked := open_vault_fresh_nav
  generalize run : evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 = result at checked
  cases result with
  | ok nav before =>
    have value : nav = (1000, 1000) := of_decide_eq_true checked
    subst nav
    exact ⟨before, rfl⟩
  | err code before => contradiction

private theorem prefixFrame : SymExec.SymFrame
    (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨
      inSpan (vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (vault.dataPtr + PvOff.totalDeposited) 8 x) s0 sPost := by
  exact before_transfer_frame pricing readLayout (by decide) (by decide +kernel) mintRun receiptRun

private theorem postHigh (p : Ptr) (above : 17179890320 ≤ p.toNat) : sPost.mem p = s0.mem p := by
  apply prefixFrame.mem
  rintro (low | rec | sh | dep)
  · change p.toNat < 8589938688 at low
    omega
  · change 17179879920 ≤ p.toNat ∧ p.toNat < 17179880072 at rec
    omega
  · change 17179869432 ≤ p.toNat ∧ p.toNat < 17179869440 at sh
    omega
  · change 17179869552 ≤ p.toNat ∧ p.toNat < 17179869560 at dep
    omega

private theorem postWord (p : Ptr) (above : 17179890320 ≤ p.toNat) (endp : p.toNat + 8 < 2 ^ 64) :
    sPost.readU64 p = s0.readU64 p := by
  have region : RegionAgreement s0 sPost p 8 :=
    ⟨⟨Nat.le_trans (by decide) above, endp⟩,
      fun x hx => postHigh x (Nat.le_trans above hx.1)⟩
  simpa only [UInt64.add_zero] using region.readU64 (off := 0) (by decide)

private theorem len_dex : sPost.readU64 (dex + ABI.accDataLenOffset) = 136 := by
  rw [postWord _ (by decide) (by decide)]
  decide +kernel
private theorem len_vaultPfl : sPost.readU64 (vaultPfl + ABI.accDataLenOffset) = 976 := by
  rw [postWord _ (by decide) (by decide)]
  decide +kernel
private theorem len_depositor : sPost.readU64 (depositor + ABI.accDataLenOffset) = 0 := by
  rw [postWord _ (by decide) (by decide)]
  decide +kernel
private theorem len_token : sPost.readU64 (token + ABI.accDataLenOffset) = 165 := by
  rw [postWord _ (by decide) (by decide)]
  decide +kernel
private theorem len_mint : sPost.readU64 (mint + ABI.accDataLenOffset) = 82 := by
  rw [postWord _ (by decide) (by decide)]
  decide +kernel
private theorem len_dexVault : sPost.readU64 (dexVault + ABI.accDataLenOffset) = 165 := by
  rw [postWord _ (by decide) (by decide)]
  decide +kernel
private theorem len_tokProg : sPost.readU64 (tokProg + ABI.accDataLenOffset) = 0 := by
  rw [postWord _ (by decide) (by decide)]
  decide +kernel
private theorem supplyLayout : DepositSupplyLayout sPost vault.dataPtr
    [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] := by
  constructor
  · unfold MathSpecs.StackRoom
    decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold WireAuto.CpiBufAuto.inAccMem
      decide +kernel
  · unfold WireAuto.CpiBufAuto.inAccMem
    decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [len_dex]
      decide +kernel
    · rw [len_vaultPfl]
      decide +kernel
    · rw [len_depositor]
      decide +kernel
    · rw [len_token]
      decide +kernel
    · rw [len_mint]
      decide +kernel
    · rw [len_dexVault]
      decide +kernel
    · rw [len_tokProg]
      decide +kernel
  · intro x hx foot
    obtain ⟨a, ha, lo, hi⟩ := foot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change 17179869432 ≤ x.toNat ∧ x.toNat < 17179869440 at hx
      have lower := hx.1
      first
      | have bound : 17179911160 ≤ x.toNat := lo
        omega
      | have bound : 17179921632 ≤ x.toNat := lo
        omega
      | have bound : 17179890320 ≤ x.toNat := lo
        omega
      | have bound : 17179900656 ≤ x.toNat := lo
        omega
      | have bound : 17179932944 ≤ x.toNat := lo
        omega
      | have bound : 17179943368 ≤ x.toNat := lo
        omega
      | have bound : 17179953872 ≤ x.toNat := lo
        omega
private theorem navGeometry : DepositNavGeometry pricing sPost [mkt] := by
  constructor
  · unfold SpanValid
    decide +kernel
  · unfold SpanValid
    decide +kernel
  · intro x hx hr
    change inSpan receipt.dataPtr PvRecOff.size x at hr
    change inSpan vaultPfl.dataPtr PflOff.size x ∨ inSpan vaultPfl 88 x ∨
      NavExternalByte vault.dataPtr vaultPfl perc [mkt] x at hx
    simp only [NavExternalByte, List.mem_singleton, exists_eq_left] at hx
    dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, receipt,
      AccountView.dataPtr, AccountView.keyPtr, PflOff.size, PvOff.vaultPortfolio, MktOff.size,
      PvRecOff.size, ABI.accDataOffset, ABI.accKeyOffset] at hx hr
    omega
  · intro x hx hv
    change inSpan vaultPfl.dataPtr PflOff.size x ∨ inSpan vaultPfl 88 x ∨
      NavExternalByte vault.dataPtr vaultPfl perc [mkt] x at hx
    change inSpan (vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (vault.dataPtr + PvOff.totalDeposited) 8 x at hv
    simp only [NavExternalByte, List.mem_singleton, exists_eq_left] at hx
    dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt,
      AccountView.dataPtr, AccountView.keyPtr, PflOff.size, PvOff.vaultPortfolio, MktOff.size,
      PvOff.totalShares, PvOff.totalDeposited, ABI.accDataOffset, ABI.accKeyOffset] at hx hv
    omega
  · intro x hx foot
    change NavExternalByte vault.dataPtr vaultPfl perc [mkt] x at hx
    obtain ⟨a, ha, lo, hi⟩ := foot
    simp only [pricing] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [NavExternalByte, List.mem_singleton, exists_eq_left] at hx
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [len_dex] at hi
      dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, dex, depositor, token, mint,
        dexVault, tokProg, AccountView.dataPtr, AccountView.keyPtr, PvOff.vaultPortfolio,
        MktOff.size, MAX_PERMITTED_DATA_INCREASE, ABI.accDataOffset, ABI.accKeyOffset] at hx lo hi
      omega
    · rw [len_vaultPfl] at hi
      dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, dex, depositor, token, mint,
        dexVault, tokProg, AccountView.dataPtr, AccountView.keyPtr, PvOff.vaultPortfolio,
        MktOff.size, MAX_PERMITTED_DATA_INCREASE, ABI.accDataOffset, ABI.accKeyOffset] at hx lo hi
      omega
    · rw [len_depositor] at hi
      dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, dex, depositor, token, mint,
        dexVault, tokProg, AccountView.dataPtr, AccountView.keyPtr, PvOff.vaultPortfolio,
        MktOff.size, MAX_PERMITTED_DATA_INCREASE, ABI.accDataOffset, ABI.accKeyOffset] at hx lo hi
      omega
    · rw [len_token] at hi
      dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, dex, depositor, token, mint,
        dexVault, tokProg, AccountView.dataPtr, AccountView.keyPtr, PvOff.vaultPortfolio,
        MktOff.size, MAX_PERMITTED_DATA_INCREASE, ABI.accDataOffset, ABI.accKeyOffset] at hx lo hi
      omega
    · rw [len_mint] at hi
      dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, dex, depositor, token, mint,
        dexVault, tokProg, AccountView.dataPtr, AccountView.keyPtr, PvOff.vaultPortfolio,
        MktOff.size, MAX_PERMITTED_DATA_INCREASE, ABI.accDataOffset, ABI.accKeyOffset] at hx lo hi
      omega
    · rw [len_dexVault] at hi
      dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, dex, depositor, token, mint,
        dexVault, tokProg, AccountView.dataPtr, AccountView.keyPtr, PvOff.vaultPortfolio,
        MktOff.size, MAX_PERMITTED_DATA_INCREASE, ABI.accDataOffset, ABI.accKeyOffset] at hx lo hi
      omega
    · rw [len_tokProg] at hi
      dsimp [inSpan, inSpanNat, vaultPfl, vault, perc, mkt, dex, depositor, token, mint,
        dexVault, tokProg, AccountView.dataPtr, AccountView.keyPtr, PvOff.vaultPortfolio,
        MktOff.size, MAX_PERMITTED_DATA_INCREASE, ABI.accDataOffset, ABI.accKeyOffset] at hx lo hi
      omega

private def stageDeposit : SolanaM Unit := do
  let accs ← stackAlloc 56
  storeU64 accs 0 dex
  storeU64 accs 8 vaultPfl
  storeU64 accs 16 depositor
  storeU64 accs 24 token
  storeU64 accs 32 mint
  storeU64 accs 40 dexVault
  storeU64 accs 48 tokProg
  let buf ← stackAlloc 1208
  storeU8 (buf + 1120) 0 IxOp.depositCollateral
  storeU64 (buf + 1120) 1 1000
  writeMetasList (buf + 40)
    (depositEntries dex vaultPfl depositor token mint dexVault tokProg)
  writeInfosList (buf + 280) [dex, vaultPfl, depositor, token, mint, dexVault, tokProg]
  LeanSVM.CPI.writeInstruction buf perc.keyPtr (buf + 40) 7 (buf + 1120) 9

private def staged := stepState (stageDeposit sPost)

private theorem stageRun : stageDeposit sPost = .ok () staged := by
  apply step_checked
  decide +kernel

private theorem metasFrame {es : List MetaEntry} {p : Ptr} {s t : SvmState}
    (nw : p.toNat + 16 * es.length < 2 ^ 64)
    (run : writeMetasList p es s = .ok () t) :
    SymFrame (inSpanNat p (16 * es.length)) s t ∧ MathSpecs.StackStep s t 0 := by
  obtain ⟨sp, _, _, _, slot, _, mem⟩ := writeMetasList_ok_spec es p s t nw run
  exact ⟨⟨fun x hx => mem x (fun h => hx (Or.inr h)),
    Nat.le_of_eq (congrArg UInt64.toNat sp), slot⟩, (by
      unfold MathSpecs.StackStep
      rw [sp]
      omega)⟩

private theorem infosFrame {vs : List AccountView} {p : Ptr} {s t : SvmState}
    (nw : p.toNat + 56 * vs.length ≤ ACC_MEM_LO.toNat)
    (views : ∀ a ∈ vs, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (run : writeInfosList p vs s = .ok () t) :
    SymFrame (inSpanNat p (56 * vs.length)) s t ∧ MathSpecs.StackStep s t 0 := by
  obtain ⟨sp, _, _, _, slot, _, mem⟩ := writeInfosList_ok_spec vs p s t nw views run
  exact ⟨⟨fun x hx => mem x (fun h => hx (Or.inr h)),
    Nat.le_of_eq (congrArg UInt64.toNat sp), slot⟩, (by
      unfold MathSpecs.StackStep
      rw [sp]
      omega)⟩

private theorem stageFrame {s t : SvmState} (room : MathSpecs.StackRoom s 1264)
    (run : stageDeposit s = .ok () t) :
    SymFrame (fun _ => False) s t := by
  have hroom := room.1
  have hi := room.2
  change s.stackSp.toNat ≤ 12884901888 at hi
  unfold stageDeposit at run
  have views : ∀ a ∈ [dex, vaultPfl, depositor, token, mint, dexVault, tokProg],
      ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  svm_symexec run using [metasFrame, infosFrame, LeanSVM.CPI.writeInstruction]
  all_goals try exact views
  all_goals try
    have tableSp : s₈.stackSp = accs := by
      simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    rw [tableSp] at halloc_1
    simp only [depositEntries, List.length_cons, List.length_nil, UInt64.toNat_add,
      ACC_MEM_LO, UInt64.reduceToNat]
    omega
  have tableSp : s₈.stackSp = accs := by
    simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  rw [tableSp] at halloc_1
  apply hframe.weaken_below
  intro x
  simp only [or_imp]
  iterate 20 all_goals try apply And.intro
  all_goals intro hx
  all_goals
    apply Or.inl
    try dsimp [WSpan, inSpanNat, depositEntries] at hx
    try simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx
    have xBound := x.toNat_lt
    have accBound := accs.toNat_lt
    have bufBound := buf.toNat_lt
    omega

private theorem stagedHigh (p : Ptr) (above : 17179890320 ≤ p.toNat) : staged.mem p = s0.mem p := by
  apply (prefixFrame.trans_false_right (stageFrame (by
    unfold MathSpecs.StackRoom
    decide +kernel) stageRun)).mem
  rintro (low | rec | sh | dep)
  · change p.toNat < 8589938688 at low
    omega
  · change 17179879920 ≤ p.toNat ∧ p.toNat < 17179880072 at rec
    omega
  · change 17179869432 ≤ p.toNat ∧ p.toNat < 17179869440 at sh
    omega
  · change 17179869552 ≤ p.toNat ∧ p.toNat < 17179869560 at dep
    omega

private def call : CpiCallArgs := ⟨staged.stackSp, staged.stackSp + 280, 7, 0, 0⟩

private def invocation := call.inv staged

deriving instance DecidableEq for CpiAccountInfo, CpiAccountMeta
private def infos : List CpiAccountInfo :=
  [⟨8589937600, 17179911168, 17179911232, 136, 17179911248, 17179911200, false, true⟩,
   ⟨8589937656, 17179921640, 17179921704, 976, 17179921720, 17179921672, false, true⟩,
   ⟨8589937712, 17179890328, 17179890392, 0, 17179890408, 17179890360, true, false⟩,
   ⟨8589937768, 17179900664, 17179900728, 165, 17179900744, 17179900696, false, true⟩,
   ⟨8589937824, 17179932952, 17179933016, 82, 17179933032, 17179932984, false, false⟩,
   ⟨8589937880, 17179943376, 17179943440, 165, 17179943456, 17179943408, false, true⟩,
   ⟨8589937936, 17179953880, 17179953944, 0, 17179953960, 17179953912, false, false⟩]
private def inv : CpiInvocation :=
  { progKeyPtr := 17179964216
    metasPtr := 8589937360
    metasLen := 7
    dataPtr := 8589938440
    dataLen := 9
    infos := infos
    seedsPtr := 0
    seedsLen := 0
    callerProgramId := staged.callerProgramId
    txDataAllocated := staged.txDataAllocated
    callerSlotPrivileges := staged.callerSlotPrivileges }
private theorem invEq : invocation = inv := by
  unfold invocation CpiCallArgs.inv decodeCpiInvocation inv
  rw [CpiInvocation.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  all_goals decide +kernel
private theorem metasEq : decodeCpiMetas staged.mem inv.metasPtr inv.metasLen.toNat =
    expectedCpiMetasList (depositEntries dex vaultPfl depositor token mint dexVault tokProg) := by
  decide +kernel
private theorem resolveEq : resolveCpiInfos staged.mem inv = some infos := by
  decide +kernel
private theorem marshalBound : cpiCalleeMarshalBoundsBool staged.mem inv = true := by
  unfold cpiCalleeMarshalBoundsBool
  rw [resolveEq]
  decide +kernel

private def cSpecs : List SerializedAccSpec :=
  [{ key := ⟨5, 0, 0, 0⟩, owner := percKey, lamports := 1, dataLen := 136, isWritable := 1 },
   { key := ⟨6, 0, 0, 0⟩, owner := percKey, lamports := 1, dataLen := 976, isWritable := 1 },
   { key := ⟨3, 0, 0, 0⟩, lamports := 1, isSigner := 1 },
   { key := ⟨4, 0, 0, 0⟩, owner := splTokenProgId, lamports := 1, dataLen := 165, isWritable := 1 },
   { key := ⟨7, 0, 0, 0⟩, owner := splTokenProgId, lamports := 1, dataLen := 82 },
   { key := ⟨8, 0, 0, 0⟩, owner := splTokenProgId, lamports := 1, dataLen := 165, isWritable := 1 },
   { key := splTokenProgId, lamports := 1 }]
private theorem specsEq : cpiCalleeAccSpecs staged.mem inv = cSpecs := by
  unfold cpiCalleeAccSpecs
  rw [resolveEq]
  decide +kernel

private def calMem : Ptr → UInt8 :=
  let pairs := infos.zip cSpecs
  let totalAccs := totalAccsBytes cSpecs
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then u64Byte 7 r
      else if r < 8 + totalAccs then readCpiAccsMem staged.mem (r - 8) pairs
      else if r < 8 + totalAccs + 8 then u64Byte 9 (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + 9 then
        staged.mem (8589938440 + UInt64.ofNat (r - (8 + totalAccs + 8)))
      else if r < 8 + totalAccs + 8 + 9 + 32 then
        pubkeyByte percKey (r - (8 + totalAccs + 8 + 9))
      else 0
private theorem calMemEq : marshalCpiCalleeMem percKey staged.mem inv = calMem := by
  unfold marshalCpiCalleeMem
  rw [resolveEq, specsEq]
  simp only [Option.getD_some, inv, calMem]
  rfl

private def actualCallee : SvmState :=
  { mem := calMem
    stackSp := STACK_MEM_HI
    callerProgramId := pubkeyToBytes percKey
    txDataAllocated := staged.txDataAllocated
    cpiBaselineMem := some calMem
    cpiBaselineSlots := cpiBaselineSlotsOf cSpecs
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((List.range cSpecs.length).find? fun i =>
        p == accPtr ACC_MEM_LO cSpecs i + ABI.accLamportsOffset).bind fun i =>
          match cSpecs[i]? with
          | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
          | none => none }

private theorem marshalRun : marshalCpiCalleeState percKey staged.mem inv = some actualCallee := by
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [marshalBound]
  simp only [↓reduceIte, specsEq, calMemEq]
  unfold actualCallee
  simp only [inv]
  rfl


private def wireMem (p : Ptr) : UInt8 :=
  if 17179890320 ≤ p.toNat then s0.mem p else staged.mem p

private theorem stageWire : staged.mem = wireMem := by
  funext p
  unfold wireMem
  split
  · rename_i above
    exact stagedHigh p above
  · rfl

private def fastMem : Ptr → UInt8 :=
  let pairs := infos.zip cSpecs
  let totalAccs := totalAccsBytes cSpecs
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then u64Byte 7 r
      else if r < 8 + totalAccs then readCpiAccsMem wireMem (r - 8) pairs
      else if r < 8 + totalAccs + 8 then u64Byte 9 (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + 9 then
        wireMem (8589938440 + UInt64.ofNat (r - (8 + totalAccs + 8)))
      else if r < 8 + totalAccs + 8 + 9 + 32 then
        pubkeyByte percKey (r - (8 + totalAccs + 8 + 9))
      else 0
private theorem memEq : calMem = fastMem := by
  unfold calMem fastMem
  rw [stageWire]

private def fastCallee : SvmState :=
  { actualCallee with mem := fastMem, cpiBaselineMem := some fastMem }

private theorem actualEq : actualCallee = fastCallee := by
  unfold fastCallee actualCallee
  rw [← memEq]

private theorem marshalFast : marshalCpiCalleeState percKey staged.mem inv = some fastCallee := by
  rw [← actualEq]
  exact marshalRun

local instance : DecidableEq (AccountView × LeanSVM.ByteSlice × Ptr) := inferInstance
local instance : DecidableEq (AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr) :=
  inferInstance

private def cdex : AccountView := 17179869192
private def cpfl : AccountView := 17179879664
private def cowner : AccountView := 17179890976
private def ctoken : AccountView := 17179901312
private def cmint : AccountView := 17179911816
private def cvault : AccountView := 17179922240
private def ctp : AccountView := 17179932744
private def cix : LeanSVM.ByteSlice := ⟨17179943088, 9⟩
private def cpid : Ptr := 17179943097

private theorem unpackPure : PureM (Core.VaultOps.VaultTransferAccs.unpack ACC_MEM_LO) := by
  unfold Core.VaultOps.VaultTransferAccs.unpack
  exact SvmPeel.PureOp.pureM

private def coreInputs : CoreDepositInputs fastCallee where
  dex := cdex
  pfl := cpfl
  owner := cowner
  token := ctoken
  mint := cmint
  vault := cvault
  tokProg := ctp
  ix := cix
  pid := cpid
  n := 7
  first := cdex
  parseIx := by
    apply pure_checked (PureM.parseIxOnly _)
    decide +kernel
  opcode := by decide +kernel
  unpack := by
    apply pure_checked unpackPure
    decide +kernel
  room := by
    unfold MathSpecs.StackRoom
    decide +kernel
  transfer := by
    constructor
    all_goals decide +kernel
  tokenDisj := by
    intro _
    unfold spansDisjoint
    decide +kernel
  valid := by
    unfold SpanValid
    decide +kernel
  dexValid := by
    unfold SpanValid
    decide +kernel
  disj := by
    unfold spansDisjoint
    decide +kernel
  above := by decide +kernel
  avoid := by
    intro x hx dirty
    dsimp [AgaveAuto.transferWrites, SplTokenSpecs.SplTransferFootprintGen,
      inSpan, inSpanNat, cpfl, ctoken, cvault, AccountView.dataPtr, ABI.accDataOffset,
      PflOff.size, ABI.accLamportsOffset] at hx dirty
    rcases dirty with low | other
    · change x.toNat < 17179869184 at low
      omega
    · omega
private theorem rangeSelf (m : Ptr → UInt8) (p : Ptr) (n : Nat) :
    memEqRangeBool m m p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [memEqRangeBool, beq_self_eq_true, ih, Bool.and_self]

private theorem ti_handler : fastCallee.cpiHandler = defaultCpiHandler := by
  rfl

private theorem ti_budget : fastCallee.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  decide +kernel

private theorem ti_tokenSpan : WireAuto.CpiBufAuto.inAccMem ctp 88 := by
  unfold WireAuto.CpiBufAuto.inAccMem
  decide +kernel

private theorem ti_sourceSpan : WireAuto.CpiBufAuto.inAccMem ctoken 253 := by
  unfold WireAuto.CpiBufAuto.inAccMem
  decide +kernel

private theorem ti_mintSpan : WireAuto.CpiBufAuto.inAccMem cmint 170 := by
  unfold WireAuto.CpiBufAuto.inAccMem
  decide +kernel

private theorem ti_destSpan : WireAuto.CpiBufAuto.inAccMem cvault 253 := by
  unfold WireAuto.CpiBufAuto.inAccMem
  decide +kernel

private theorem ti_authoritySpan : WireAuto.CpiBufAuto.inAccMem cowner 88 := by
  unfold WireAuto.CpiBufAuto.inAccMem
  decide +kernel

private theorem ti_tokenKey : accKey fastCallee ctp = splTokenProgId := by
  decide +kernel

private theorem ti_sourceOwner : accOwner fastCallee ctoken = splTokenProgId := by
  decide +kernel

private theorem ti_mintOwner : accOwner fastCallee cmint = splTokenProgId := by
  decide +kernel

private theorem ti_destOwner : accOwner fastCallee cvault = splTokenProgId := by
  decide +kernel

private theorem ti_sourceSize : fastCallee.readU64 (ctoken + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem ti_mintSize : fastCallee.readU64 (cmint + ABI.accDataLenOffset) = 82 := by
  decide +kernel

private theorem ti_destSize : fastCallee.readU64 (cvault + ABI.accDataLenOffset) = 165 := by
  decide +kernel

private theorem ti_sourceWritable : SplTokenSpecs.accCallerWritable fastCallee ctoken = true := by
  decide +kernel

private theorem ti_destWritable : SplTokenSpecs.accCallerWritable fastCallee cvault = true := by
  decide +kernel

private theorem ti_mintInitialized : fastCallee.mem (cmint.dataPtr + 45) = 1 := by
  decide +kernel

private theorem ti_mintDecimals : fastCallee.mem (cmint.dataPtr + 44) = (0 : UInt8) := by
  decide +kernel

private theorem ti_sourceInitialized : fastCallee.mem (ctoken.dataPtr + 108) = 1 := by
  decide +kernel

private theorem ti_destInitialized : fastCallee.mem (cvault.dataPtr + 108) = 1 := by
  decide +kernel

private theorem srcMintWord0 : fastCallee.readU64 ctoken.dataPtr = 7 := by
  decide +kernel

private theorem srcMintWord8 : fastCallee.readU64 (ctoken.dataPtr + 8) = 0 := by
  decide +kernel

private theorem srcMintWord16 : fastCallee.readU64 (ctoken.dataPtr + 16) = 0 := by
  decide +kernel

private theorem srcMintWord24 : fastCallee.readU64 (ctoken.dataPtr + 24) = 0 := by
  decide +kernel

private theorem srcMintKey : readPubkey fastCallee ctoken.dataPtr = ⟨7, 0, 0, 0⟩ := by
  unfold readPubkey
  rw [srcMintWord0, srcMintWord8, srcMintWord16, srcMintWord24]

private theorem dstMintWord0 : fastCallee.readU64 cvault.dataPtr = 7 := by
  decide +kernel

private theorem dstMintWord8 : fastCallee.readU64 (cvault.dataPtr + 8) = 0 := by
  decide +kernel

private theorem dstMintWord16 : fastCallee.readU64 (cvault.dataPtr + 16) = 0 := by
  decide +kernel

private theorem dstMintWord24 : fastCallee.readU64 (cvault.dataPtr + 24) = 0 := by
  decide +kernel

private theorem dstMintKey : readPubkey fastCallee cvault.dataPtr = ⟨7, 0, 0, 0⟩ := by
  unfold readPubkey
  rw [dstMintWord0, dstMintWord8, dstMintWord16, dstMintWord24]

private theorem srcOwnerWord0 : fastCallee.readU64 (ctoken.dataPtr + 32) = 3 := by
  decide +kernel

private theorem srcOwnerWord8 : fastCallee.readU64 ((ctoken.dataPtr + 32) + 8) = 0 := by
  decide +kernel

private theorem srcOwnerWord16 : fastCallee.readU64 ((ctoken.dataPtr + 32) + 16) = 0 := by
  decide +kernel

private theorem srcOwnerWord24 : fastCallee.readU64 ((ctoken.dataPtr + 32) + 24) = 0 := by
  decide +kernel

private theorem srcOwnerKey : readPubkey fastCallee (ctoken.dataPtr + 32) = ⟨3, 0, 0, 0⟩ := by
  unfold readPubkey
  rw [srcOwnerWord0, srcOwnerWord8, srcOwnerWord16, srcOwnerWord24]

private theorem mintKey : accKey fastCallee cmint = ⟨7, 0, 0, 0⟩ := by decide +kernel

private theorem ownerKey : accKey fastCallee cowner = ⟨3, 0, 0, 0⟩ := by decide +kernel

private theorem ti_sourceMint : readPubkey fastCallee ctoken.dataPtr = accKey fastCallee cmint := by
  exact srcMintKey.trans mintKey.symm

private theorem ti_destMint : readPubkey fastCallee cvault.dataPtr = accKey fastCallee cmint := by
  exact dstMintKey.trans mintKey.symm

private theorem ti_sourceNonNative : fastCallee.readU32 (ctoken.dataPtr + 109) = 0 := by
  decide +kernel

private theorem ti_destNonNative : fastCallee.readU32 (cvault.dataPtr + 109) = 0 := by
  decide +kernel

private theorem ti_sourceAuthority : readPubkey fastCallee (ctoken.dataPtr + 32) = accKey fastCallee cowner := by
  exact srcOwnerKey.trans ownerKey.symm

private theorem ti_noMatchingDelegate : fastCallee.readU32 (ctoken.dataPtr + 72) ≠ 1 ∨
    readPubkey fastCallee (ctoken.dataPtr + 76) ≠ accKey fastCallee cowner := by
  decide +kernel

private theorem ti_distinct : accKey fastCallee ctoken ≠ accKey fastCallee cvault := by
  decide +kernel

private theorem ti_canonical : ∀ a ∈ [ctoken, cmint, cvault, cowner], ∀ b ∈ [ctoken, cmint, cvault, cowner],
    accKey fastCallee a = accKey fastCallee b → a = b := by
  intro a ha b hb eq
  exact nodup_map_keyOf_inj (accKey fastCallee) [ctoken, cmint, cvault, cowner] a b
    (by decide +kernel) ha hb eq

private theorem ti_balanceDisjoint : spansDisjoint (ctoken.dataPtr + 64) 8 (cvault.dataPtr + 64) 8 := by
  unfold spansDisjoint
  decide +kernel

private theorem ti_srcDstDisjoint : spansDisjoint ctoken 253 cvault 253 := by
  unfold spansDisjoint
  decide +kernel

private theorem ti_debit : (1000 : UInt64).toNat ≤ (splBalance fastCallee ctoken).toNat := by
  decide +kernel

private theorem ti_credit : (splBalance fastCallee cvault).toNat + (1000 : UInt64).toNat < 2 ^ 64 := by
  decide +kernel

private theorem ti_baseline : fastCallee.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (fastCallee.cpiBaselineMem.getD fastCallee.mem) fastCallee.mem fastCallee.callerProgramId
      fastCallee.cpiBaselineSlots = true ∧
    ∀ slot ∈ fastCallee.cpiBaselineSlots, STACK_MEM_HI.toNat ≤ slot.1.toNat ∧
      slot.1.toNat + 88 + (memReadU64 (fastCallee.cpiBaselineMem.getD fastCallee.mem) (slot.1 + 80)).toNat < 2 ^ 64
          := by
  intro _
  constructor
  · change cpiDirectDiffValid fastCallee.mem fastCallee.mem
      (pubkeyToBytes percKey) (cpiBaselineSlotsOf cSpecs) = true
    simp only [cpiDirectDiffValid, rangeSelf, beq_self_eq_true]
    decide +kernel
  · intro slot hs
    change slot ∈ cpiBaselineSlotsOf cSpecs at hs
    change slot ∈ [(17179869192, true), (17179879664, true), (17179890976, false),
      (17179901312, true), (17179911816, false), (17179922240, true), (17179932744, false)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem ti_directMode : ¬ fastCallee.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId) := by
  decide +kernel

private theorem ti_callerSlots : ∀ a ∈ [ctoken, cmint, cvault, cowner], CallerAccount fastCallee a := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals
    unfold CallerAccount
    decide +kernel

private theorem transferInputs : LeanSVM.Verify.ConstructiveAuto.TransferInputs
    fastCallee ctp ctoken cmint cvault cowner 1000 0 := by
  exact ⟨ti_handler, ti_budget, ti_tokenSpan, ti_sourceSpan, ti_mintSpan, ti_destSpan, ti_authoritySpan, ti_tokenKey,
      ti_sourceOwner, ti_mintOwner, ti_destOwner, ti_sourceSize, ti_mintSize, ti_destSize, ti_sourceWritable,
      ti_destWritable, ti_mintInitialized, ti_mintDecimals, ti_sourceInitialized, ti_destInitialized, ti_sourceMint,
      ti_destMint, ti_sourceNonNative, ti_destNonNative, ti_sourceAuthority, ti_noMatchingDelegate, ti_distinct,
      ti_canonical, ti_balanceDisjoint, ti_srcDstDisjoint, ti_debit, ti_credit, ti_baseline, ti_directMode,
      ti_callerSlots⟩

private theorem amountWord : fastCallee.readU64 (cix.ptr + 1) = 1000 := by
  decide +kernel

private theorem decimalWord : fastCallee.readU8 (cdex.dataPtr + Dex.decimalsOff) = 0 := by
  decide +kernel

private theorem coreSuccess : CoreCollateralSuccessInputs coreInputs := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply pure_checked
      (show PureM (checkOwnedMagic cdex cpid Dex.size MAGIC_DEX PErr.invalidMagic) from by
        unfold checkOwnedMagic
        exact SvmPeel.PureOp.pureM)
    decide +kernel
  · apply pure_checked
      (show PureM (checkOwnedMagic cpfl cpid
        (PortfolioHeader.size + MAX_LEGS * Leg.size) MAGIC_PORTFOLIO PErr.invalidMagic) from by
        unfold checkOwnedMagic
        exact SvmPeel.PureOp.pureM)
    decide +kernel
  · apply pure_checked SvmPeel.PureOp.pureM
    decide +kernel
  · apply pure_checked (show PureM
      (Core.Kernels.checkDexVaultAndMint cdex.dataPtr cmint cvault ctp) from by
        unfold Core.Kernels.checkDexVaultAndMint Core.Kernels.checkTokenProg
        repeat first | exact SvmPeel.PureOp.pureM | apply PureM.bind | intro)
    decide +kernel
  · decide +kernel
  · apply pure_checked SvmPeel.PureOp.pureM
    decide +kernel
  · change LeanSVM.Verify.ConstructiveAuto.TransferInputs fastCallee ctp ctoken cmint cvault cowner
      (fastCallee.readU64 (cix.ptr + 1)) (fastCallee.readU8 (cdex.dataPtr + Dex.decimalsOff))
    rw [amountWord, decimalWord]
    exact transferInputs
  · unfold MathSpecs.StackRoom
    decide +kernel
  · decide +kernel
  · intro x hx dirty
    dsimp [coreInputs, cdex, ctoken, cvault, AccountView.dataPtr, ABI.accDataOffset,
      WireAuto.CpiBufAuto.Avoids, LeanSVM.Verify.ConstructiveAuto.transferBalanceWrites,
      inSpan, inSpanNat, Dex.size] at hx dirty
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The fixture's marshaled opcode-6 invocation executes the real Core collateral handler. -/
theorem open_vault_core_deposit_exists :
    ∃ ct, Core.dispatch ACC_MEM_LO fastCallee = .ok () ct := by
  exact handleDepositCollateral_exists coreInputs coreSuccess

/-- The real staged invocation marshals and constructively executes Core opcode 6. -/
theorem open_vault_core_cpi_exists :
    ∃ cs ct,
      marshalCpiCalleeState percKey staged.mem (call.inv staged) = some cs ∧
      Core.dispatch ACC_MEM_LO cs = .ok () ct := by
  obtain ⟨ct, run⟩ := open_vault_core_deposit_exists
  refine ⟨fastCallee, ct, ?_, run⟩
  change marshalCpiCalleeState percKey staged.mem invocation = some fastCallee
  rw [invEq]
  exact marshalFast


open LeanSVM.Verify.SymExec LeanSVM.Verify.ConstructiveAuto
open Lean Elab Tactic Meta


private def cA (k : Nat) : AccountView := accPtr ACC_MEM_LO cSpecs k

private def coreWords : List Ptr := [cdex.dataPtr + Dex.vaultBalanceOff,
  cdex.dataPtr + Dex.totalCapitalOff, cpfl.dataPtr + PflOff.capital]
private def allWords : List Ptr := [ctoken.dataPtr + 64, cvault.dataPtr + 64] ++ coreWords

private def coreWrite (x : Ptr) : Prop := ∃ q ∈ coreWords, inSpan q 8 x
private def allWrite (x : Ptr) : Prop := ∃ q ∈ allWords, inSpan q 8 x

private def coreOff (p l : Ptr) : Bool :=
  coreWords.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)
private def allOff (p l : Ptr) : Bool :=
  allWords.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)

private theorem coreAvoid {p l : Ptr} (h : coreOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ coreWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'

private theorem allAvoid {p l : Ptr} (h : allOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ allWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'

private theorem keep_all {u : SvmState} (hK : MemStackOr fastCallee u allWrite) {p : Ptr} (sv : SpanValid p 8)
    (h : allOff p 8 = true) : u.readU64 p = fastCallee.readU64 p := hK.readU64_disjoint sv (allAvoid h)

private theorem invoke_baseline {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first
    | split at run
    | contradiction
  all_goals cases run
  all_goals simp_all
private theorem transfer_baseline {t : SvmState}
    (run : CPI.tokenTransferChecked (cA 6) (cA 3) (cA 4) (cA 5) (cA 2) 1000
      0 fastCallee = .ok () t) :
    t.cpiBaselineMem = some t.mem ∧ t.cpiBaselineSlots = fastCallee.cpiBaselineSlots := by
  have hDef : CPI.tokenTransferChecked (cA 6) (cA 3) (cA 4) (cA 5) (cA 2) 1000
      0 fastCallee =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (cA 3)
        storeU64 accs4 8 (cA 4)
        storeU64 accs4 16 (cA 5)
        storeU64 accs4 24 (cA 2)
        SplTokenSpecs.mirrorExecTransferChecked (cA 6) accs4 1000
          0 0) fastCallee := rfl
  rw [hDef] at run
  unfold SplTokenSpecs.mirrorExecTransferChecked at run
  svm_symexec +split run
  obtain ⟨hBase, hSlots⟩ := invoke_baseline hcpi
  have metaFields {p a : Ptr} {w sg : UInt8} {s u : SvmState}
      (h : CPI.writeMeta p a w sg s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have info {p a : Ptr} {s u : SvmState} (h : CPI.writeAccountInfo p a s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have ix {p pk mp nm dp dl : Ptr} {s u : SvmState}
      (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have m0 := metaFields hwriteMeta
  have m1 := metaFields hwriteMeta_1
  have m2 := metaFields hwriteMeta_2
  have m3 := metaFields hwriteMeta_3
  have i0 := info hwriteAccountInfo
  have i1 := info hwriteAccountInfo_1
  have i2 := info hwriteAccountInfo_2
  have i3 := info hwriteAccountInfo_3
  have i4 := ix hwriteInstruction
  have base : s₁₈.cpiBaselineMem = fastCallee.cpiBaselineMem := by
    rw [i4.1, i3.1, i2.1, i1.1, i0.1, m3.1, m2.1, m1.1, m0.1]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  have slots : s₁₈.cpiBaselineSlots = fastCallee.cpiBaselineSlots := by
    rw [i4.2, i3.2, i2.2, i1.2, i0.2, m3.2, m2.2, m1.2, m0.2]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  exact ⟨by simpa only [base, show fastCallee.cpiBaselineMem.isSome = true from rfl, ite_true] using hBase,
    hSlots.trans slots⟩
private theorem range_same (m n : UInt64 → UInt8) (p : Ptr) (len : Nat)
    (bound : p.toNat + len < 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + len → m x = n x) :
    memEqRangeBool m n p len = true := by
  induction len generalizing p with
  | zero => rfl
  | succ k ih =>
    have hp : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by
      have one : (1 : UInt64).toNat = 1 := rfl
      omega)
    have head := same p (Nat.le_refl _) (by omega)
    have tail := ih (p + 1) (by omega) (fun x lo hi => same x (by omega) (by omega))
    simp only [memEqRangeBool, head, beq_self_eq_true, tail, Bool.and_self]
-- The remaining direct writes touch only writable accounts owned by Percolator.
private theorem coreDiff {s t : SvmState} (hs : MemStackOr fastCallee s allWrite)
    (ht : MemStackOr s t coreWrite) :
    cpiDirectDiffValid s.mem t.mem (pubkeyToBytes percKey) fastCallee.cpiBaselineSlots = true := by
  have len (k : Fin 7) : s.readU64 (cA k.1 + 80) = cSpecs[k.1].dataLen := by
    have spans : ∀ k : Fin 7, SpanValid (cA k.1 + 80) 8 := by
      unfold SpanValid
      decide
    have off : ∀ k : Fin 7, allOff (cA k.1 + 80) 8 = true := by decide
    have initial : ∀ k : Fin 7, fastCallee.readU64 (cA k.1 + 80) = cSpecs[k.1].dataLen := by decide
    exact (keep_all hs (spans k) (off k)).trans (initial k)
  have owner (k : Fin 7) : memReadBytes s.mem (cA k.1 + 40) 32 = pubkeyToBytes cSpecs[k.1].owner := by
    have spans : ∀ k : Fin 7, SpanValid (cA k.1 + 40) 32 := by
      unfold SpanValid
      decide
    have off : ∀ k : Fin 7, allOff (cA k.1 + 40) 32 = true := by decide
    have initial : ∀ k : Fin 7, readPubkey fastCallee (cA k.1 + 40) = cSpecs[k.1].owner := by decide
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes ((hs.readPubkey_disjoint (spans k) (allAvoid (off k))).trans (initial k))
  have word (k : Fin 7) (off : Fin 2) :
      t.readU64 (cA k.1 + (if off.1 = 0 then 72 else 80)) =
        s.readU64 (cA k.1 + (if off.1 = 0 then 72 else 80)) := by
    have spans : ∀ k : Fin 7, ∀ off : Fin 2,
        SpanValid (cA k.1 + (if off.1 = 0 then 72 else 80)) 8 := by
      unfold SpanValid
      decide
    have away : ∀ k : Fin 7, ∀ off : Fin 2,
        coreOff (cA k.1 + (if off.1 = 0 then 72 else 80)) 8 = true := by decide
    exact ht.readU64_disjoint (spans k off) (coreAvoid (away k off))
  have ownSame (k : Fin 7) : memEqRangeBool s.mem t.mem (cA k.1 + 40) 32 = true := by
    have spans : ∀ k : Fin 7, SpanValid (cA k.1 + 40) 32 := by
      unfold SpanValid
      decide
    have away : ∀ k : Fin 7, coreOff (cA k.1 + 40) 32 = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (coreAvoid (away k)) x ⟨lo, hi⟩
  have dataSame (k : Fin 7) (hk : 2 ≤ k.1) :
      memEqRangeBool s.mem t.mem (cA k.1 + 88) cSpecs[k.1].dataLen.toNat = true := by
    have spans : ∀ k : Fin 7, SpanValid (cA k.1 + 88) cSpecs[k.1].dataLen := by
      unfold SpanValid
      decide
    have away : ∀ k : Fin 7, 2 ≤ k.1 →
        coreOff (cA k.1 + 88) cSpecs[k.1].dataLen = true := by decide
    exact range_same _ _ _ _ (spans k).2 fun x lo hi =>
      ht.accMemUnchanged (spans k) (coreAvoid (away k hk)) x ⟨lo, hi⟩
  unfold cpiDirectDiffValid
  rw [show fastCallee.cpiBaselineSlots = (List.finRange 7).map
    (fun k : Fin 7 => (cA k.1, cSpecs[k.1].isWritable != 0)) from rfl, List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
  rintro _ k rfl
  dsimp only
  have lam := word k 0
  have size := word k 1
  change t.readU64 (cA k.1 + 72) = s.readU64 (cA k.1 + 72) at lam
  change t.readU64 (cA k.1 + 80) = s.readU64 (cA k.1 + 80) at size
  simp only [memReadU64_eq_readU64, lam, size, len k, owner k, ownSame k]
  have cases : k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1 := by omega
  rcases cases with h | h | h
  · have hk : k = ⟨0, by decide⟩ := Fin.ext h
    subst k
    rw [show (cSpecs[0].isWritable != 0) = true from rfl,
      show (pubkeyToBytes cSpecs[0].owner == pubkeyToBytes percKey) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · have hk : k = ⟨1, by decide⟩ := Fin.ext h
    subst k
    rw [show (cSpecs[1].isWritable != 0) = true from rfl,
      show (pubkeyToBytes cSpecs[1].owner == pubkeyToBytes percKey) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · rw [dataSame k h]
    simp only [beq_self_eq_true, Bool.and_self, UInt64.le_refl]
    split
    · rfl
    · split
      · rfl
      · have bound : ∀ k : Fin 7, cSpecs[k.1].dataLen ≤
            cSpecs[k.1].dataLen + MAX_PERMITTED_DATA_INCREASE := by decide
        simpa only [decide_eq_true_eq] using bound k


private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem account0 : cA 0 = cdex := by decide +kernel
private theorem account1 : cA 1 = cpfl := by decide +kernel
private theorem account2 : cA 2 = cowner := by decide +kernel
private theorem account3 : cA 3 = ctoken := by decide +kernel
private theorem account4 : cA 4 = cmint := by decide +kernel
private theorem account5 : cA 5 = cvault := by decide +kernel
private theorem account6 : cA 6 = ctp := by decide +kernel

private theorem core_cert :
    ∃ ct, Core.dispatch ACC_MEM_LO fastCallee = .ok () ct ∧
      cpiDirectDiffValid (ct.cpiBaselineMem.getD fastCallee.mem) ct.mem
        (pubkeyToBytes percKey) fastCallee.cpiBaselineSlots = true ∧
      MemStackOr fastCallee ct allWrite := by
  obtain ⟨ct, coreRun⟩ := open_vault_core_deposit_exists
  obtain ⟨⟨⟩, transferred, exec, balances⟩ := tokenTransferChecked_succeeds
    coreSuccess.transfer coreSuccess.transferRoom coreSuccess.callerSigner
  have run := core_dispatch_deposit_is_handler coreInputs.parseIx coreInputs.opcode coreRun
  have signedRun : (AccountView.requireSigner coreInputs.owner) fastCallee = .ok () fastCallee := by
    exact (requireSigner_ok_iff ..).mpr ⟨coreSuccess.signer, rfl⟩
  have dexWritable : (AccountView.requireWritable coreInputs.dex) fastCallee = .ok () fastCallee := by
    exact (requireWritable_ok_iff ..).mpr ⟨coreSuccess.wd, rfl⟩
  have pflWritable : (AccountView.requireWritable coreInputs.pfl) fastCallee = .ok () fastCallee := by
    exact (requireWritable_ok_iff ..).mpr ⟨coreSuccess.wp, rfl⟩
  unfold Core.VaultOps.handleDepositCollateral at run
  rw [bind_at coreInputs.unpack] at run
  dsimp only at run
  rw [bind_at (require_succeeds _ _ fastCallee (by
    simpa only [decide_eq_true_eq] using coreSuccess.len))] at run
  rw [bind_at signedRun, bind_at dexWritable, bind_at pflWritable] at run
  rw [bind_at coreSuccess.ownedDex, bind_at coreSuccess.ownedPfl, bind_at coreSuccess.dexKey,
    bind_at coreSuccess.vaultMint, bind_at coreSuccess.distinct] at run
  rw [bind_at (show loadU64 coreInputs.ix.ptr 1 fastCallee =
    .ok (fastCallee.readU64 (coreInputs.ix.ptr + 1)) fastCallee from rfl)] at run
  rw [bind_at (require_succeeds _ _ fastCallee (by
    simpa only [decide_eq_true_eq] using coreSuccess.positive))] at run
  rw [bind_at (show Dex.get_decimals coreInputs.dex.dataPtr fastCallee =
    .ok (fastCallee.readU8 (coreInputs.dex.dataPtr + Dex.decimalsOff)) fastCallee from rfl)] at run
  rw [bind_at exec.run] at run
  unfold Dex.add_vaultBalance Dex.add_totalCapital PortfolioHeader.add_capital at run
  svm_symexec run
  have tokenRun : CPI.tokenTransferChecked ctp ctoken cmint cvault cowner 1000 0 fastCallee =
      .ok () transferred := by
    simpa only [coreInputs, amountWord, decimalWord] using exec.run
  have base : transferred.cpiBaselineMem = some transferred.mem ∧
      transferred.cpiBaselineSlots = fastCallee.cpiBaselineSlots := by
    apply transfer_baseline
    simpa only [account2, account3, account4, account5, account6] using tokenRun
  have baseline : ct.cpiBaselineMem = some transferred.mem := by
    rw [htransferred₃, htransferred₂, htransferred₁]
    exact base.1
  have hs : MemStackOr fastCallee transferred allWrite := by
    apply exec.mem.weaken
    intro x hx
    rcases hx with hx | hx
    all_goals exact ⟨_, by decide +kernel, hx⟩
  have ht : MemStackOr transferred ct coreWrite := by
    apply (hframe.to_memStackOr (Nat.le_trans exec.spGe (by decide +kernel))).weaken
    intro x hx
    rcases hx with (hx | hx) | hx
    · refine ⟨cdex.dataPtr + Dex.vaultBalanceOff, by decide +kernel, ?_⟩
      exact (WSpan.iff_inSpan (len := 8) (by decide +kernel)).mp hx
    · refine ⟨cdex.dataPtr + Dex.totalCapitalOff, by decide +kernel, ?_⟩
      exact (WSpan.iff_inSpan (len := 8) (by decide +kernel)).mp hx
    · refine ⟨cpfl.dataPtr + PflOff.capital, by decide +kernel, ?_⟩
      exact (WSpan.iff_inSpan (len := 8) (by decide +kernel)).mp hx
  have accepted : cpiDirectDiffValid (ct.cpiBaselineMem.getD fastCallee.mem) ct.mem
      (pubkeyToBytes percKey) fastCallee.cpiBaselineSlots = true := by
    rw [baseline]
    exact coreDiff hs ht
  refine ⟨ct, coreRun, accepted, ?_⟩
  apply (hs.trans_union ht).weaken
  intro x hx
  rcases hx with hx | ⟨q, hq, hqx⟩
  · exact hx
  · refine ⟨q, ?_, hqx⟩
    exact List.mem_append.mpr (Or.inr hq)
private theorem core_with_diff :
    ∃ ct, Core.dispatch ACC_MEM_LO fastCallee = .ok () ct ∧
      cpiDirectDiffValid (ct.cpiBaselineMem.getD fastCallee.mem) ct.mem
        (pubkeyToBytes percKey) fastCallee.cpiBaselineSlots = true := by
  obtain ⟨ct, run, diff, _⟩ := core_cert
  exact ⟨ct, run, diff⟩



private def kernelReflexivity : TacticM Unit := do
  let g ← getMainGoal
  let some (_, _, rhs) := (← g.getType).eq? | throwError "expected equality"
  g.assign (← mkEqRefl rhs)

private theorem handlerStage : staged.cpiHandler = s0.cpiHandler := by run_tac kernelReflexivity
private theorem slotsStage : staged.callerSlotPrivileges = s0.callerSlotPrivileges := by
  run_tac kernelReflexivity
private theorem callerStage : staged.callerProgramId = s0.callerProgramId := by run_tac kernelReflexivity
private theorem baselineStage : staged.cpiBaselineMem = none := by run_tac kernelReflexivity
private theorem allocationStage : staged.txDataAllocated = 0 := by run_tac kernelReflexivity
private theorem linkedStage : staged.linkedCalleeProgs = [pubkeyToBytes percKey] := by
  run_tac kernelReflexivity

private theorem handler : staged.cpiHandler =
    calleeLinkedProgramCpiHandler percKey Core.dispatch defaultCpiHandler := by
  rw [handlerStage]
  rfl

private theorem program : isProgInv percKey staged.mem inv := by
  rw [stageWire]
  unfold isProgInv
  decide +kernel

private theorem metasLiteral : expectedCpiMetasList
    (depositEntries dex vaultPfl depositor token mint dexVault tokProg) =
    [⟨17179911168, true, false⟩, ⟨17179921640, true, false⟩,
     ⟨17179890328, false, true⟩, ⟨17179900664, true, false⟩,
     ⟨17179932952, false, false⟩, ⟨17179943376, true, false⟩,
     ⟨17179953880, false, false⟩] := by decide +kernel

private theorem seedGuard :
    (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
  decide +kernel

private theorem metaGuard : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
  decide +kernel

private theorem matchInfos : cpiMetasMatchInfos staged.mem inv = true := by
  unfold cpiMetasMatchInfos
  rw [seedGuard, metaGuard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [metasEq, metasLiteral]
  simp only [inv, infos, cpiMetaListMatchesInfos, cpiMetaMatchesInfo, memEq32_self, slotsStage]
  decide +kernel

private theorem keysEq : infos.map (cpiInfoKey staged.mem) = cSpecs.map (·.key) := by
  have specs := cpiCalleeAccSpecs_keys_eq resolveEq
  rw [specsEq] at specs
  exact (resolveCpiInfos_keys_eq resolveEq).trans specs.symm

private theorem infoKeysDistinct : (inv.infos.map (cpiInfoKey staged.mem)).Nodup := by
  change (infos.map (cpiInfoKey staged.mem)).Nodup
  rw [keysEq]
  decide +kernel

private theorem resolveOk : cpiMetasResolveOk staged.mem inv = true :=
  cpiMetasResolveOk_of_cpiMetasMatchInfos_of_nodup _ _ matchInfos infoKeysDistinct

private theorem privileges : cpiPrivilegesValid staged.mem inv = true := resolveOk

private theorem accounts : cpiAccountInfosValid inv = true := by
  simp only [inv, slotsStage]
  decide +kernel

private theorem mode : cpiModeOf staged inv = .committed := by
  have pk : memReadPubkey staged.mem inv.progKeyPtr = percKey := by
    unfold memReadPubkey percKey
    rw [Pubkey.mk.injEq]
    exact program
  have bytes : memReadBytes staged.mem inv.progKeyPtr 32 = pubkeyToBytes percKey := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, pk]
  unfold cpiModeOf
  rw [linkedStage, bytes]
  decide +kernel

theorem open_vault_linked_core_handler_exists :
    ∃ ct, Core.dispatch ACC_MEM_LO fastCallee = .ok () ct ∧
      MemStackOr fastCallee ct allWrite ∧
      staged.cpiHandler staged.mem inv = (0, commitCpiCalleeWritable staged.mem inv ct) := by
  obtain ⟨ct, run, diff, frame⟩ := core_cert
  refine ⟨ct, run, frame, ?_⟩
  rw [handler]
  exact linked_core_deposit_handler_succeeds program resolveOk marshalFast run diff




private theorem getMemBytes (mem : Ptr → UInt8) (p : Ptr) (n k : Nat) (bound : k < n) :
    (memReadBytes mem p n)[k]? = some (mem (p + UInt64.ofNat k)) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [memReadBytes]
    | succ k =>
      simp only [memReadBytes, List.getElem?_cons_succ]
      rw [ih (p + 1) k (by omega)]
      congr 2
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
      omega

private theorem getLeBytes (v : UInt64) (k : Nat) (bound : k < 8) :
    (u64ToLeBytes v)[k]? = some (u64Byte v k) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [u64ToLeBytes, u64Byte]

private theorem readByte (mem : Ptr → UInt8) (p : Ptr) (k : Nat) (bound : k < 8) :
    u64Byte (memReadU64 mem p) k = mem (p + UInt64.ofNat k) := by
  have bytes := congrArg (fun xs : List UInt8 => xs[k]?) (memReadBytes_8_eq_u64ToLeBytes mem p)
  rw [getMemBytes mem p 8 k bound, getLeBytes _ k bound] at bytes
  exact (Option.some.inj bytes).symm

private theorem getPubkeyBytes (pk : Pubkey) (k : Nat) (bound : k < 32) :
    (pubkeyToBytes pk)[k]? = some (pubkeyByte pk k) := by
  have len (v : UInt64) : (u64ToLeBytes v).length = 8 := rfl
  simp only [pubkeyToBytes, List.getElem?_append, List.length_append, len, Nat.reduceAdd, pubkeyByte]
  by_cases h0 : k < 8
  · have h1 : k < 16 := by omega
    have h2 : k < 24 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    exact getLeBytes _ _ h0
  · by_cases h1 : k < 16
    · have h2 : k < 24 := by omega
      simp only [h0, h1, h2, ↓reduceIte]
      exact getLeBytes _ _ (by omega)
    · by_cases h2 : k < 24
      · simp only [h0, h1, h2, ↓reduceIte]
        exact getLeBytes _ _ (by omega)
      · simp only [h0, h1, h2, ↓reduceIte]
        exact getLeBytes _ _ (by omega)

private theorem readKeyByte (mem : Ptr → UInt8) (p : Ptr) (k : Nat) (bound : k < 32) :
    pubkeyByte (memReadPubkey mem p) k = mem (p + UInt64.ofNat k) := by
  have bytes := congrArg (fun xs : List UInt8 => xs[k]?)
    (memReadBytes_32_eq_pubkeyToBytes_mem mem p)
  rw [getMemBytes mem p 32 k bound, getPubkeyBytes _ k bound] at bytes
  exact (Option.some.inj bytes).symm

private theorem addNat (p : Ptr) (a b : Nat) :
    p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := by
  rw [u64_add_assoc, UInt64.ofNat_add]

private theorem readCopy (m n : Ptr → UInt8) (p q : Ptr)
    (bytes : ∀ k : Nat, k < 8 → m (p + UInt64.ofNat k) = n (q + UInt64.ofNat k)) :
    memReadU64 m p = memReadU64 n q := by
  have h0 : m p = n q := by simpa [u64_add_0] using bytes 0 (by decide)
  have h1 : m (p + 1) = n (q + 1) := bytes 1 (by decide)
  have h2 : m (p + 2) = n (q + 2) := bytes 2 (by decide)
  have h3 : m (p + 3) = n (q + 3) := bytes 3 (by decide)
  have h4 : m (p + 4) = n (q + 4) := bytes 4 (by decide)
  have h5 : m (p + 4 + 1) = n (q + 4 + 1) := by
    rw [u64_add_assoc p 4 1, u64_add_assoc q 4 1]
    exact bytes 5 (by decide)
  have h6 : m (p + 4 + 2) = n (q + 4 + 2) := by
    rw [u64_add_assoc p 4 2, u64_add_assoc q 4 2]
    exact bytes 6 (by decide)
  have h7 : m (p + 4 + 3) = n (q + 4 + 3) := by
    rw [u64_add_assoc p 4 3, u64_add_assoc q 4 3]
    exact bytes 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]



private theorem marshaledValid {pid : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation} {cs : SvmState}
    (run : marshalCpiCalleeState pid mem inv = some cs) :
    ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen :=
  marshalCpiCalleeState_valid_input (innerCpi := defaultCpiHandler) run

private theorem reflectWritable (mem : Ptr → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) :
    cpiMetaAllowsWrite mem inv info = ((cpiCalleeAccSpec mem inv info).isWritable != 0) := by
  dsimp only [cpiCalleeAccSpec]
  generalize cpiMetaAllowsWrite mem inv info = b
  cases b
  all_goals decide +kernel

private theorem valid : ValidSerializedInput fastCallee ACC_MEM_LO cSpecs 9 := by
  have h := marshaledValid (pid := percKey) (mem := staged.mem) (inv := inv)
    (cs := fastCallee) marshalFast
  rw [specsEq] at h
  exact h

private theorem specsMap : cSpecs = infos.map (cpiCalleeAccSpec staged.mem inv) := by
  rw [← specsEq]
  exact cpiCalleeAccSpecs_of_cpiMetasMatchInfos_of_nodup _ _ matchInfos infoKeysDistinct

private theorem specAt (i : Fin 7) : (cSpecs[i.1]'i.isLt) =
    cpiCalleeAccSpec staged.mem inv ((infos[i.1]'i.isLt)) := by
  have h := congrArg (fun xs : List SerializedAccSpec => xs[i.1]?) specsMap
  simp only [List.getElem?_map, List.getElem?_eq_getElem (l := cSpecs) i.isLt,
    List.getElem?_eq_getElem (l := infos) i.isLt, Option.map_some] at h
  exact Option.some.inj h

private theorem nondup (i : Fin 7) : (cSpecs[i.1]'i.isLt).isDup = false :=
  (by decide +kernel : ∀ i : Fin 7, (cSpecs[i.1]'i.isLt).isDup = false) i

private theorem headerFields (i : Fin 7) :
    readPubkey fastCallee (cA i.1 + 40) = memReadPubkey staged.mem (infos[i.1]'i.isLt).ownerPtr ∧
    fastCallee.readU64 (cA i.1 + 72) = memReadU64 staged.mem (infos[i.1]'i.isLt).lamportsPtr ∧
    fastCallee.readU64 (cA i.1 + 80) = (infos[i.1]'i.isLt).dataLen := by
  have h := valid.slotsValid i.1 i.isLt
  rw [ValidAccSlot, nondup i] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have owner := h.2.2.2.2.2.1
  have lam := h.2.2.2.2.2.2.1
  have len := h.2.2.2.2.2.2.2.1
  rw [specAt i] at owner lam len
  exact ⟨owner, lam, len⟩

private theorem writable (i : Fin 7) : cpiMetaAllowsWrite staged.mem inv ((infos[i.1]'i.isLt)) =
    (((cSpecs[i.1]'i.isLt)).isWritable != 0) := by
  rw [specAt i]
  exact reflectWritable staged.mem inv ((infos[i.1]'i.isLt))


private def OutsideInfo (info : CpiAccountInfo) (p len : Ptr) : Prop :=
  spansDisjoint info.ownerPtr 32 p len ∧
  spansDisjoint (info.infoPtr + 16) 8 p len ∧
  spansDisjoint (info.lamportsPtr + 8) 8 p len ∧
  spansDisjoint info.dataPtr info.dataLen p len ∧
  spansDisjoint info.lamportsPtr 8 p len

private theorem oneReadOnly {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot : Ptr} {info : CpiAccountInfo} (hw : cpiMetaAllowsWrite orig inv info = false) :
    commitOneCpiAccount orig inv ct slot info cur = cur := by
  unfold commitOneCpiAccount
  rw [hw]
  rfl

private theorem oneOutside {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot x : Ptr} {info : CpiAccountInfo}
    (owner : ¬ inSpanNat info.ownerPtr 32 x)
    (infoLen : ¬ inSpanNat (info.infoPtr + 16) 8 x)
    (slotLen : ¬ inSpanNat (info.lamportsPtr + 8) 8 x)
    (data : ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (lam : ¬ inSpan info.lamportsPtr 8 x) :
    commitOneCpiAccount orig inv ct slot info cur x = cur x := by
  unfold commitOneCpiAccount
  cases hw : cpiMetaAllowsWrite orig inv info with
  | false => simp only [Bool.not_false, ↓reduceIte]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i nw
      rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true nw) lam,
        memPatchRange_outside _ _ _ _ _ _ data,
        memPatchRange_outside _ _ _ _ _ _ slotLen,
        memPatchRange_outside _ _ _ _ _ _ infoLen,
        memPatchRange_outside _ _ _ _ _ _ owner]
    · rw [memPatchRange_outside _ _ _ _ _ _ data,
        memPatchRange_outside _ _ _ _ _ _ slotLen,
        memPatchRange_outside _ _ _ _ _ _ infoLen,
        memPatchRange_outside _ _ _ _ _ _ owner]

private theorem oneOutsideRead {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot p : Ptr} {info : CpiAccountInfo} (valid : SpanValid p 8) (sep : OutsideInfo info p 8) :
    memReadU64 (commitOneCpiAccount orig inv ct slot info cur) p = memReadU64 cur p := by
  apply readCopy
  intro k hk
  have hx : inSpan p 8 (p + UInt64.ofNat k) := by
    change p.toNat ≤ (p + UInt64.ofNat k).toNat ∧ (p + UInt64.ofNat k).toNat < p.toNat + 8
    rw [u64_add_ofNat_toNat_noWrap (by
      have bound := valid.2
      change p.toNat + 8 < 2 ^ 64 at bound
      omega)]
    omega
  exact oneOutside (not_inSpan_of_spansDisjoint sep.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.2.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.2.2.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.2.2.2 hx)

private theorem oneLamRead {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot : Ptr} {info : CpiAccountInfo} (hw : cpiMetaAllowsWrite orig inv info = true)
    (nw : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (commitOneCpiAccount orig inv ct slot info cur) info.lamportsPtr =
      ct.readU64 (slot + ABI.accLamportsOffset) := by
  unfold commitOneCpiAccount
  rw [hw]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show decide (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) = true from decide_eq_true nw]
  exact memReadU64_writeU64_same _ _ _

private theorem oneOwnerByte {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot : Ptr} {info : CpiAccountInfo} {k : Nat}
    (hw : cpiMetaAllowsWrite orig inv info = true) (hk : k < 32)
    (nw : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (infoLen : ¬ inSpanNat (info.infoPtr + 16) 8 (info.ownerPtr + UInt64.ofNat k))
    (slotLen : ¬ inSpanNat (info.lamportsPtr + 8) 8 (info.ownerPtr + UInt64.ofNat k))
    (data : ¬ inSpanNat info.dataPtr info.dataLen.toNat (info.ownerPtr + UInt64.ofNat k))
    (lam : ¬ inSpan info.lamportsPtr 8 (info.ownerPtr + UInt64.ofNat k)) :
    commitOneCpiAccount orig inv ct slot info cur (info.ownerPtr + UInt64.ofNat k) =
      ct.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) := by
  unfold commitOneCpiAccount
  rw [hw]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i bound
    rw [memWriteU64_outside _ info.lamportsPtr _ _ (of_decide_eq_true bound) lam,
      memPatchRange_outside _ _ _ _ _ _ data,
      memPatchRange_outside _ _ _ _ _ _ slotLen,
      memPatchRange_outside _ _ _ _ _ _ infoLen]
    exact memPatchRange_inside_of_lt _ _ _ _ _ _ nw hk
  · rw [memPatchRange_outside _ _ _ _ _ _ data,
      memPatchRange_outside _ _ _ _ _ _ slotLen,
      memPatchRange_outside _ _ _ _ _ _ infoLen]
    exact memPatchRange_inside_of_lt _ _ _ _ _ _ nw hk

private theorem specsOf : cpiCalleeAccSpecsOf staged.mem inv infos = cSpecs := by
  have h := specsEq
  unfold cpiCalleeAccSpecs at h
  rw [resolveEq] at h
  exact h

private theorem wr0 : cpiMetaAllowsWrite staged.mem inv (infos[0]'(by decide)) = true := by
  exact (writable ⟨0, by decide⟩).trans (by decide +kernel)

private theorem wr1 : cpiMetaAllowsWrite staged.mem inv (infos[1]'(by decide)) = true := by
  exact (writable ⟨1, by decide⟩).trans (by decide +kernel)

private theorem wr2 : cpiMetaAllowsWrite staged.mem inv (infos[2]'(by decide)) = false := by
  exact (writable ⟨2, by decide⟩).trans (by decide +kernel)

private theorem wr3 : cpiMetaAllowsWrite staged.mem inv (infos[3]'(by decide)) = true := by
  exact (writable ⟨3, by decide⟩).trans (by decide +kernel)

private theorem wr4 : cpiMetaAllowsWrite staged.mem inv (infos[4]'(by decide)) = false := by
  exact (writable ⟨4, by decide⟩).trans (by decide +kernel)

private theorem wr5 : cpiMetaAllowsWrite staged.mem inv (infos[5]'(by decide)) = true := by
  exact (writable ⟨5, by decide⟩).trans (by decide +kernel)

private theorem wr6 : cpiMetaAllowsWrite staged.mem inv (infos[6]'(by decide)) = false := by
  exact (writable ⟨6, by decide⟩).trans (by decide +kernel)




private theorem expand (orig : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState)
    (a b c d e f g : CpiAccountInfo) (A B C D E F G : SerializedAccSpec)
    (ha : A.isDup = false) (hb : B.isDup = false) (hc : C.isDup = false)
    (hd : D.isDup = false) (he : E.isDup = false) (hf : F.isDup = false) (hg : G.isDup = false) :
    commitCpiCalleeWritableGo orig inv [A,B,C,D,E,F,G] ct 0 [a,b,c,d,e,f,g] [A,B,C,D,E,F,G] orig =
      commitOneCpiAccount orig inv ct (accPtr ACC_MEM_LO [A,B,C,D,E,F,G] 6) g (commitOneCpiAccount orig inv ct
          (accPtr ACC_MEM_LO [A,B,C,D,E,F,G] 5) f (commitOneCpiAccount orig inv ct (accPtr ACC_MEM_LO
          [A,B,C,D,E,F,G] 4) e (commitOneCpiAccount orig inv ct (accPtr ACC_MEM_LO [A,B,C,D,E,F,G] 3) d
          (commitOneCpiAccount orig inv ct (accPtr ACC_MEM_LO [A,B,C,D,E,F,G] 2) c (commitOneCpiAccount orig
          inv ct (accPtr ACC_MEM_LO [A,B,C,D,E,F,G] 1) b (commitOneCpiAccount orig inv ct (accPtr ACC_MEM_LO
          [A,B,C,D,E,F,G] 0) a (orig))))))) := by
  simp only [commitCpiCalleeWritableGo, ha, hb, hc, hd, he, hf, hg, Bool.false_eq_true, ↓reduceIte]


private def commitModel (ct : SvmState) : Ptr → UInt8 :=
  commitOneCpiAccount staged.mem inv ct (cA 5) (infos[5]'(by decide))
    (commitOneCpiAccount staged.mem inv ct (cA 3) (infos[3]'(by decide))
      (commitOneCpiAccount staged.mem inv ct (cA 1) (infos[1]'(by decide))
        (commitOneCpiAccount staged.mem inv ct (cA 0) (infos[0]'(by decide)) staged.mem)))

private def fullModel (ct : SvmState) : Ptr → UInt8 :=
  commitOneCpiAccount staged.mem inv ct (cA 6) (infos[6]'(by decide)) (commitOneCpiAccount staged.mem inv ct
      (cA 5) (infos[5]'(by decide)) (commitOneCpiAccount staged.mem inv ct (cA 4) (infos[4]'(by decide))
      (commitOneCpiAccount staged.mem inv ct (cA 3) (infos[3]'(by decide)) (commitOneCpiAccount staged.mem inv
      ct (cA 2) (infos[2]'(by decide)) (commitOneCpiAccount staged.mem inv ct (cA 1) (infos[1]'(by decide))
      (commitOneCpiAccount staged.mem inv ct (cA 0) (infos[0]'(by decide)) (staged.mem)))))))

private theorem fullEq (ct : SvmState) : commitCpiCalleeWritable staged.mem inv ct = fullModel ct := by
  unfold commitCpiCalleeWritable
  rw [resolveEq]
  dsimp only
  rw [specsOf]
  exact expand staged.mem inv ct
    (infos[0]'(by decide)) (infos[1]'(by decide)) (infos[2]'(by decide)) (infos[3]'(by decide)) (infos[4]'(by
        decide)) (infos[5]'(by decide)) (infos[6]'(by decide))
    (cSpecs[0]'(by decide)) (cSpecs[1]'(by decide)) (cSpecs[2]'(by decide)) (cSpecs[3]'(by decide))
        (cSpecs[4]'(by decide)) (cSpecs[5]'(by decide)) (cSpecs[6]'(by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem commitEq (ct : SvmState) : commitCpiCalleeWritable staged.mem inv ct = commitModel ct := by
  rw [fullEq]
  unfold fullModel
  rw [oneReadOnly wr6, oneReadOnly wr4, oneReadOnly wr2]
  rfl



private theorem oneOwnerWord {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot : Ptr} {info : CpiAccountInfo} (off : Nat) (fit : off + 8 ≤ 32)
    (hw : cpiMetaAllowsWrite orig inv info = true)
    (nw : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (sep : spansDisjoint (info.infoPtr + 16) 8 info.ownerPtr 32 ∧
      spansDisjoint (info.lamportsPtr + 8) 8 info.ownerPtr 32 ∧
      spansDisjoint info.dataPtr info.dataLen info.ownerPtr 32 ∧
      spansDisjoint info.lamportsPtr 8 info.ownerPtr 32) :
    memReadU64 (commitOneCpiAccount orig inv ct slot info cur) (info.ownerPtr + UInt64.ofNat off) =
      ct.readU64 (slot + ABI.accOwnerOffset + UInt64.ofNat off) := by
  apply readCopy
  intro k hk
  rw [addNat, addNat]
  have inside : inSpan info.ownerPtr 32 (info.ownerPtr + UInt64.ofNat (off + k)) := by
    change info.ownerPtr.toNat ≤ _ ∧ _ < info.ownerPtr.toNat + 32
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  exact oneOwnerByte hw (by omega) nw
    (not_inSpan_of_spansDisjoint sep.1 inside)
    (not_inSpan_of_spansDisjoint sep.2.1 inside)
    (not_inSpan_of_spansDisjoint sep.2.2.1 inside)
    (not_inSpan_of_spansDisjoint sep.2.2.2 inside)

private theorem oneInfoLenWord {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot : Ptr} {info : CpiAccountInfo}
    (hw : cpiMetaAllowsWrite orig inv info = true)
    (nw : (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64)
    (sep : spansDisjoint (info.lamportsPtr + 8) 8 (info.infoPtr + 16) 8 ∧
      spansDisjoint info.dataPtr info.dataLen (info.infoPtr + 16) 8 ∧
      spansDisjoint info.lamportsPtr 8 (info.infoPtr + 16) 8) :
    memReadU64 (commitOneCpiAccount orig inv ct slot info cur) (info.infoPtr + 16) =
      ct.readU64 (slot + ABI.accDataLenOffset) := by
  apply readCopy
  intro k hk
  have inside : inSpan (info.infoPtr + 16) 8 (info.infoPtr + 16 + UInt64.ofNat k) := by
    change (info.infoPtr + 16).toNat ≤ _ ∧ _ < (info.infoPtr + 16).toNat + 8
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hs : ¬ inSpanNat (info.lamportsPtr + 8) 8 (info.infoPtr + 16 + UInt64.ofNat k) :=
    not_inSpan_of_spansDisjoint sep.1 inside
  have hd := not_inSpan_of_spansDisjoint sep.2.1 inside
  have hl := not_inSpan_of_spansDisjoint sep.2.2 inside
  unfold commitOneCpiAccount
  rw [hw]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i bound
    rw [memWriteU64_outside _ info.lamportsPtr _ _ (of_decide_eq_true bound) hl,
      memPatchRange_outside _ _ _ _ _ _ hd, memPatchRange_outside _ _ _ _ _ _ hs]
    exact memPatchRange_inside_of_lt _ _ _ _ _ _ nw hk
  · rw [memPatchRange_outside _ _ _ _ _ _ hd, memPatchRange_outside _ _ _ _ _ _ hs]
    exact memPatchRange_inside_of_lt _ _ _ _ _ _ nw hk

private theorem oneSlotLenWord {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot : Ptr} {info : CpiAccountInfo}
    (hw : cpiMetaAllowsWrite orig inv info = true)
    (nw : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (sep : spansDisjoint info.dataPtr info.dataLen (info.lamportsPtr + 8) 8 ∧
      spansDisjoint info.lamportsPtr 8 (info.lamportsPtr + 8) 8) :
    memReadU64 (commitOneCpiAccount orig inv ct slot info cur) (info.lamportsPtr + 8) =
      ct.readU64 (slot + ABI.accDataLenOffset) := by
  apply readCopy
  intro k hk
  have inside : inSpan (info.lamportsPtr + 8) 8 (info.lamportsPtr + 8 + UInt64.ofNat k) := by
    change (info.lamportsPtr + 8).toNat ≤ _ ∧ _ < (info.lamportsPtr + 8).toNat + 8
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hd := not_inSpan_of_spansDisjoint sep.1 inside
  have hl := not_inSpan_of_spansDisjoint sep.2 inside
  unfold commitOneCpiAccount
  rw [hw]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i bound
    rw [memWriteU64_outside _ info.lamportsPtr _ _ (of_decide_eq_true bound) hl,
      memPatchRange_outside _ _ _ _ _ _ hd]
    exact memPatchRange_inside_of_lt _ _ _ _ _ _ nw hk
  · rw [memPatchRange_outside _ _ _ _ _ _ hd]
    exact memPatchRange_inside_of_lt _ _ _ _ _ _ nw hk

private theorem oneOutsideReadAny {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot p : Ptr} {info : CpiAccountInfo} (valid : p.toNat + 8 < 2 ^ 64) (sep : OutsideInfo info p 8) :
    memReadU64 (commitOneCpiAccount orig inv ct slot info cur) p = memReadU64 cur p := by
  apply readCopy
  intro k hk
  have hx : inSpan p 8 (p + UInt64.ofNat k) := by
    change p.toNat ≤ (p + UInt64.ofNat k).toNat ∧ (p + UInt64.ofNat k).toNat < p.toNat + 8
    rw [u64_add_ofNat_toNat_noWrap (by
      omega)]
    omega
  exact oneOutside (not_inSpan_of_spansDisjoint sep.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.2.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.2.2.1 hx)
    (not_inSpan_of_spansDisjoint sep.2.2.2.2 hx)



private theorem read_0_lam (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[0]'(by decide)).lamportsPtr = ct.readU64 (cA
        0 + 72) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[1]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneLamRead wr0 (by decide +kernel)

private theorem read_0_infoLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).infoPtr + 16) = ct.readU64
        (cA 0 + 80) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[1]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneInfoLenWord wr0 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_0_slotLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).lamportsPtr + 8) =
        ct.readU64 (cA 0 + 80) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[1]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneSlotLenWord wr0 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_0_own0 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 0) = ct.readU64
        (cA 0 + 40 + 0) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[1]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 0 (by decide) wr0 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_0_own8 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 8) = ct.readU64
        (cA 0 + 40 + 8) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[1]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 8 (by decide) wr0 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_0_own16 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 16) = ct.readU64
        (cA 0 + 40 + 16) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[1]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 16 (by decide) wr0 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_0_own24 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 24) = ct.readU64
        (cA 0 + 40 + 24) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[1]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 24 (by decide) wr0 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_1_lam (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[1]'(by decide)).lamportsPtr = ct.readU64 (cA
        1 + 72) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneLamRead wr1 (by decide +kernel)

private theorem read_1_infoLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).infoPtr + 16) = ct.readU64
        (cA 1 + 80) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneInfoLenWord wr1 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_1_slotLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).lamportsPtr + 8) =
        ct.readU64 (cA 1 + 80) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneSlotLenWord wr1 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_1_own0 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 0) = ct.readU64
        (cA 1 + 40 + 0) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 0 (by decide) wr1 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_1_own8 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 8) = ct.readU64
        (cA 1 + 40 + 8) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 8 (by decide) wr1 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_1_own16 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 16) = ct.readU64
        (cA 1 + 40 + 16) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 16 (by decide) wr1 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_1_own24 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 24) = ct.readU64
        (cA 1 + 40 + 24) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  rw [oneOutsideReadAny (info := (infos[3]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 24 (by decide) wr1 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_3_lam (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[3]'(by decide)).lamportsPtr = ct.readU64 (cA
        3 + 72) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneLamRead wr3 (by decide +kernel)

private theorem read_3_infoLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).infoPtr + 16) = ct.readU64
        (cA 3 + 80) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneInfoLenWord wr3 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_3_slotLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).lamportsPtr + 8) =
        ct.readU64 (cA 3 + 80) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneSlotLenWord wr3 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_3_own0 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 0) = ct.readU64
        (cA 3 + 40 + 0) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 0 (by decide) wr3 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_3_own8 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 8) = ct.readU64
        (cA 3 + 40 + 8) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 8 (by decide) wr3 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_3_own16 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 16) = ct.readU64
        (cA 3 + 40 + 16) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 16 (by decide) wr3 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_3_own24 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 24) = ct.readU64
        (cA 3 + 40 + 24) := by
  rw [commitEq]
  unfold commitModel
  rw [oneOutsideReadAny (info := (infos[5]'(by decide)))
    (by decide +kernel) (by
      unfold OutsideInfo spansDisjoint
      decide +kernel)]
  exact oneOwnerWord 24 (by decide) wr3 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_5_lam (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[5]'(by decide)).lamportsPtr = ct.readU64 (cA
        5 + 72) := by
  rw [commitEq]
  unfold commitModel
  exact oneLamRead wr5 (by decide +kernel)

private theorem read_5_infoLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).infoPtr + 16) = ct.readU64
        (cA 5 + 80) := by
  rw [commitEq]
  unfold commitModel
  exact oneInfoLenWord wr5 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_5_slotLen (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).lamportsPtr + 8) =
        ct.readU64 (cA 5 + 80) := by
  rw [commitEq]
  unfold commitModel
  exact oneSlotLenWord wr5 (by decide +kernel) (by
      unfold spansDisjoint
      decide +kernel)

private theorem read_5_own0 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 0) = ct.readU64
        (cA 5 + 40 + 0) := by
  rw [commitEq]
  unfold commitModel
  exact oneOwnerWord 0 (by decide) wr5 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_5_own8 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 8) = ct.readU64
        (cA 5 + 40 + 8) := by
  rw [commitEq]
  unfold commitModel
  exact oneOwnerWord 8 (by decide) wr5 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_5_own16 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 16) = ct.readU64
        (cA 5 + 40 + 16) := by
  rw [commitEq]
  unfold commitModel
  exact oneOwnerWord 16 (by decide) wr5 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)

private theorem read_5_own24 (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 24) = ct.readU64
        (cA 5 + 40 + 24) := by
  rw [commitEq]
  unfold commitModel
  exact oneOwnerWord 24 (by decide) wr5 (by decide +kernel)
    (by unfold spansDisjoint
        decide +kernel)



private def headerOff (k : Fin 6) : Ptr := UInt64.ofNat (40 + 8 * k.1)

private theorem headerKept {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite)
    (i : Fin 7) (k : Fin 6) : ct.readU64 (cA i.1 + headerOff k) =
      fastCallee.readU64 (cA i.1 + headerOff k) := by
  have valid : ∀ i : Fin 7, ∀ k : Fin 6, SpanValid (cA i.1 + headerOff k) 8 := by
    unfold SpanValid
    decide +kernel
  have off : ∀ i : Fin 7, ∀ k : Fin 6, allOff (cA i.1 + headerOff k) 8 = true := by
    decide +kernel
  exact keep_all frame (valid i k) (off i k)

private theorem ownerInitial (i : Fin 7) :
    memReadPubkey staged.mem (infos[i.1]'i.isLt).ownerPtr = (cSpecs[i.1]'i.isLt).owner :=
  congrArg SerializedAccSpec.owner (specAt i).symm

private theorem keyWord {m n : Ptr → UInt8} {p q : Ptr}
    (key : memReadPubkey m p = memReadPubkey n q) (k : Fin 4) :
    memReadU64 m (p + UInt64.ofNat (8 * k.1)) =
      memReadU64 n (q + UInt64.ofNat (8 * k.1)) := by
  have cases : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
  rcases cases with h | h | h | h
  · simpa [h, memReadPubkey] using congrArg Pubkey.w0 key
  · simpa [h, memReadPubkey] using congrArg Pubkey.w1 key
  · simpa [h, memReadPubkey] using congrArg Pubkey.w2 key
  · simpa [h, memReadPubkey] using congrArg Pubkey.w3 key

private theorem programKey : memReadPubkey staged.mem inv.progKeyPtr = percKey := by
  unfold memReadPubkey percKey
  rw [Pubkey.mk.injEq]
  exact program

private theorem owned (i : Fin 7) :
    memEq32 staged.mem (infos[i.1]'i.isLt).ownerPtr inv.progKeyPtr =
      ((cSpecs[i.1]'i.isLt).owner == percKey) := by
  apply Bool.eq_iff_iff.mpr
  rw [memEq32_iff_memReadPubkey, ownerInitial, programKey]
  exact beq_iff_eq.symm

private theorem slotLenInitial (i : Fin 7) :
    memReadU64 staged.mem ((infos[i.1]'i.isLt).lamportsPtr + 8) = (infos[i.1]'i.isLt).dataLen := by
  have initial : ∀ i : Fin 7,
      memReadU64 wireMem ((infos[i.1]'i.isLt).lamportsPtr + 8) = (infos[i.1]'i.isLt).dataLen := by
    decide +kernel
  rw [stageWire]
  exact initial i



private theorem post_0_lam {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[0]'(by decide)).lamportsPtr =
      memReadU64 staged.mem (infos[0]'(by decide)).lamportsPtr := by
  exact (read_0_lam ct).trans ((headerKept frame ⟨0, by decide⟩ ⟨4, by decide⟩).trans
    (headerFields ⟨0, by decide⟩).2.1)

private theorem post_0_infoLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).infoPtr + 16) =
      (infos[0]'(by decide)).dataLen := by
  exact (read_0_infoLen ct).trans ((headerKept frame ⟨0, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨0, by decide⟩).2.2)

private theorem post_0_slotLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).lamportsPtr + 8) =
      (infos[0]'(by decide)).dataLen := by
  exact (read_0_slotLen ct).trans ((headerKept frame ⟨0, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨0, by decide⟩).2.2)

private theorem post_0_own0 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 0) =
      memReadU64 staged.mem ((infos[0]'(by decide)).ownerPtr + 0) := by
  have kept : ct.readU64 (cA 0 + 40 + 0) = fastCallee.readU64 (cA 0 + 40 + 0) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨0, by decide⟩ ⟨0, by decide⟩
  exact (read_0_own0 ct).trans (kept.trans
    (keyWord (headerFields ⟨0, by decide⟩).1 ⟨0, by decide⟩))

private theorem post_0_own8 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 8) =
      memReadU64 staged.mem ((infos[0]'(by decide)).ownerPtr + 8) := by
  have kept : ct.readU64 (cA 0 + 40 + 8) = fastCallee.readU64 (cA 0 + 40 + 8) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨0, by decide⟩ ⟨1, by decide⟩
  exact (read_0_own8 ct).trans (kept.trans
    (keyWord (headerFields ⟨0, by decide⟩).1 ⟨1, by decide⟩))

private theorem post_0_own16 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 16) =
      memReadU64 staged.mem ((infos[0]'(by decide)).ownerPtr + 16) := by
  have kept : ct.readU64 (cA 0 + 40 + 16) = fastCallee.readU64 (cA 0 + 40 + 16) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨0, by decide⟩ ⟨2, by decide⟩
  exact (read_0_own16 ct).trans (kept.trans
    (keyWord (headerFields ⟨0, by decide⟩).1 ⟨2, by decide⟩))

private theorem post_0_own24 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[0]'(by decide)).ownerPtr + 24) =
      memReadU64 staged.mem ((infos[0]'(by decide)).ownerPtr + 24) := by
  have kept : ct.readU64 (cA 0 + 40 + 24) = fastCallee.readU64 (cA 0 + 40 + 24) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨0, by decide⟩ ⟨3, by decide⟩
  exact (read_0_own24 ct).trans (kept.trans
    (keyWord (headerFields ⟨0, by decide⟩).1 ⟨3, by decide⟩))

private theorem post_1_lam {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[1]'(by decide)).lamportsPtr =
      memReadU64 staged.mem (infos[1]'(by decide)).lamportsPtr := by
  exact (read_1_lam ct).trans ((headerKept frame ⟨1, by decide⟩ ⟨4, by decide⟩).trans
    (headerFields ⟨1, by decide⟩).2.1)

private theorem post_1_infoLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).infoPtr + 16) =
      (infos[1]'(by decide)).dataLen := by
  exact (read_1_infoLen ct).trans ((headerKept frame ⟨1, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨1, by decide⟩).2.2)

private theorem post_1_slotLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).lamportsPtr + 8) =
      (infos[1]'(by decide)).dataLen := by
  exact (read_1_slotLen ct).trans ((headerKept frame ⟨1, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨1, by decide⟩).2.2)

private theorem post_1_own0 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 0) =
      memReadU64 staged.mem ((infos[1]'(by decide)).ownerPtr + 0) := by
  have kept : ct.readU64 (cA 1 + 40 + 0) = fastCallee.readU64 (cA 1 + 40 + 0) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨1, by decide⟩ ⟨0, by decide⟩
  exact (read_1_own0 ct).trans (kept.trans
    (keyWord (headerFields ⟨1, by decide⟩).1 ⟨0, by decide⟩))

private theorem post_1_own8 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 8) =
      memReadU64 staged.mem ((infos[1]'(by decide)).ownerPtr + 8) := by
  have kept : ct.readU64 (cA 1 + 40 + 8) = fastCallee.readU64 (cA 1 + 40 + 8) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨1, by decide⟩ ⟨1, by decide⟩
  exact (read_1_own8 ct).trans (kept.trans
    (keyWord (headerFields ⟨1, by decide⟩).1 ⟨1, by decide⟩))

private theorem post_1_own16 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 16) =
      memReadU64 staged.mem ((infos[1]'(by decide)).ownerPtr + 16) := by
  have kept : ct.readU64 (cA 1 + 40 + 16) = fastCallee.readU64 (cA 1 + 40 + 16) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨1, by decide⟩ ⟨2, by decide⟩
  exact (read_1_own16 ct).trans (kept.trans
    (keyWord (headerFields ⟨1, by decide⟩).1 ⟨2, by decide⟩))

private theorem post_1_own24 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).ownerPtr + 24) =
      memReadU64 staged.mem ((infos[1]'(by decide)).ownerPtr + 24) := by
  have kept : ct.readU64 (cA 1 + 40 + 24) = fastCallee.readU64 (cA 1 + 40 + 24) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨1, by decide⟩ ⟨3, by decide⟩
  exact (read_1_own24 ct).trans (kept.trans
    (keyWord (headerFields ⟨1, by decide⟩).1 ⟨3, by decide⟩))

private theorem post_3_lam {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[3]'(by decide)).lamportsPtr =
      memReadU64 staged.mem (infos[3]'(by decide)).lamportsPtr := by
  exact (read_3_lam ct).trans ((headerKept frame ⟨3, by decide⟩ ⟨4, by decide⟩).trans
    (headerFields ⟨3, by decide⟩).2.1)

private theorem post_3_infoLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).infoPtr + 16) =
      (infos[3]'(by decide)).dataLen := by
  exact (read_3_infoLen ct).trans ((headerKept frame ⟨3, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨3, by decide⟩).2.2)

private theorem post_3_slotLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).lamportsPtr + 8) =
      (infos[3]'(by decide)).dataLen := by
  exact (read_3_slotLen ct).trans ((headerKept frame ⟨3, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨3, by decide⟩).2.2)

private theorem post_3_own0 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 0) =
      memReadU64 staged.mem ((infos[3]'(by decide)).ownerPtr + 0) := by
  have kept : ct.readU64 (cA 3 + 40 + 0) = fastCallee.readU64 (cA 3 + 40 + 0) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨3, by decide⟩ ⟨0, by decide⟩
  exact (read_3_own0 ct).trans (kept.trans
    (keyWord (headerFields ⟨3, by decide⟩).1 ⟨0, by decide⟩))

private theorem post_3_own8 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 8) =
      memReadU64 staged.mem ((infos[3]'(by decide)).ownerPtr + 8) := by
  have kept : ct.readU64 (cA 3 + 40 + 8) = fastCallee.readU64 (cA 3 + 40 + 8) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨3, by decide⟩ ⟨1, by decide⟩
  exact (read_3_own8 ct).trans (kept.trans
    (keyWord (headerFields ⟨3, by decide⟩).1 ⟨1, by decide⟩))

private theorem post_3_own16 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 16) =
      memReadU64 staged.mem ((infos[3]'(by decide)).ownerPtr + 16) := by
  have kept : ct.readU64 (cA 3 + 40 + 16) = fastCallee.readU64 (cA 3 + 40 + 16) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨3, by decide⟩ ⟨2, by decide⟩
  exact (read_3_own16 ct).trans (kept.trans
    (keyWord (headerFields ⟨3, by decide⟩).1 ⟨2, by decide⟩))

private theorem post_3_own24 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[3]'(by decide)).ownerPtr + 24) =
      memReadU64 staged.mem ((infos[3]'(by decide)).ownerPtr + 24) := by
  have kept : ct.readU64 (cA 3 + 40 + 24) = fastCallee.readU64 (cA 3 + 40 + 24) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨3, by decide⟩ ⟨3, by decide⟩
  exact (read_3_own24 ct).trans (kept.trans
    (keyWord (headerFields ⟨3, by decide⟩).1 ⟨3, by decide⟩))

private theorem post_5_lam {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[5]'(by decide)).lamportsPtr =
      memReadU64 staged.mem (infos[5]'(by decide)).lamportsPtr := by
  exact (read_5_lam ct).trans ((headerKept frame ⟨5, by decide⟩ ⟨4, by decide⟩).trans
    (headerFields ⟨5, by decide⟩).2.1)

private theorem post_5_infoLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).infoPtr + 16) =
      (infos[5]'(by decide)).dataLen := by
  exact (read_5_infoLen ct).trans ((headerKept frame ⟨5, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨5, by decide⟩).2.2)

private theorem post_5_slotLen {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).lamportsPtr + 8) =
      (infos[5]'(by decide)).dataLen := by
  exact (read_5_slotLen ct).trans ((headerKept frame ⟨5, by decide⟩ ⟨5, by decide⟩).trans
    (headerFields ⟨5, by decide⟩).2.2)

private theorem post_5_own0 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 0) =
      memReadU64 staged.mem ((infos[5]'(by decide)).ownerPtr + 0) := by
  have kept : ct.readU64 (cA 5 + 40 + 0) = fastCallee.readU64 (cA 5 + 40 + 0) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨5, by decide⟩ ⟨0, by decide⟩
  exact (read_5_own0 ct).trans (kept.trans
    (keyWord (headerFields ⟨5, by decide⟩).1 ⟨0, by decide⟩))

private theorem post_5_own8 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 8) =
      memReadU64 staged.mem ((infos[5]'(by decide)).ownerPtr + 8) := by
  have kept : ct.readU64 (cA 5 + 40 + 8) = fastCallee.readU64 (cA 5 + 40 + 8) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨5, by decide⟩ ⟨1, by decide⟩
  exact (read_5_own8 ct).trans (kept.trans
    (keyWord (headerFields ⟨5, by decide⟩).1 ⟨1, by decide⟩))

private theorem post_5_own16 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 16) =
      memReadU64 staged.mem ((infos[5]'(by decide)).ownerPtr + 16) := by
  have kept : ct.readU64 (cA 5 + 40 + 16) = fastCallee.readU64 (cA 5 + 40 + 16) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨5, by decide⟩ ⟨2, by decide⟩
  exact (read_5_own16 ct).trans (kept.trans
    (keyWord (headerFields ⟨5, by decide⟩).1 ⟨2, by decide⟩))

private theorem post_5_own24 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[5]'(by decide)).ownerPtr + 24) =
      memReadU64 staged.mem ((infos[5]'(by decide)).ownerPtr + 24) := by
  have kept : ct.readU64 (cA 5 + 40 + 24) = fastCallee.readU64 (cA 5 + 40 + 24) := by
    rw [u64_add_assoc]
    exact headerKept frame ⟨5, by decide⟩ ⟨3, by decide⟩
  exact (read_5_own24 ct).trans (kept.trans
    (keyWord (headerFields ⟨5, by decide⟩).1 ⟨3, by decide⟩))



private theorem lamportsCongr (orig prop : Ptr → UInt8) (inv : CpiInvocation)
    (xs : List CpiAccountInfo)
    (same : ∀ info ∈ xs, cpiMetaAllowsWrite orig inv info = true →
      memReadU64 prop info.lamportsPtr = memReadU64 orig info.lamportsPtr) :
    cpiLamportsSumDedup orig prop inv prop xs = cpiLamportsSumDedup orig prop inv orig xs := by
  induction xs with
  | nil => rfl
  | cons info rest ih =>
    have tail := ih fun i hi hw => same i (List.mem_cons_of_mem info hi) hw
    unfold cpiLamportsSumDedup
    cases hw : cpiMetaAllowsWrite orig inv info with
    | false => simpa only [hw, Bool.not_false, ↓reduceIte] using tail
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact tail
      · rw [same info (List.mem_cons_self ..) hw, tail]

private theorem growthZero (orig prop : Ptr → UInt8) (inv : CpiInvocation)
    (xs : List CpiAccountInfo)
    (same : ∀ info ∈ xs, cpiMetaAllowsWrite orig inv info = true →
      memEq32 orig info.ownerPtr inv.progKeyPtr = true →
      memReadU64 prop (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease orig prop inv xs = 0 := by
  induction xs with
  | nil => rfl
  | cons info rest ih =>
    have tail := ih fun i hi hw ho => same i (List.mem_cons_of_mem info hi) hw ho
    rw [cpiTotalDataIncrease, tail]
    cases hw : cpiMetaAllowsWrite orig inv info with
    | false => simp
    | true =>
      cases ho : memEq32 orig info.ownerPtr inv.progKeyPtr with
      | false => simp
      | true =>
        rw [same info (List.mem_cons_self ..) hw ho]
        simp



private theorem own0 : memEq32 staged.mem (infos[0]'(by decide)).ownerPtr inv.progKeyPtr =
    true :=
  (owned ⟨0, by decide⟩).trans (by decide +kernel)

private theorem own1 : memEq32 staged.mem (infos[1]'(by decide)).ownerPtr inv.progKeyPtr =
    true :=
  (owned ⟨1, by decide⟩).trans (by decide +kernel)

private theorem own3 : memEq32 staged.mem (infos[3]'(by decide)).ownerPtr inv.progKeyPtr =
    false :=
  (owned ⟨3, by decide⟩).trans (by decide +kernel)

private theorem own5 : memEq32 staged.mem (infos[5]'(by decide)).ownerPtr inv.progKeyPtr =
    false :=
  (owned ⟨5, by decide⟩).trans (by decide +kernel)

private theorem across3 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memEq32Across (commitCpiCalleeWritable staged.mem inv ct) staged.mem
      (infos[3]'(by decide)).ownerPtr (infos[3]'(by decide)).ownerPtr = true := by
  unfold memEq32Across
  have h0 := post_3_own0 frame
  have h8 := post_3_own8 frame
  have h16 := post_3_own16 frame
  have h24 := post_3_own24 frame
  simp only [UInt64.add_zero] at h0
  rw [h0, h8, h16, h24]
  simp only [beq_self_eq_true, Bool.and_self]

private theorem across5 {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    memEq32Across (commitCpiCalleeWritable staged.mem inv ct) staged.mem
      (infos[5]'(by decide)).ownerPtr (infos[5]'(by decide)).ownerPtr = true := by
  unfold memEq32Across
  have h0 := post_5_own0 frame
  have h8 := post_5_own8 frame
  have h16 := post_5_own16 frame
  have h24 := post_5_own24 frame
  simp only [UInt64.add_zero] at h0
  rw [h0, h8, h16, h24]
  simp only [beq_self_eq_true, Bool.and_self]

private theorem lamports {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    cpiLamportsSumDedup staged.mem (commitCpiCalleeWritable staged.mem inv ct) inv
      (commitCpiCalleeWritable staged.mem inv ct) inv.infos =
    cpiLamportsSumDedup staged.mem (commitCpiCalleeWritable staged.mem inv ct) inv staged.mem inv.infos := by
  apply lamportsCongr
  intro info member hw
  change info ∈ infos at member
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    have bound : i < 7 := hi
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact post_0_lam frame
  · exact post_1_lam frame
  · rw [wr2] at hw
    contradiction
  · exact post_3_lam frame
  · rw [wr4] at hw
    contradiction
  · exact post_5_lam frame
  · rw [wr6] at hw
    contradiction

private theorem writeback {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    cpiCommittedWritebackOk staged.mem (commitCpiCalleeWritable staged.mem inv ct) inv = true := by
  unfold cpiCommittedWritebackOk
  rw [lamports frame]
  simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro info member
  change info ∈ infos at member
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    have bound : i < 7 := hi
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [own0, Bool.or_true, Bool.true_or]
  · simp only [own1, Bool.or_true, Bool.true_or]
  · simp only [wr2, Bool.not_false, Bool.true_or]
  · rw [across3 frame]
    exact Bool.or_true _
  · simp only [wr4, Bool.not_false, Bool.true_or]
  · rw [across5 frame]
    exact Bool.or_true _
  · simp only [wr6, Bool.not_false, Bool.true_or]

private theorem lengths {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    cpiDataLensValid staged.mem (commitCpiCalleeWritable staged.mem inv ct) inv inv.infos = true := by
  unfold cpiDataLensValid
  rw [List.all_eq_true]
  intro info member
  change info ∈ infos at member
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    have bound : i < 7 := hi
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [wr0, own0, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have original : memReadU64 staged.mem ((infos[0]'hi).lamportsPtr + 8) =
        (infos[0]'hi).dataLen := slotLenInitial ⟨0, by decide⟩
    rw [post_0_infoLen frame, post_0_slotLen frame, original]
    have size : (infos[0]'hi).dataLen = 136 := rfl
    rw [size]
    decide +kernel
  · simp only [wr1, own1, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have original : memReadU64 staged.mem ((infos[1]'hi).lamportsPtr + 8) =
        (infos[1]'hi).dataLen := slotLenInitial ⟨1, by decide⟩
    rw [post_1_infoLen frame, post_1_slotLen frame, original]
    have size : (infos[1]'hi).dataLen = 976 := rfl
    rw [size]
    decide +kernel
  · simp only [wr2, Bool.not_false, Bool.true_or, ↓reduceIte]
  · simp only [own3, Bool.not_false, Bool.or_true, ↓reduceIte]
  · simp only [wr4, Bool.not_false, Bool.true_or, ↓reduceIte]
  · simp only [own5, Bool.not_false, Bool.or_true, ↓reduceIte]
  · simp only [wr6, Bool.not_false, Bool.true_or, ↓reduceIte]

private theorem lengthRead {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite)
    (info : CpiAccountInfo) (member : info ∈ inv.infos)
    (hw : cpiMetaAllowsWrite staged.mem inv info = true) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (info.infoPtr + 16) = info.dataLen := by
  change info ∈ infos at member
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    have bound : i < 7 := hi
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact post_0_infoLen frame
  · exact post_1_infoLen frame
  · rw [wr2] at hw
    contradiction
  · exact post_3_infoLen frame
  · rw [wr4] at hw
    contradiction
  · exact post_5_infoLen frame
  · rw [wr6] at hw
    contradiction

private theorem growth {ct : SvmState} (frame : MemStackOr fastCallee ct allWrite) :
    cpiTotalDataIncrease staged.mem (commitCpiCalleeWritable staged.mem inv ct) inv inv.infos = 0 :=
  growthZero _ _ _ _ fun info member hw _ => lengthRead frame info member hw


private theorem stackStage : staged.stackSp = 8589937320 := by
  run_tac kernelReflexivity



private theorem decode : inv = decodeCpiInvocation staged.mem 8589937320 8589937600 7 0 0
    staged.callerProgramId staged.txDataAllocated staged.callerSlotPrivileges := by
  have h := invEq.symm
  unfold invocation CpiCallArgs.inv call at h
  dsimp only at h
  rw [stackStage] at h
  exact h

/-- The actual staged linked-Core invocation passes every caller syscall guard. -/
theorem open_vault_linked_core_syscall_exists : ∃ t,
    sysInvokeSignedC 8589937320 8589937600 7 0 0 staged = .ok 0 t := by
  obtain ⟨ct, run, diff, frame⟩ := core_cert
  obtain ⟨t, success, _⟩ := linked_core_deposit_syscall_succeeds
    handler program resolveOk marshalFast run diff
    (by decide : (8589937320 : UInt64) ≠ 0)
    (Or.inr (by decide : (8589937600 : UInt64) ≠ 0)) (by decide) decode privileges accounts
    (by rw [baselineStage]
        simp)
    mode (writeback frame) (lengths frame)
    (by rw [growth frame]
        simp)
    (by rw [growth frame, allocationStage]
        decide)
  exact ⟨t, success⟩



private def tableModel (s : SvmState) (p : Ptr) : SvmState :=
  (((((((s.writeU64 (p + 0) dex).writeU64 (p + 8) vaultPfl).writeU64 (p + 16) depositor).writeU64 (p + 24)
      token).writeU64 (p + 32) mint).writeU64 (p + 40) dexVault).writeU64 (p + 48) tokProg)

private theorem table0 (s : SvmState) (p : Ptr) (bound : p.toNat + 56 < 2 ^ 64) :
    (tableModel s p).readU64 (p + 0) = dex := by
  unfold tableModel
  generalize hs1 : s.writeU64 (p + 0) dex = s1
  symm at hs1
  generalize hs2 : s1.writeU64 (p + 8) vaultPfl = s2
  symm at hs2
  generalize hs3 : s2.writeU64 (p + 16) depositor = s3
  symm at hs3
  generalize hs4 : s3.writeU64 (p + 24) token = s4
  symm at hs4
  generalize hs5 : s4.writeU64 (p + 32) mint = s5
  symm at hs5
  generalize hs6 : s5.writeU64 (p + 40) dexVault = s6
  symm at hs6
  generalize hs7 : s6.writeU64 (p + 48) tokProg = s7
  symm at hs7
  svm_frame_close

private theorem table1 (s : SvmState) (p : Ptr) (bound : p.toNat + 56 < 2 ^ 64) :
    (tableModel s p).readU64 (p + 8) = vaultPfl := by
  unfold tableModel
  generalize hs1 : s.writeU64 (p + 0) dex = s1
  symm at hs1
  generalize hs2 : s1.writeU64 (p + 8) vaultPfl = s2
  symm at hs2
  generalize hs3 : s2.writeU64 (p + 16) depositor = s3
  symm at hs3
  generalize hs4 : s3.writeU64 (p + 24) token = s4
  symm at hs4
  generalize hs5 : s4.writeU64 (p + 32) mint = s5
  symm at hs5
  generalize hs6 : s5.writeU64 (p + 40) dexVault = s6
  symm at hs6
  generalize hs7 : s6.writeU64 (p + 48) tokProg = s7
  symm at hs7
  svm_frame_close

private theorem table2 (s : SvmState) (p : Ptr) (bound : p.toNat + 56 < 2 ^ 64) :
    (tableModel s p).readU64 (p + 16) = depositor := by
  unfold tableModel
  generalize hs1 : s.writeU64 (p + 0) dex = s1
  symm at hs1
  generalize hs2 : s1.writeU64 (p + 8) vaultPfl = s2
  symm at hs2
  generalize hs3 : s2.writeU64 (p + 16) depositor = s3
  symm at hs3
  generalize hs4 : s3.writeU64 (p + 24) token = s4
  symm at hs4
  generalize hs5 : s4.writeU64 (p + 32) mint = s5
  symm at hs5
  generalize hs6 : s5.writeU64 (p + 40) dexVault = s6
  symm at hs6
  generalize hs7 : s6.writeU64 (p + 48) tokProg = s7
  symm at hs7
  svm_frame_close

private theorem table3 (s : SvmState) (p : Ptr) (bound : p.toNat + 56 < 2 ^ 64) :
    (tableModel s p).readU64 (p + 24) = token := by
  unfold tableModel
  generalize hs1 : s.writeU64 (p + 0) dex = s1
  symm at hs1
  generalize hs2 : s1.writeU64 (p + 8) vaultPfl = s2
  symm at hs2
  generalize hs3 : s2.writeU64 (p + 16) depositor = s3
  symm at hs3
  generalize hs4 : s3.writeU64 (p + 24) token = s4
  symm at hs4
  generalize hs5 : s4.writeU64 (p + 32) mint = s5
  symm at hs5
  generalize hs6 : s5.writeU64 (p + 40) dexVault = s6
  symm at hs6
  generalize hs7 : s6.writeU64 (p + 48) tokProg = s7
  symm at hs7
  svm_frame_close

private theorem table4 (s : SvmState) (p : Ptr) (bound : p.toNat + 56 < 2 ^ 64) :
    (tableModel s p).readU64 (p + 32) = mint := by
  unfold tableModel
  generalize hs1 : s.writeU64 (p + 0) dex = s1
  symm at hs1
  generalize hs2 : s1.writeU64 (p + 8) vaultPfl = s2
  symm at hs2
  generalize hs3 : s2.writeU64 (p + 16) depositor = s3
  symm at hs3
  generalize hs4 : s3.writeU64 (p + 24) token = s4
  symm at hs4
  generalize hs5 : s4.writeU64 (p + 32) mint = s5
  symm at hs5
  generalize hs6 : s5.writeU64 (p + 40) dexVault = s6
  symm at hs6
  generalize hs7 : s6.writeU64 (p + 48) tokProg = s7
  symm at hs7
  svm_frame_close

private theorem table5 (s : SvmState) (p : Ptr) (bound : p.toNat + 56 < 2 ^ 64) :
    (tableModel s p).readU64 (p + 40) = dexVault := by
  unfold tableModel
  generalize hs1 : s.writeU64 (p + 0) dex = s1
  symm at hs1
  generalize hs2 : s1.writeU64 (p + 8) vaultPfl = s2
  symm at hs2
  generalize hs3 : s2.writeU64 (p + 16) depositor = s3
  symm at hs3
  generalize hs4 : s3.writeU64 (p + 24) token = s4
  symm at hs4
  generalize hs5 : s4.writeU64 (p + 32) mint = s5
  symm at hs5
  generalize hs6 : s5.writeU64 (p + 40) dexVault = s6
  symm at hs6
  generalize hs7 : s6.writeU64 (p + 48) tokProg = s7
  symm at hs7
  svm_frame_close

private theorem table6 (s : SvmState) (p : Ptr) (bound : p.toNat + 56 < 2 ^ 64) :
    (tableModel s p).readU64 (p + 48) = tokProg := by
  unfold tableModel
  generalize hs1 : s.writeU64 (p + 0) dex = s1
  symm at hs1
  generalize hs2 : s1.writeU64 (p + 8) vaultPfl = s2
  symm at hs2
  generalize hs3 : s2.writeU64 (p + 16) depositor = s3
  symm at hs3
  generalize hs4 : s3.writeU64 (p + 24) token = s4
  symm at hs4
  generalize hs5 : s4.writeU64 (p + 32) mint = s5
  symm at hs5
  generalize hs6 : s5.writeU64 (p + 40) dexVault = s6
  symm at hs6
  generalize hs7 : s6.writeU64 (p + 48) tokProg = s7
  symm at hs7
  svm_frame_close




private theorem stagingInv {s t : SvmState} (room : MathSpecs.StackRoom s 1264) (run : stageDeposit s = .ok () t) :
    depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg 1000 s =
      (do
        let rc ← sysInvokeSignedC t.stackSp (t.stackSp + 280) 7 0 0
        SolanaM.require (rc == 0) rc) t := by
  have hroom := room.1
  have hi := room.2
  have views : ∀ a ∈ [dex, vaultPfl, depositor, token, mint, dexVault, tokProg],
      ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  unfold stageDeposit at run
  svm_symexec run using [metasFrame, infosFrame, LeanSVM.CPI.writeInstruction]
  all_goals try exact views
  all_goals try
    have tableSp : s₈.stackSp = accs := by
      simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    rw [tableSp] at halloc_1
    simp only [depositEntries, List.length_cons, List.length_nil, UInt64.toNat_add,
      ACC_MEM_LO, UInt64.reduceToNat]
    change s.stackSp.toNat ≤ 12884901888 at hi
    omega
  have tableSp : s₈.stackSp = accs := by
    simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  have metaBound : (buf + 40).toNat +
      16 * (depositEntries dex vaultPfl depositor token mint dexVault tokProg).length < 2 ^ 64 := by
    rw [tableSp] at halloc_1
    have top := accs.toNat_lt
    simp only [depositEntries, List.length_cons, List.length_nil, UInt64.toNat_add, UInt64.reduceToNat]
    omega
  have infoBound : (buf + 280).toNat +
      56 * [dex, vaultPfl, depositor, token, mint, dexVault, tokProg].length ≤ ACC_MEM_LO.toNat := by
    rw [tableSp] at halloc_1
    change s.stackSp.toNat ≤ 12884901888 at hi
    simp only [List.length_cons, List.length_nil, UInt64.toNat_add, ACC_MEM_LO, UInt64.reduceToNat]
    omega
  have spM := (writeMetasList_ok_spec _ _ _ _ metaBound hwriteMetasList).1
  have spI := (writeInfosList_ok_spec _ _ _ _ infoBound views hwriteInfosList).1
  have sp : t.stackSp = buf := by
    simp only [hs₁₈, hs₁₇, hs₁₆, hs₁₅, hs₁₄]
    change s₁₃.stackSp = buf
    rw [spI, spM]
    simp only [hs₁₁, hs₁₀, hs₉]
    rfl
  have tableEq : s₈ = tableModel s₁ accs := by
    simp only [tableModel, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂]
  have bound : accs.toNat + 56 < 2 ^ 64 := by
    have limit := s.stackSp.toNat_lt
    omega
  have t0 := table0 s₁ accs bound
  rw [← tableEq] at t0
  have t1 := table1 s₁ accs bound
  rw [← tableEq] at t1
  have t2 := table2 s₁ accs bound
  rw [← tableEq] at t2
  have t3 := table3 s₁ accs bound
  rw [← tableEq] at t3
  have t4 := table4 s₁ accs bound
  rw [← tableEq] at t4
  have t5 := table5 s₁ accs bound
  rw [← tableEq] at t5
  have t6 := table6 s₁ accs bound
  rw [← tableEq] at t6
  unfold depositTransferTail
  rw [bind_at ((stackAlloc_ok_iff ..).mpr ⟨haccs, hs₁⟩)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₂)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₃)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₄)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₅)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₆)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₇)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₈)]
  rw [deposit_cpi_body_shape, t0, t1, t2, t3, t4, t5, t6]
  unfold depositCpiBody
  simp only [bind_assoc]
  rw [bind_at ((stackAlloc_ok_iff ..).mpr ⟨hbuf, hs₉⟩)]
  rw [bind_at ((storeU8_ok_iff _ _ _ () _ _).mpr hs₁₀)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₁₁)]
  rw [bind_at hwriteMetasList, bind_at hwriteInfosList]
  unfold LeanSVM.CPI.writeInstruction
  simp only [bind_assoc]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₁₄)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₁₅)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₁₆)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₁₇)]
  rw [bind_at ((storeU64_ok_iff _ _ _ () _ _).mpr hs₁₈)]
  rw [sp]





private theorem transferTail_exists : ∃ t,
    depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg 1000 sPost = .ok () t := by
  obtain ⟨t, callRun⟩ := open_vault_linked_core_syscall_exists
  have stage : stageDeposit sPost = .ok () staged := stageRun
  have shape := stagingInv (by
    unfold MathSpecs.StackRoom
    decide +kernel) stage
  rw [stackStage] at shape
  simp only [UInt64.reduceAdd] at shape
  rw [shape]
  rw [bind_at callRun]
  exact ⟨t, rfl⟩



private def headerFlags : SolanaM Unit := do
  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup receipt
  PercolatorVault.requireNonDup depositor
  PercolatorVault.requireNonDup token
  PercolatorVault.requireNonDup dex
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup mint
  PercolatorVault.requireNonDup dexVault
  PercolatorVault.requireNonDup tokProg
  PercolatorVault.requireNonDup perc
  SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData

private def headerKeys : SolanaM Unit := do
  checkPvVault vault 17180008025
  SolanaM.require (← pubkeyEq perc.keyPtr (vault.dataPtr + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq dex.keyPtr (vault.dataPtr + PvOff.dex)) PErr.dexMismatch
  checkSplTokenProg tokProg

private def headerReceipt : SolanaM (UInt64 × UInt32) := do
  let amount ← loadU64 17180008016 1
  SolanaM.require (amount > 0) PErr.invalidParams
  SolanaM.require (← pubkeyEq receipt.ownerPtr 17180008025) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let magic ← loadU32 receipt.dataPtr PvRecOff.magic
  pure (amount, magic)

private def header : SolanaM (UInt64 × UInt32) := do
  headerFlags
  headerKeys
  headerReceipt

private theorem headerPure : PureM header := by
  haveI : SvmPeel.PureOp headerFlags := ⟨by
    unfold headerFlags PercolatorVault.requireNonDup
    try simp only [bind_assoc]
    try dsimp only
    repeat first
      | exact SvmPeel.PureOp.pureM
      | apply PureM.bind
      | intro
    ⟩
  haveI : SvmPeel.PureOp headerKeys := ⟨by
    unfold headerKeys checkPvVault checkSplTokenProg
    try simp only [bind_assoc]
    try dsimp only
    repeat first
      | exact SvmPeel.PureOp.pureM
      | apply PureM.bind
      | intro
    ⟩
  haveI : SvmPeel.PureOp headerReceipt := ⟨by
    unfold headerReceipt
    try simp only [bind_assoc]
    try dsimp only
    repeat first
      | exact SvmPeel.PureOp.pureM
      | apply PureM.bind
      | intro
    ⟩
  unfold header
  exact SvmPeel.PureOp.pureM

private theorem headerRun : header s0 = .ok (1000, MAGIC_PVREC) s0 := by
  apply pure_checked headerPure
  decide +kernel




private theorem bind_if {α β : Type} (c : Prop) [Decidable c]
    (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then (a >>= f) else (b >>= f) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

private def afterHeader (amount : UInt64) (magic : UInt32) : SolanaM Unit := do
  let ix : LeanSVM.ByteSlice := ⟨17180008016, 9⟩
  depositReceiptBranch vault receipt depositor magic
  let minSharesOut ← OracleAmmMatcher.ammOptIxU64 ix 17 9
  let curSlot ← PercolatorVault.getClockSlot
  let nMkts ← pvDepositMktCount vault.dataPtr vaultPfl 13
  let mCtx ← Percolator.Verify.TypedVaultAmmRewards.pvNavCtx nMkts perc
  let (totCap, navDep) ← loadFreshPvNav vault.dataPtr vaultPfl perc mCtx curSlot 1
  pvCheckDepositSpotAligned vault.dataPtr vaultPfl perc mCtx false
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  let depCap ← loadU64 vault.dataPtr PvOff.depositCap
  let postNav ← checkedAdd64 navDep amount
  if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded

  let totSh ← loadU64 vault.dataPtr PvOff.totalShares
  let (mintSh, newTotSh) ← if totSh == 0 then do
      let minDep ← loadU64 vault.dataPtr PvOff.minDeposit
      SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
      let tot ← checkedAdd64 navDep amount
      pure (amount - DEAD_PV_SHARES, tot)
    else do
      SolanaM.require (navDep > 0) PErr.nonzeroState
      let m ← Math.mulDiv64 amount totSh navDep
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 totSh m
      pure (m, tot)

  SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet

  pvApplyDepositReceipt receipt.dataPtr vault.dataPtr (magic != 0) curSlot amount mintSh newTotSh

  depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg amount

private theorem c0 : AccountView.nextCursor vault s0 = .ok receipt s0 := pricing.cursor

private theorem c1 : AccountView.nextCursor receipt s0 = .ok depositor s0 := pricing.cursor1

private theorem c2 : AccountView.nextCursor depositor s0 = .ok token s0 := pricing.cursor2

private theorem c3 : AccountView.nextCursor token s0 = .ok dex s0 := pricing.cursor3

private theorem c4 : AccountView.nextCursor dex s0 = .ok vaultPfl s0 := pricing.cursor4

private theorem c5 : AccountView.nextCursor vaultPfl s0 = .ok mint s0 := pricing.cursor5

private theorem c6 : AccountView.nextCursor mint s0 = .ok dexVault s0 := pricing.cursor6

private theorem c7 : AccountView.nextCursor dexVault s0 = .ok tokProg s0 := pricing.cursor7

private theorem c8 : AccountView.nextCursor tokProg s0 = .ok perc s0 := pricing.cursor8

private theorem handleShape : handleDepositVault ACC_MEM_LO s0 =
    (header >>= fun am => afterHeader am.1 am.2) s0 := by
  unfold handleDepositVault
  rw [bind_at pricing.parse]
  dsimp only [pricing]
  rw [bind_at (require_succeeds
    ((13 : UInt64) >= 10 && ((9 : UInt64) == 9 || (9 : UInt64) >= 17))
    Err.invalidInstructionData s0 (by decide))]
  rw [bind_at c0, bind_at c1, bind_at c2,
    bind_at c3, bind_at c4, bind_at c5,
    bind_at c6, bind_at c7, bind_at c8]
  simp only [header, headerFlags, headerKeys, headerReceipt, afterHeader, depositReceiptBranch,
    Percolator.Verify.TypedVaultAmmRewards.pvInitDepositReceipt,
    Percolator.Verify.TypedVaultAmmRewards.pvNavCtx,
    Percolator.Verify.TypedVaultAmmRewards.withNavCtx, depositTransferTail, bind_if, bind_assoc, pure_bind]




private theorem initialMagic : s0.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC := by
  decide +kernel

private theorem branchRun : depositReceiptBranch vault receipt depositor MAGIC_PVREC s0 = .ok () ready := by
  have h := pricing.receiptRun
  change depositReceiptBranch vault receipt depositor (s0.readU32 (receipt.dataPtr + PvRecOff.magic)) s0 =
    .ok () ready at h
  rw [initialMagic] at h
  exact h

private theorem clockRun : PercolatorVault.getClockSlot ready = .ok 100 clock := pricing.clockRun
private theorem countRun : pvDepositMktCount vault.dataPtr vaultPfl 13 clock = .ok 1 counted := pricing.countRun
private theorem contextRun : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx 1 perc counted = .ok mCtx pre :=
  pricing.contextRun
private theorem navRun : loadFreshPvNav vault.dataPtr vaultPfl perc mCtx 100 1 pre = .ok (1000, 1000) navOut :=
  pricing.navRun
private theorem spotRun : pvCheckDepositSpotAligned vault.dataPtr vaultPfl perc mCtx false navOut = .ok () aligned :=
  pricing.spotRun

private theorem capWord : aligned.readU64 (vault.dataPtr + PvOff.depositCap) = 0 := by decide +kernel
private theorem alignedSupply : aligned.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by
  decide +kernel

private theorem supplyWord : aligned.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := alignedSupply

private theorem capLoad : loadU64 vault.dataPtr PvOff.depositCap aligned = .ok 0 aligned := by
  change SvmStep.ok (aligned.readU64 (vault.dataPtr + PvOff.depositCap)) aligned = _
  rw [capWord]

private theorem supplyLoad : loadU64 vault.dataPtr PvOff.totalShares aligned = .ok 1000 aligned := by
  change SvmStep.ok (aligned.readU64 (vault.dataPtr + PvOff.totalShares)) aligned = _
  rw [supplyWord]

private theorem addRun (s : SvmState) : checkedAdd64 1000 1000 s = .ok 2000 s := by rfl

private theorem afterHeader_exists : ∃ t, afterHeader 1000 MAGIC_PVREC s0 = .ok () t := by
  obtain ⟨t, tailRun⟩ := transferTail_exists
  unfold afterHeader
  rw [bind_at branchRun]
  rw [bind_at (show OracleAmmMatcher.ammOptIxU64 ⟨17180008016, 9⟩ 17 9 ready = .ok 0 ready from rfl)]
  rw [bind_at clockRun, bind_at countRun, bind_at contextRun]
  rw [bind_at navRun]
  dsimp only
  rw [bind_at spotRun]
  rw [bind_at (require_succeeds ((1000 : UInt64) == 1000) PErr.nonzeroState aligned (by decide))]
  rw [bind_at capLoad, bind_at (addRun aligned)]
  simp only [show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte, pure_bind]
  rw [bind_at supplyLoad]
  simp only [show ((1000 : UInt64) == 0) = false from by decide, Bool.false_eq_true, ↓reduceIte]
  rw [bind_at (require_succeeds (decide ((1000 : UInt64) > 0)) PErr.nonzeroState aligned (by decide))]
  rw [bind_at mintRun]
  rw [bind_at (require_succeeds (decide ((1000 : UInt64) > 0)) PErr.invalidParams sPre (by decide))]
  rw [bind_at (addRun sPre)]
  rw [bind_at (require_succeeds (decide ((1000 : UInt64) >= 0)) VErr.minSharesNotMet sPre (by decide))]
  simp only [show (MAGIC_PVREC != (0 : UInt32)) = true from by decide]
  rw [bind_at receiptRun]
  exact ⟨t, tailRun⟩




private theorem opcodeWord : s0.readU8 (17180008016 + 0) = 2 := by decide +kernel

private theorem opcodeRun : loadU8 17180008016 0 s0 = .ok 2 s0 := by
  change SvmStep.ok (s0.readU8 (17180008016 + 0)) s0 = _
  rw [opcodeWord]

private theorem dispatchShape : PercolatorVault.dispatch ACC_MEM_LO s0 = handleDepositVault ACC_MEM_LO s0 := by
  unfold PercolatorVault.dispatch
  rw [bind_at pricing.parse]
  dsimp only [pricing]
  rw [bind_at (require_succeeds (decide ((9 : UInt64) >= 1)) Err.invalidInstructionData s0 (by decide))]
  rw [bind_at opcodeRun]
  simp only [show ((2 : UInt8) == 0) = false from by decide,
    show ((2 : UInt8) == 1) = false from by decide, show ((2 : UInt8) == 2) = true from by decide,
    Bool.false_eq_true, ↓reduceIte]

/-- The open-vault fixture constructively executes dispatch through its real linked Core CPI and exit. -/
theorem open_vault_deposit_dispatch_exists : ∃ s1, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1 := by
  obtain ⟨s1, afterRun⟩ := afterHeader_exists
  refine ⟨s1, ?_⟩
  rw [dispatchShape, handleShape, bind_at headerRun]
  exact afterRun

end Percolator.Verify.TypedVaultDepositWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultDepositWitness."
