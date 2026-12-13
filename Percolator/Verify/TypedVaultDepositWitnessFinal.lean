import Percolator.Verify.TypedVaultDepositWitness

/-!
A downstream no-dilution certificate for the serialized open-vault fixture.
Namespace aliases reuse the fixture's internal certificates and account image.
-/

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto

namespace Percolator.Verify.TypedVaultDepositWitnessFinal

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns ← getCurrNamespace
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "_private.Percolator.Verify.TypedVaultDepositNavPost.0." &&
        name.toString.endsWith ".dispatch_pricing_mint" then
      modifyEnv fun current => Lean.addAlias current (ns ++ `dispatch_pricing_mint) name
  let helpers :=
    ["percKey", "s0", "vault", "depositor", "token", "dex", "vaultPfl", "mint", "dexVault", "tokProg", "perc",
     "sPost", "prefixFrame", "staged", "call", "infos", "inv", "cSpecs", "wireMem", "stageWire", "cdex", "cpfl",
     "cowner", "ctoken", "cmint", "cvault", "ctp", "cix", "cpid", "cA", "account0", "account1", "account2",
     "account3", "account4", "account5", "account6", "handler", "program", "getMemBytes", "getLeBytes", "readByte",
     "addNat", "marshaledValid", "valid", "specAt", "nondup", "writable", "OutsideInfo", "oneReadOnly",
     "oneOutside", "oneLamRead", "oneOwnerByte", "expand", "programKey", "owned", "lamports", "aligned",
     "ownerInitial", "oneSlotLenWord", "readKeyByte", "fastCallee", "headerFields", "slotLenInitial", "receipt",
     "mkt", "pricing", "readLayout", "mintRun", "receiptRun", "scanInputs", "sPre", "supplyLayout", "navGeometry"]
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "_private.Percolator.Verify.TypedVaultDepositWitness.0." then
      let short := name.toString.splitOn "." |>.getLast!
      if helpers.contains short then
        modifyEnv fun current => Lean.addAlias current (ns ++ Name.mkSimple short) name

private theorem handlerPost : sPost.cpiHandler = s0.cpiHandler := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

private theorem linkedPost : sPost.linkedCalleeProgs = [pubkeyToBytes percKey] := by
  decide +kernel

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem marker {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) (i : Fin 7) :
    cs.readU8 (cA i.1) = ABI.nonDupMarker := by
  have h := hv.slotsValid i.1 i.isLt
  rw [ValidAccSlot, nondup i] at h
  exact h.1

private theorem slotLen {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) (i : Fin 7) :
    cs.readU64 (cA i.1 + 80) = (cSpecs[i.1]'i.isLt).dataLen := by
  have h := hv.slotsValid i.1 i.isLt
  rw [ValidAccSlot, nondup i] at h
  exact h.2.2.2.2.2.2.2.1

private theorem slotKey {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) (i : Fin 7) :
    accKey cs (cA i.1) = (cSpecs[i.1]'i.isLt).key := by
  have h := hv.slotsValid i.1 i.isLt
  rw [ValidAccSlot, nondup i] at h
  exact h.2.2.2.2.1

private theorem reqNondup {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) (i : Fin 7) :
    AccountView.requireNonDup (cA i.1) PErr.aliasedAccounts cs = .ok () cs := by
  unfold AccountView.requireNonDup
  rw [bind_at (show rawLoadU8 (cA i.1) cs = .ok (cs.readU8 (cA i.1)) cs from rfl)]
  rw [marker hv i]
  rfl

private theorem parsed {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) :
    Input.parse7 ACC_MEM_LO cs = .ok (cdex, cpfl, cowner, ctoken, cmint, cvault, ctp, cix, cpid) cs := by
  exact hv.parse7_valid (by decide)

private theorem unpacked {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) :
    Core.VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs =
      .ok (cdex, cpfl, cowner, ctoken, cmint, cvault, ctp, cix, cpid) cs := by
  unfold Core.VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
  simp only [bind_assoc]
  rw [bind_at (parsed hv)]
  dsimp only
  rw [← account0, ← account1, ← account2, ← account3, ← account4, ← account5, ← account6]
  rw [bind_at (reqNondup hv ⟨0, by decide⟩), bind_at (reqNondup hv ⟨1, by decide⟩),
    bind_at (reqNondup hv ⟨2, by decide⟩), bind_at (reqNondup hv ⟨3, by decide⟩),
    bind_at (reqNondup hv ⟨4, by decide⟩), bind_at (reqNondup hv ⟨5, by decide⟩),
    bind_at (reqNondup hv ⟨6, by decide⟩)]
  rfl

private def inputs {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9)
    (sp : cs.stackSp = STACK_MEM_HI) (op : cs.readU8 (cix.ptr + 0) = IxOp.depositCollateral) :
    CoreDepositInputs cs where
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
  parseIx := hv.parseIxOnly_valid
  opcode := op
  unpack := unpacked hv
  room := by
    unfold MathSpecs.StackRoom
    rw [sp]
    decide +kernel
  transfer := by
    constructor
    · decide +kernel
    · decide +kernel
    · exact slotKey hv ⟨6, by decide⟩
    · decide +kernel
    · have h : cs.readU64 (ctoken + ABI.accDataLenOffset) = 165 := slotLen hv ⟨3, by decide⟩
      rw [h]
      decide +kernel
    · decide +kernel
    · have h : cs.readU64 (cvault + ABI.accDataLenOffset) = 165 := slotLen hv ⟨5, by decide⟩
      rw [h]
      decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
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
  above := by
    rw [sp]
    decide +kernel
  avoid := by
    intro x hx dirty
    dsimp [AgaveAuto.transferWrites, SplTokenSpecs.SplTransferFootprintGen,
      inSpan, inSpanNat, cpfl, ctoken, cvault, AccountView.dataPtr, ABI.accDataOffset,
      PflOff.size, ABI.accLamportsOffset] at hx dirty
    rcases dirty with low | other
    · change x.toNat < 17179869184 at low
      omega
    · omega

private def infosAt (q : Ptr) : List CpiAccountInfo :=
  [⟨q + 0, 17179911168, 17179911232, 136, 17179911248, 17179911200, false, true⟩,
   ⟨q + 56, 17179921640, 17179921704, 976, 17179921720, 17179921672, false, true⟩,
   ⟨q + 112, 17179890328, 17179890392, 0, 17179890408, 17179890360, true, false⟩,
   ⟨q + 168, 17179900664, 17179900728, 165, 17179900744, 17179900696, false, true⟩,
   ⟨q + 224, 17179932952, 17179933016, 82, 17179933032, 17179932984, false, false⟩,
   ⟨q + 280, 17179943376, 17179943440, 165, 17179943456, 17179943408, false, true⟩,
   ⟨q + 336, 17179953880, 17179953944, 0, 17179953960, 17179953912, false, false⟩]
private theorem expectedActual (q : Ptr) :
    expectedCpiInfosList staged q [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] = infosAt q := by
  simp only [expectedCpiInfosList, expectedCpiInfo, infosAt, SvmState.readU64]
  rw [stageWire]
  simp only [List.cons.injEq, CpiAccountInfo.mk.injEq, u64_add_assoc, UInt64.reduceAdd,
    UInt64.add_zero]
  decide +kernel

private def HighAgree (s t : SvmState) : Prop :=
  ∀ p : Ptr, 17179890320 ≤ p.toNat → s.mem p = t.mem p

private theorem highWord {s t : SvmState} (agree : HighAgree s t) {p : Ptr}
    (lo : 17179890320 ≤ p.toNat) (nw : p.toNat + 8 < 2 ^ 64) : s.readU64 p = t.readU64 p :=
  readU64_eq_of_memEqRange (Nat.le_of_lt nw) fun x hx => agree x (Nat.le_trans lo hx.1)

private theorem highKey {s t : SvmState} (agree : HighAgree s t) {p : Ptr}
    (lo : 17179890320 ≤ p.toNat) (nw : p.toNat + 32 < 2 ^ 64) : readPubkey s p = readPubkey t p :=
  readPubkey_eq_of_memEqRange (Nat.le_of_lt nw) fun x hx => agree x (Nat.le_trans lo hx.1)

private theorem infoAgree {s t : SvmState} (agree : HighAgree s t) {acc : AccountView} {q : Ptr}
    (lo : 17179890320 ≤ acc.toNat) (nw : acc.toNat + 88 < 2 ^ 64) :
    expectedCpiInfo s q acc = expectedCpiInfo t q acc := by
  have field (off : Nat) (fit : off < 88) : (acc + UInt64.ofNat off).toNat = acc.toNat + off :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have lenAddr : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := field 80 (by decide)
  have sigAddr : (acc + ABI.accIsSignerOffset).toNat = acc.toNat + 1 := field 1 (by decide)
  have wrAddr : (acc + ABI.accIsWritableOffset).toNat = acc.toNat + 2 := field 2 (by decide)
  have len : s.readU64 (acc + ABI.accDataLenOffset) = t.readU64 (acc + ABI.accDataLenOffset) := by
    apply highWord agree
    · rw [lenAddr]
      omega
    · rw [lenAddr]
      omega
  have sg : s.mem (acc + ABI.accIsSignerOffset) = t.mem (acc + ABI.accIsSignerOffset) :=
    agree _ (by rw [sigAddr]
                omega)
  have wr : s.mem (acc + ABI.accIsWritableOffset) = t.mem (acc + ABI.accIsWritableOffset) :=
    agree _ (by rw [wrAddr]
                omega)
  unfold expectedCpiInfo
  rw [len, sg, wr]

private theorem infosAgree {s t : SvmState} (agree : HighAgree s t) (q : Ptr) :
    expectedCpiInfosList s q [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] =
      expectedCpiInfosList t q [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] := by
  simp only [expectedCpiInfosList]
  rw [infoAgree agree (acc := dex) (by decide) (by decide),
    infoAgree agree (acc := vaultPfl) (by decide) (by decide),
    infoAgree agree (acc := depositor) (by decide) (by decide),
    infoAgree agree (acc := token) (by decide) (by decide),
    infoAgree agree (acc := mint) (by decide) (by decide),
    infoAgree agree (acc := dexVault) (by decide) (by decide),
    infoAgree agree (acc := tokProg) (by decide) (by decide)]

private theorem actualHigh (p : Ptr) (above : 17179890320 ≤ p.toNat) : staged.mem p = s0.mem p := by
  rw [stageWire]
  unfold wireMem
  rw [ite_eq_left above]

private theorem tableHigh {table : SvmState} (frame : SymFrame (fun _ => False) sPost table) :
    HighAgree table staged := by
  intro p above
  have before : table.mem p = s0.mem p := by
    apply (prefixFrame.trans_false_right frame).mem
    rintro (low | rec | sh | dep)
    · change p.toNat < 8589938688 at low
      omega
    · change 17179879920 ≤ p.toNat ∧ p.toNat < 17179880072 at rec
      omega
    · change 17179869432 ≤ p.toNat ∧ p.toNat < 17179869440 at sh
      omega
    · change 17179869552 ≤ p.toNat ∧ p.toNat < 17179869560 at dep
      omega
  have actual : staged.mem p = s0.mem p := actualHigh p above
  exact before.trans actual.symm

private theorem wireHigh {table u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {es : List MetaEntry} {vs : List AccountView}
    (frame : SymFrame (fun _ => False) sPost table) (step : MathSpecs.StackStep sPost table 56)
    (spec : CpiInvokeSpec table u call program ix es vs) : HighAgree u staged := by
  intro p above
  have sp : table.stackSp.toNat ≤ 8589938688 := Nat.le_trans step.2 prefixFrame.spLe
  exact (spec.above p (by omega)).trans (tableHigh frame p above)

private def infoAt (q : Ptr) (i : Fin 7) : CpiAccountInfo :=
  { (infos[i.1]'i.isLt) with infoPtr := q + UInt64.ofNat (56 * i.1) }

private def metaAt (i : Fin 7) : CpiAccountMeta :=
  ⟨(infos[i.1]'i.isLt).keyPtr, (cSpecs[i.1]'i.isLt).isWritable != 0,
    (cSpecs[i.1]'i.isLt).isSigner != 0⟩

private theorem infosFn (q : Ptr) : infosAt q = List.ofFn (infoAt q) := by rfl

private theorem metasFn :
    expectedCpiMetasList (depositEntries dex vaultPfl depositor token mint dexVault tokProg) =
      List.ofFn metaAt := by rfl

private theorem keyActual (i : Fin 7) :
    memReadPubkey staged.mem (infos[i.1]'i.isLt).keyPtr = (cSpecs[i.1]'i.isLt).key :=
  congrArg SerializedAccSpec.key (specAt i).symm

private theorem infoKey {u : SvmState} (agree : HighAgree u staged) (q : Ptr) (i : Fin 7) :
    cpiInfoKey u.mem (infoAt q i) = (cSpecs[i.1]'i.isLt).key := by
  have lo : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).keyPtr.toNat := by decide +kernel
  have nw : ∀ i : Fin 7, (infos[i.1]'i.isLt).keyPtr.toNat + 32 < 2 ^ 64 := by decide +kernel
  exact (highKey agree (lo i) (nw i)).trans (keyActual i)

private theorem metaKey {u : SvmState} (agree : HighAgree u staged) (i : Fin 7) :
    cpiMetaKey u.mem (metaAt i) = (cSpecs[i.1]'i.isLt).key := infoKey agree 0 i

private theorem keysInject (i j : Fin 7) :
    (cSpecs[i.1]'i.isLt).key = (cSpecs[j.1]'j.isLt).key ↔ i = j :=
  (by decide +kernel : ∀ i j : Fin 7,
    (cSpecs[i.1]'i.isLt).key = (cSpecs[j.1]'j.isLt).key ↔ i = j) i j

private theorem infoKeysEq {u : SvmState} (agree : HighAgree u staged) (q : Ptr) :
    (infosAt q).map (cpiInfoKey u.mem) = List.ofFn (fun i : Fin 7 => (cSpecs[i.1]'i.isLt).key) := by
  rw [infosFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact infoKey agree q i

private theorem infoKeys {u : SvmState} (agree : HighAgree u staged) (q : Ptr) :
    ((infosAt q).map (cpiInfoKey u.mem)).Nodup := by
  rw [infoKeysEq agree q]
  decide +kernel

private theorem resolve {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt) :
    resolveCpiInfos u.mem inv = some (infosAt q) := by
  have keys : (List.ofFn metaAt).map (cpiMetaKey u.mem) = (infosAt q).map (cpiInfoKey u.mem) := by
    rw [infoKeysEq agree q, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact metaKey agree i
  unfold resolveCpiInfos
  rw [inf, metas, keys]
  exact cpi_resolveKeys_positional_of_nodup _ _ (infoKeys agree q)

private theorem anySelect {u : SvmState} (agree : HighAgree u staged) (q : Ptr) (i : Fin 7)
    (select : CpiAccountMeta → Bool) :
    (List.ofFn metaAt).any (fun m => select m && memEq32 u.mem (infoAt q i).keyPtr m.pubkeyPtr) =
      select (metaAt i) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, member, accepted⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    obtain ⟨selected, same⟩ := (Bool.and_eq_true _ _).mp accepted
    have key := (memEq32_iff_memReadPubkey ..).mp same
    change cpiInfoKey u.mem (infoAt q i) = cpiMetaKey u.mem (metaAt j) at key
    rw [infoKey agree, metaKey agree] at key
    have ij := (keysInject i j).mp key
    subst j
    exact selected
  · intro selected
    refine ⟨metaAt i, List.mem_ofFn.mpr ⟨i, rfl⟩, (Bool.and_eq_true _ _).mpr ⟨selected, ?_⟩⟩
    apply (memEq32_iff_memReadPubkey ..).mpr
    change cpiInfoKey u.mem (infoAt q i) = cpiMetaKey u.mem (metaAt i)
    rw [infoKey agree, metaKey agree]

private theorem metaIndex {u : SvmState} {inv : CpiInvocation}
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt) (i : Fin 7) :
    (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i.1]? = some (metaAt i) := by
  rw [metas]
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte]

private theorem infoIndex (q : Ptr) (i : Fin 7) : (infosAt q)[i.1]? = some (infoAt q i) := by
  rw [infosFn]
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte]

private theorem metaLookup {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt) (i : Fin 7) :
    cpiMetaInfo u.mem inv i.1 = some (infoAt q i) := by
  have hr := resolve agree q inf metas
  obtain ⟨hm, hmEq⟩ := List.getElem?_eq_some_iff.mp (metaIndex metas i)
  obtain ⟨hi, hiEq⟩ := List.getElem?_eq_some_iff.mp (infoIndex q i)
  have look := resolveCpiInfos_getElem hr hm hi
  rw [hmEq, hiEq] at look
  unfold cpiMetaInfo
  rw [metaIndex metas i]
  exact look

private theorem rights {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Fin 7) :
    CpiMetaSpec u.mem inv i.1 (metaAt i) (infoAt q i) := by
  obtain ⟨info, found, facts⟩ := resolveMeta priv (metaIndex metas i)
  have eq : info = infoAt q i := Option.some.inj (found.symm.trans (metaLookup agree q inf metas i))
  subst info
  exact facts

private theorem writeFlag {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Fin 7) :
    cpiMetaAllowsWrite u.mem inv (infoAt q i) = (metaAt i).isWritable := by
  cases h : (metaAt i).isWritable with
  | false =>
    unfold cpiMetaAllowsWrite
    rw [metas, anySelect agree q i (·.isWritable), h]
    simp only [ite_self]
  | true => exact (rights agree q inf metas priv i).writeAllowed h

private theorem signFlag {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Fin 7) :
    cpiMetaAllowsSign u.mem inv (infoAt q i) = (metaAt i).isSigner := by
  cases h : (metaAt i).isSigner with
  | false =>
    unfold cpiMetaAllowsSign
    rw [metas, anySelect agree q i (·.isSigner), h]
    simp only [Bool.and_false, ite_self]
  | true => exact (rights agree q inf metas priv i).signAllowed h

private theorem reflectSigner (mem : Ptr → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) :
    cpiMetaAllowsSign mem inv info = ((cpiCalleeAccSpec mem inv info).isSigner != 0) := by
  dsimp only [cpiCalleeAccSpec]
  generalize cpiMetaAllowsSign mem inv info = b
  cases b
  all_goals decide +kernel

private theorem oldSign (i : Fin 7) : cpiMetaAllowsSign staged.mem inv (infos[i.1]'i.isLt) = (metaAt i).isSigner := by
  rw [reflectSigner, ← specAt i]
  rfl

private theorem executable {u : SvmState} (agree : HighAgree u staged) (q : Ptr) (i : Fin 7) (inv : CpiInvocation) :
    (cpiCalleeAccSpec u.mem inv (infoAt q i)).isExecutable =
      (cpiCalleeAccSpec staged.mem inv (infos[i.1]'i.isLt)).isExecutable := by
  have low : ∀ i : Fin 7, 17179890320 ≤ ((infos[i.1]'i.isLt).keyPtr - ABI.accKeyOffset).toNat := by
    decide +kernel
  have low3 : ∀ i : Fin 7,
      17179890320 ≤ ((infos[i.1]'i.isLt).keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset).toNat := by
    decide +kernel
  have b0 := agree _ (low i)
  have b3 := agree _ (low3 i)
  unfold cpiCalleeAccSpec
  dsimp only [infoAt]
  rw [b0, b3]
  rfl

private theorem dupFalse (mem : Ptr → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) :
    (cpiCalleeAccSpec mem inv info).isDup = false := rfl

private theorem idxMarker (mem : Ptr → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) :
    (cpiCalleeAccSpec mem inv info).dupIdx = ABI.nonDupMarker := rfl

private theorem extSpec {a b : SerializedAccSpec}
    (dup : a.isDup = b.isDup) (idx : a.dupIdx = b.dupIdx)
    (sg : a.isSigner = b.isSigner) (wr : a.isWritable = b.isWritable)
    (ex : a.isExecutable = b.isExecutable) (key : a.key = b.key) (owner : a.owner = b.owner)
    (lam : a.lamports = b.lamports) (len : a.dataLen = b.dataLen) : a = b := by
  cases a
  cases b
  simp_all

private theorem specCongr {m n : Ptr → UInt8} {a b : CpiInvocation} {x y : CpiAccountInfo}
    (sg : cpiMetaAllowsSign m a x = cpiMetaAllowsSign n b y)
    (wr : cpiMetaAllowsWrite m a x = cpiMetaAllowsWrite n b y)
    (ex : (cpiCalleeAccSpec m a x).isExecutable = (cpiCalleeAccSpec n b y).isExecutable)
    (key : memReadPubkey m x.keyPtr = memReadPubkey n y.keyPtr)
    (own : memReadPubkey m x.ownerPtr = memReadPubkey n y.ownerPtr)
    (lam : memReadU64 m x.lamportsPtr = memReadU64 n y.lamportsPtr)
    (len : x.dataLen = y.dataLen) : cpiCalleeAccSpec m a x = cpiCalleeAccSpec n b y := by
  apply extSpec
  · rw [dupFalse, dupFalse]
  · rw [idxMarker, idxMarker]
  · dsimp only [cpiCalleeAccSpec]
    rw [sg]
  · dsimp only [cpiCalleeAccSpec]
    rw [wr]
  · exact ex
  · exact key
  · exact own
  · exact lam
  · exact len

private theorem specNormalized {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Fin 7) :
    cpiCalleeAccSpec u.mem inv (infoAt q i) = (cSpecs[i.1]'i.isLt) := by
  have sg := (signFlag agree q inf metas priv i).trans (oldSign i).symm
  have wr := (writeFlag agree q inf metas priv i).trans (writable i).symm
  have keyLo : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).keyPtr.toNat := by decide +kernel
  have keyNw : ∀ i : Fin 7, (infos[i.1]'i.isLt).keyPtr.toNat + 32 < 2 ^ 64 := by decide +kernel
  have ownLo : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).ownerPtr.toNat := by decide +kernel
  have ownNw : ∀ i : Fin 7, (infos[i.1]'i.isLt).ownerPtr.toNat + 32 < 2 ^ 64 := by decide +kernel
  have lamLo : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).lamportsPtr.toNat := by decide +kernel
  have lamNw : ∀ i : Fin 7, (infos[i.1]'i.isLt).lamportsPtr.toNat + 8 < 2 ^ 64 := by decide +kernel
  have key := highKey agree (keyLo i) (keyNw i)
  have own := highKey agree (ownLo i) (ownNw i)
  have lam := highWord agree (lamLo i) (lamNw i)
  have ex := executable agree q i inv
  exact (specCongr sg wr ex key own lam rfl).trans (specAt i).symm

private theorem specsFn : cSpecs = List.ofFn (fun i : Fin 7 => (cSpecs[i.1]'i.isLt)) := by rfl

private theorem normalized {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) : cpiCalleeAccSpecs u.mem inv = cSpecs := by
  unfold cpiCalleeAccSpecs
  rw [resolve agree q inf metas]
  dsimp only
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup _ _ _ (infoKeys agree q)]
  refine Eq.trans ?_ specsFn.symm
  rw [infosFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact specNormalized agree q inf metas priv i

private theorem wordFromBytes (mem : Ptr → UInt8) (p : Ptr) (v : UInt64)
    (bytes : ∀ k : Nat, k < 8 → mem (p + UInt64.ofNat k) = u64Byte v k) : memReadU64 mem p = v := by
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 8
  · rw [getMemBytes mem p 8 k hk, getLeBytes v k hk, bytes k hk]
  · rw [List.getElem?_eq_none (by
      change 8 ≤ k
      omega), List.getElem?_eq_none (by
      change 8 ≤ k
      omega)]

private theorem opcode {u cs : SvmState} {inv : CpiInvocation} {pid : Pubkey}
    (marshal : marshalCpiCalleeState pid u.mem inv = some cs)
    (specs : cpiCalleeAccSpecs u.mem inv = cSpecs) (len : inv.dataLen = 9)
    (bytes : memReadBytes u.mem inv.dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes 1000) :
    cs.readU8 (cix.ptr + 0) = IxOp.depositCollateral := by
  have head := congrArg (fun xs : List UInt8 => xs[0]?) bytes
  rw [getMemBytes u.mem inv.dataPtr 9 0 (by decide)] at head
  change some (u.mem (inv.dataPtr + 0)) = some IxOp.depositCollateral at head
  have source := Option.some.inj head
  have copy := marshalCpiCalleeState_ix_byte marshal (off := 0) (by
    rw [len]
    decide)
  rw [specs] at copy
  change cs.readU8 (cix.ptr + 0) = u.mem (inv.dataPtr + 0) at copy
  exact copy.trans source

private theorem wireAmount {u cs : SvmState} {inv : CpiInvocation} {pid : Pubkey}
    (marshal : marshalCpiCalleeState pid u.mem inv = some cs)
    (specs : cpiCalleeAccSpecs u.mem inv = cSpecs) (len : inv.dataLen = 9)
    (bytes : memReadBytes u.mem inv.dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes 1000) :
    cs.readU64 (cix.ptr + 1) = 1000 := by
  apply wordFromBytes
  intro k hk
  have head := congrArg (fun xs : List UInt8 => xs[k + 1]?) bytes
  rw [getMemBytes u.mem inv.dataPtr 9 (k + 1) (by omega)] at head
  change some (u.mem (inv.dataPtr + UInt64.ofNat (k + 1))) = (u64ToLeBytes 1000)[k]? at head
  rw [getLeBytes 1000 k hk] at head
  have source := Option.some.inj head
  have copy := marshalCpiCalleeState_ix_byte marshal (off := k + 1) (by
    rw [len]
    change k + 1 < 9
    omega)
  rw [specs] at copy
  change cs.mem (cix.ptr + UInt64.ofNat (k + 1)) = u.mem (inv.dataPtr + UInt64.ofNat (k + 1)) at copy
  have addr : cix.ptr + 1 + UInt64.ofNat k = cix.ptr + UInt64.ofNat (k + 1) := by
    simpa only [Nat.add_comm, show UInt64.ofNat 1 = (1 : UInt64) from rfl] using addNat cix.ptr 1 k
  rw [addr]
  exact copy.trans source

private def lay (table : SvmState) : CpiBufLayout :=
  depositLayout (table.stackSp - 1208) dex vaultPfl depositor token mint dexVault tokProg

private abbrev Wire (table u : SvmState) :=
  CpiInvokeSpec table u (lay table).call perc ⟨table.stackSp - 1208 + 1120, 9⟩
    (lay table).entries (lay table).views

private theorem wireInfos {table u : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (spec : Wire table u) : ((lay table).call.inv u).infos = infosAt (lay table).call.infosPtr := by
  exact spec.infos.trans ((infosAgree (tableHigh frame) _).trans (expectedActual _))

private theorem wireMetas {table u : SvmState} (spec : Wire table u) :
    decodeCpiMetas u.mem ((lay table).call.inv u).metasPtr ((lay table).call.inv u).metasLen.toNat =
      List.ofFn metaAt := spec.metas.trans metasFn

private theorem wireSpecs {table u : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true) :
    cpiCalleeAccSpecs u.mem ((lay table).call.inv u) = cSpecs :=
  normalized (wireHigh frame step spec) _ (wireInfos frame spec) (wireMetas spec) priv

private theorem infoBound {table u : SvmState} (spec : Wire table u) :
    (lay table).call.infosPtr.toNat + 392 ≤ STACK_MEM_HI.toNat := spec.infosEnd

private theorem readKeyState (s : SvmState) (p : Ptr) : readPubkey s p = memReadPubkey s.mem p := rfl

private theorem actualProgram : readPubkey staged perc.keyPtr = percKey := by
  have addr : inv.progKeyPtr = perc.keyPtr := rfl
  have key := programKey
  rw [addr] at key
  exact (readKeyState staged perc.keyPtr).trans key

private theorem tableProgram {table : SvmState} (frame : SymFrame (fun _ => False) sPost table) :
    accKey table perc = percKey := by
  have actual : readPubkey staged perc.keyPtr = percKey := actualProgram
  exact (highKey (tableHigh frame) (by decide) (by decide)).trans actual

private theorem tableHi {table : SvmState} (step : MathSpecs.StackStep sPost table 56) :
    table.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  Nat.le_trans (Nat.le_trans step.2 prefixFrame.spLe) (by decide)

private theorem linkedHandler {table u : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (tailMeta : SplTransport.TailMeta sPost table) (spec : Wire table u) :
    u.cpiHandler = calleeLinkedProgramCpiHandler (accKey table perc) Core.dispatch defaultCpiHandler := by
  rw [tableProgram frame]
  exact spec.handler.trans (tailMeta.1.trans handlerPost)

private theorem wireProgramKey {table u : SvmState} (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u) :
    memReadPubkey u.mem ((lay table).call.inv u).progKeyPtr = accKey table perc := by
  apply spec.programKey
  · constructor
    all_goals decide +kernel
  · exact tableHi step

private theorem wireProgram {table u : SvmState} (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u) :
    isProgInv (accKey table perc) u.mem ((lay table).call.inv u) :=
  (isProgInv_iff_readPubkey _ u _).mpr (wireProgramKey step spec)

private theorem mode {table u : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (cfg : CpiStaging.CfgKept sPost table)
    (stagedCfg : CpiStaging.CfgKept table u) (spec : Wire table u) :
    cpiModeOf u ((lay table).call.inv u) = .committed := by
  have key := (wireProgramKey step spec).trans (tableProgram frame)
  have bytes : memReadBytes u.mem ((lay table).call.inv u).progKeyPtr 32 = pubkeyToBytes percKey := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, key]
  unfold cpiModeOf
  rw [stagedCfg.2.2, cfg.2.2, linkedPost, bytes]
  decide +kernel

private theorem inputsFromWire {table u cs : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true)
    (bytes : memReadBytes u.mem ((lay table).call.inv u).dataPtr 9 =
      [IxOp.depositCollateral] ++ u64ToLeBytes 1000)
    (marshal : marshalCpiCalleeState (accKey table perc) u.mem ((lay table).call.inv u) = some cs) :
    ∃ I : CoreDepositInputs cs,
      I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((lay table).call.inv u)) 1 ∧
      cs.readU64 (I.ix.ptr + 1) = 1000 := by
  have specs := wireSpecs frame step spec priv
  have hv := marshaledValid marshal
  rw [specs, spec.dataLen] at hv
  have fields := marshalCpiCalleeState_fields marshal
  have op := opcode marshal specs spec.dataLen bytes
  have amount := wireAmount marshal specs spec.dataLen bytes
  refine ⟨inputs hv fields.2.2.1 op, ?_, amount⟩
  change cpfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((lay table).call.inv u)) 1
  rw [specs]
  exact account1.symm

private theorem infoAddr (q : Ptr) (j : Fin 7) (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) :
    ((infoAt q j).infoPtr + 16).toNat = q.toNat + 56 * j.1 + 16 := by
  have hi : STACK_MEM_HI.toNat = 12884901888 := rfl
  have first : (q + UInt64.ofNat (56 * j.1)).toNat = q.toNat + 56 * j.1 :=
    u64_add_ofNat_toNat_noWrap (by omega)
  change (q + UInt64.ofNat (56 * j.1) + 16).toNat = _
  rw [u64_add_toNat_noWrap (by
    rw [first]
    change q.toNat + 56 * j.1 + 16 < 2 ^ 64
    omega), first]
  rfl

private theorem infoLow {q p len : Ptr} {j : Fin 7} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (lo : STACK_MEM_HI.toNat ≤ p.toNat) : spansDisjoint ((infoAt q j).infoPtr + 16) 8 p len := by
  apply Or.inl
  rw [infoAddr q j bound]
  change q.toNat + 56 * j.1 + 16 + 8 ≤ p.toNat
  have hj := j.isLt
  omega

private def FixedOutside (info : CpiAccountInfo) (p len : Ptr) : Prop :=
  spansDisjoint info.ownerPtr 32 p len ∧ spansDisjoint (info.lamportsPtr + 8) 8 p len ∧
    spansDisjoint info.dataPtr info.dataLen p len ∧ spansDisjoint info.lamportsPtr 8 p len

private theorem headerFixed (q : Ptr) (j : Fin 7) (ne : j.1 ≠ 1) : FixedOutside (infoAt q j) vaultPfl 88 := by
  have h : ∀ j : Fin 7, j.1 ≠ 1 → FixedOutside (infos[j.1]'j.isLt) vaultPfl 88 := by
    unfold FixedOutside spansDisjoint
    decide +kernel
  exact h j ne

private theorem dataFixed (q : Ptr) (j : Fin 7) (ne : j.1 ≠ 1) :
    FixedOutside (infoAt q j) vaultPfl.dataPtr PflOff.size := by
  have h : ∀ j : Fin 7, j.1 ≠ 1 → FixedOutside (infos[j.1]'j.isLt) vaultPfl.dataPtr PflOff.size := by
    unfold FixedOutside spansDisjoint
    decide +kernel
  exact h j ne

private theorem outsideInfo {q p len : Ptr} {j : Fin 7} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (lo : STACK_MEM_HI.toNat ≤ p.toNat) (fixed : FixedOutside (infoAt q j) p len) :
    OutsideInfo (infoAt q j) p len :=
  ⟨fixed.1, infoLow bound lo, fixed.2.1, fixed.2.2.1, fixed.2.2.2⟩

private theorem headerOutside {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) (j : Fin 7) (ne : j.1 ≠ 1) :
    OutsideInfo (infoAt q j) vaultPfl 88 :=
  outsideInfo bound (by decide) (headerFixed q j ne)

private theorem dataOutside {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) (j : Fin 7) (ne : j.1 ≠ 1) :
    OutsideInfo (infoAt q j) vaultPfl.dataPtr PflOff.size :=
  outsideInfo bound (by decide) (dataFixed q j ne)

private theorem prefixFixed (q : Ptr) : FixedOutside (infoAt q ⟨1, by decide⟩) vaultPfl 40 := by
  change FixedOutside (infos[1]'(by decide)) vaultPfl 40
  unfold FixedOutside spansDisjoint
  decide +kernel

private theorem prefixOutside {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) :
    OutsideInfo (infoAt q ⟨1, by decide⟩) vaultPfl 40 :=
  outsideInfo bound (by decide) (prefixFixed q)

private def full (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) (q : Ptr) : Ptr → UInt8 :=
  commitOneCpiAccount mem inv ct (cA 6) (infoAt q ⟨6, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 5) (infoAt q ⟨5, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 4) (infoAt q ⟨4, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 3) (infoAt q ⟨3, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 2) (infoAt q ⟨2, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 1) (infoAt q ⟨1, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) (mem)))))))

private def model (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) (q : Ptr) : Ptr → UInt8 :=
  commitOneCpiAccount mem inv ct (cA 5) (infoAt q ⟨5, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 3) (infoAt q ⟨3, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 1) (infoAt q ⟨1, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) (mem))))

private theorem wireSpecsOf {mem : Ptr → UInt8} {inv : CpiInvocation} {q : Ptr}
    (res : resolveCpiInfos mem inv = some (infosAt q)) (specs : cpiCalleeAccSpecs mem inv = cSpecs) :
    cpiCalleeAccSpecsOf mem inv (infosAt q) = cSpecs := by
  unfold cpiCalleeAccSpecs at specs
  rw [res] at specs
  exact specs

private theorem wireFullEq {mem : Ptr → UInt8} {inv : CpiInvocation} {q : Ptr}
    (res : resolveCpiInfos mem inv = some (infosAt q)) (specs : cpiCalleeAccSpecs mem inv = cSpecs)
    (ct : SvmState) : commitCpiCalleeWritable mem inv ct = full mem inv ct q := by
  unfold commitCpiCalleeWritable
  rw [res]
  dsimp only
  rw [wireSpecsOf res specs]
  exact expand mem inv ct
    (infoAt q ⟨0, by decide⟩)
    (infoAt q ⟨1, by decide⟩)
    (infoAt q ⟨2, by decide⟩)
    (infoAt q ⟨3, by decide⟩)
    (infoAt q ⟨4, by decide⟩)
    (infoAt q ⟨5, by decide⟩)
    (infoAt q ⟨6, by decide⟩)
    (cSpecs[0]'(by decide))
    (cSpecs[1]'(by decide))
    (cSpecs[2]'(by decide))
    (cSpecs[3]'(by decide))
    (cSpecs[4]'(by decide))
    (cSpecs[5]'(by decide))
    (cSpecs[6]'(by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wireCommitEq {mem : Ptr → UInt8} {inv : CpiInvocation} {q : Ptr}
    (res : resolveCpiInfos mem inv = some (infosAt q)) (specs : cpiCalleeAccSpecs mem inv = cSpecs)
    (wr : ∀ i : Fin 7, cpiMetaAllowsWrite mem inv (infoAt q i) = (metaAt i).isWritable)
    (ct : SvmState) : commitCpiCalleeWritable mem inv ct = model mem inv ct q := by
  have ro2 : cpiMetaAllowsWrite mem inv (infoAt q ⟨2, by decide⟩) = false :=
    (wr ⟨2, by decide⟩).trans (by rfl)
  have ro4 : cpiMetaAllowsWrite mem inv (infoAt q ⟨4, by decide⟩) = false :=
    (wr ⟨4, by decide⟩).trans (by rfl)
  have ro6 : cpiMetaAllowsWrite mem inv (infoAt q ⟨6, by decide⟩) = false :=
    (wr ⟨6, by decide⟩).trans (by rfl)
  rw [wireFullEq res specs]
  unfold full
  rw [oneReadOnly ro6, oneReadOnly ro4, oneReadOnly ro2]
  rfl

private theorem nondupEq {xs : List SerializedAccSpec} (eq : xs = cSpecs) {j : Nat} {hj : j < xs.length} :
    (xs[j]'hj).isDup = false := by
  subst xs
  exact nondup ⟨j, hj⟩

private theorem atInfo (q : Ptr) (j : Fin 7) (hj : j.1 < (infosAt q).length) :
    ((infosAt q)[j.1]'hj) = infoAt q j := by
  apply Option.some.inj
  exact (List.getElem?_eq_getElem hj).symm.trans (infoIndex q j)

private theorem dataInside (off : Nat) (fit : off < PflOff.size.toNat) :
    inSpan vaultPfl.dataPtr PflOff.size (vaultPfl.dataPtr + UInt64.ofNat off) := by
  change vaultPfl.dataPtr.toNat ≤ _ ∧ _ < vaultPfl.dataPtr.toNat + PflOff.size.toNat
  have nw : vaultPfl.dataPtr.toNat + PflOff.size.toNat < 2 ^ 64 := by decide +kernel
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

private theorem selfLamSep (q : Ptr) : spansDisjoint (infoAt q ⟨1, by decide⟩).lamportsPtr 8
    vaultPfl.dataPtr PflOff.size := by
  change spansDisjoint (infos[1]'(by decide)).lamportsPtr 8 vaultPfl.dataPtr PflOff.size
  unfold spansDisjoint
  decide +kernel

private theorem laterStrong {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (j : Nat) (hj : j < (infosAt q).length) (after : 1 < j) (off : Nat) (fit : off < PflOff.size.toNat) :
    ¬ inSpanNat ((infosAt q)[j]'hj).ownerPtr 32 (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpanNat (((infosAt q)[j]'hj).infoPtr + 16) 8 (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpanNat (((infosAt q)[j]'hj).lamportsPtr + 8) 8 (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpanNat ((infosAt q)[j]'hj).dataPtr ((infosAt q)[j]'hj).dataLen.toNat
      (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpan ((infosAt q)[j]'hj).lamportsPtr 8 (vaultPfl.dataPtr + UInt64.ofNat off) := by
  have jlt : j < 7 := hj
  let jj : Fin 7 := ⟨j, jlt⟩
  rw [atInfo q jj hj]
  have out := dataOutside bound jj (by
    change j ≠ 1
    omega)
  have inside := dataInside off fit
  exact ⟨not_inSpan_of_spansDisjoint out.1 inside,
    not_inSpan_of_spansDisjoint out.2.1 inside,
    not_inSpan_of_spansDisjoint out.2.2.1 inside,
    not_inSpan_of_spansDisjoint out.2.2.2.1 inside,
    not_inSpan_of_spansDisjoint out.2.2.2.2 inside⟩

private def geometry {mem : Ptr → UInt8} {inv : CpiInvocation} {q : Ptr}
    (res : resolveCpiInfos mem inv = some (infosAt q)) (specs : cpiCalleeAccSpecs mem inv = cSpecs)
    (wr : cpiMetaAllowsWrite mem inv (infoAt q ⟨1, by decide⟩) = true)
    (owned : memEq32 mem (infoAt q ⟨1, by decide⟩).ownerPtr inv.progKeyPtr = true)
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) : PortfolioCommitGeometry mem inv vaultPfl where
  resolved := infosAt q
  resolve := res
  index := by
    change 1 < 7
    decide
  dataPtr := by rfl
  nonDup := nondupEq specs
  writable := wr
  owned := owned
  sourceBound := by
    change 17179921720 + 976 ≤ 2 ^ 64
    decide
  slotBound := by
    rw [specs]
    decide +kernel
  fit := by
    change 88 + 8 ≤ 976
    decide
  selfLam := by
    intro k hk
    change ¬ inSpan (infoAt q ⟨1, by decide⟩).lamportsPtr 8
      (vaultPfl.dataPtr + UInt64.ofNat (PflOff.capital.toNat + k))
    apply not_inSpan_of_spansDisjoint (selfLamSep q)
    apply dataInside
    change 88 + k < 976
    omega
  later := by
    intro j hj after _ _ k hk
    change ¬ inSpanNat ((infosAt q)[j]'hj).ownerPtr 32
        (vaultPfl.dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧ _
    exact laterStrong bound j hj after (PflOff.capital.toNat + k) (by
      change 88 + k < 976
      omega)
  allFit := by
    change 976 ≤ 976
    decide
  selfLamAll := by
    intro off fit
    change ¬ inSpan (infoAt q ⟨1, by decide⟩).lamportsPtr 8 (vaultPfl.dataPtr + UInt64.ofNat off)
    exact not_inSpan_of_spansDisjoint (selfLamSep q) (dataInside off fit)
  laterAll := by
    intro j hj after _ _ off fit
    change ¬ inSpanNat ((infosAt q)[j]'hj).ownerPtr 32 (vaultPfl.dataPtr + UInt64.ofNat off) ∧ _
    exact laterStrong bound j hj after off fit

private theorem addInside {p len : Ptr} (nw : p.toNat + len.toNat < 2 ^ 64) (k : Nat) (hk : k < len.toNat) :
    inSpan p len (p + UInt64.ofNat k) := by
  change p.toNat ≤ _ ∧ _ < p.toNat + len.toNat
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

private theorem offsetSplit (p : Ptr) (n a : Nat) (ha : a ≤ n) :
    p + UInt64.ofNat n = p + UInt64.ofNat a + UInt64.ofNat (n - a) := by
  rw [addNat, show a + (n - a) = n from by omega]

private theorem outsideByte {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot x p len : Ptr} {info : CpiAccountInfo}
    (out : OutsideInfo info p len) (inside : inSpan p len x) :
    commitOneCpiAccount orig inv ct slot info cur x = cur x :=
  oneOutside (not_inSpan_of_spansDisjoint out.1 inside)
    (not_inSpan_of_spansDisjoint out.2.1 inside)
    (not_inSpan_of_spansDisjoint out.2.2.1 inside)
    (not_inSpan_of_spansDisjoint out.2.2.2.1 inside)
    (not_inSpan_of_spansDisjoint out.2.2.2.2 inside)

private def inner (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) (q : Ptr) : Ptr → UInt8 :=
  commitOneCpiAccount mem inv ct (cA 1) (infoAt q ⟨1, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) mem)

private theorem outerEq (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) {q : Ptr}
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) (n : Nat) (hn : n < 88) :
    model mem inv ct q (vaultPfl + UInt64.ofNat n) = inner mem inv ct q (vaultPfl + UInt64.ofNat n) := by
  have inside := addInside (p := vaultPfl) (len := 88) (by decide) n hn
  unfold model inner
  rw [outsideByte (headerOutside bound ⟨5, by decide⟩ (by decide)) inside,
    outsideByte (headerOutside bound ⟨3, by decide⟩ (by decide)) inside]

private theorem headerPrefix (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) {q : Ptr}
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) (n : Nat) (hn : n < 40) :
    model mem inv ct q (vaultPfl + UInt64.ofNat n) = mem (vaultPfl + UInt64.ofNat n) := by
  rw [outerEq mem inv ct bound n (by omega)]
  unfold inner
  have inside40 := addInside (p := vaultPfl) (len := 40) (by decide) n hn
  have inside88 := addInside (p := vaultPfl) (len := 88) (by decide) n (by
    change n < 88
    omega)
  rw [outsideByte (prefixOutside bound) inside40,
    outsideByte (headerOutside bound ⟨0, by decide⟩ (by decide)) inside88]

private theorem ownerFixed (q : Ptr) :
    spansDisjoint ((infoAt q ⟨1, by decide⟩).lamportsPtr + 8) 8 (infoAt q ⟨1, by decide⟩).ownerPtr 32 ∧
    spansDisjoint (infoAt q ⟨1, by decide⟩).dataPtr (infoAt q ⟨1, by decide⟩).dataLen
      (infoAt q ⟨1, by decide⟩).ownerPtr 32 ∧
    spansDisjoint (infoAt q ⟨1, by decide⟩).lamportsPtr 8 (infoAt q ⟨1, by decide⟩).ownerPtr 32 := by
  change spansDisjoint ((infos[1]'(by decide)).lamportsPtr + 8) 8 (infos[1]'(by decide)).ownerPtr 32 ∧
    spansDisjoint (infos[1]'(by decide)).dataPtr (infos[1]'(by decide)).dataLen
      (infos[1]'(by decide)).ownerPtr 32 ∧
    spansDisjoint (infos[1]'(by decide)).lamportsPtr 8 (infos[1]'(by decide)).ownerPtr 32
  unfold spansDisjoint
  decide +kernel

private theorem owner (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) {q : Ptr}
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (wr : cpiMetaAllowsWrite mem inv (infoAt q ⟨1, by decide⟩) = true)
    (n : Nat) (lo : 40 ≤ n) (hi : n < 72) :
    model mem inv ct q (vaultPfl + UInt64.ofNat n) = ct.mem (cA 1 + UInt64.ofNat n) := by
  rw [outerEq mem inv ct bound n (by omega)]
  have addr : vaultPfl + UInt64.ofNat n =
      (infoAt q ⟨1, by decide⟩).ownerPtr + UInt64.ofNat (n - 40) := by
    change vaultPfl + UInt64.ofNat n = vaultPfl + UInt64.ofNat 40 + UInt64.ofNat (n - 40)
    exact offsetSplit _ _ _ lo
  have src : cA 1 + ABI.accOwnerOffset + UInt64.ofNat (n - 40) = cA 1 + UInt64.ofNat n := by
    change cA 1 + UInt64.ofNat 40 + UInt64.ofNat (n - 40) = cA 1 + UInt64.ofNat n
    exact (offsetSplit _ _ _ lo).symm
  have inside := addInside (p := (infoAt q ⟨1, by decide⟩).ownerPtr) (len := 32)
    (by
      change 17179921672 + 32 < 2 ^ 64
      decide) (n - 40) (by
      change n - 40 < 32
      omega)
  have fixed := ownerFixed q
  have low := infoLow (j := ⟨1, by decide⟩) (p := (infoAt q ⟨1, by decide⟩).ownerPtr) (len := 32)
    bound (by
      change STACK_MEM_HI.toNat ≤ (vaultPfl + 40).toNat
      decide)
  have byte := oneOwnerByte (ct := ct) (slot := cA 1)
    (cur := commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) mem)
    wr (show n - 40 < 32 from by omega) (by
      change 17179921672 + 32 ≤ 2 ^ 64
      decide)
    (not_inSpan_of_spansDisjoint low inside)
    (not_inSpan_of_spansDisjoint fixed.1 inside)
    (not_inSpan_of_spansDisjoint fixed.2.1 inside)
    (not_inSpan_of_spansDisjoint fixed.2.2 inside)
  unfold inner
  rw [addr]
  exact byte.trans (congrArg ct.mem src)

private theorem byteOfWord {m n : Ptr → UInt8} {p q : Ptr} (word : memReadU64 m p = memReadU64 n q)
    (k : Nat) (hk : k < 8) : m (p + UInt64.ofNat k) = n (q + UInt64.ofNat k) :=
  (readByte m p k hk).symm.trans ((congrArg (fun v => u64Byte v k) word).trans (readByte n q k hk))

private theorem headerLamports (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) {q : Ptr}
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (wr : cpiMetaAllowsWrite mem inv (infoAt q ⟨1, by decide⟩) = true)
    (n : Nat) (lo : 72 ≤ n) (hi : n < 80) :
    model mem inv ct q (vaultPfl + UInt64.ofNat n) = ct.mem (cA 1 + UInt64.ofNat n) := by
  rw [outerEq mem inv ct bound n (by omega)]
  have word := oneLamRead (ct := ct) (slot := cA 1)
    (cur := commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) mem)
    wr (by
      change 17179921704 + 8 ≤ 2 ^ 64
      decide)
  have byte := byteOfWord (n := ct.mem) word (n - 72) (by omega)
  have addr : vaultPfl + UInt64.ofNat n =
      (infoAt q ⟨1, by decide⟩).lamportsPtr + UInt64.ofNat (n - 72) := by
    change vaultPfl + UInt64.ofNat n = vaultPfl + UInt64.ofNat 72 + UInt64.ofNat (n - 72)
    exact offsetSplit _ _ _ lo
  have src : cA 1 + ABI.accLamportsOffset + UInt64.ofNat (n - 72) = cA 1 + UInt64.ofNat n := by
    change cA 1 + UInt64.ofNat 72 + UInt64.ofNat (n - 72) = cA 1 + UInt64.ofNat n
    exact (offsetSplit _ _ _ lo).symm
  unfold inner
  rw [addr]
  exact byte.trans (congrArg ct.mem src)

private theorem slotLength (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) {q : Ptr}
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (wr : cpiMetaAllowsWrite mem inv (infoAt q ⟨1, by decide⟩) = true)
    (n : Nat) (lo : 80 ≤ n) (hi : n < 88) :
    model mem inv ct q (vaultPfl + UInt64.ofNat n) = ct.mem (cA 1 + UInt64.ofNat n) := by
  rw [outerEq mem inv ct bound n hi]
  have word := oneSlotLenWord (ct := ct) (slot := cA 1)
    (cur := commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) mem)
    wr (by
      change 17179921712 + 8 ≤ 2 ^ 64
      decide) (by
      change spansDisjoint 17179921720 976 17179921712 8 ∧
        spansDisjoint 17179921704 8 17179921712 8
      unfold spansDisjoint
      decide +kernel)
  have byte := byteOfWord (n := ct.mem) word (n - 80) (by omega)
  have addr : vaultPfl + UInt64.ofNat n =
      (infoAt q ⟨1, by decide⟩).lamportsPtr + 8 + UInt64.ofNat (n - 80) := by
    change vaultPfl + UInt64.ofNat n = vaultPfl + UInt64.ofNat 80 + UInt64.ofNat (n - 80)
    exact offsetSplit _ _ _ lo
  have src : cA 1 + ABI.accDataLenOffset + UInt64.ofNat (n - 80) = cA 1 + UInt64.ofNat n := by
    change cA 1 + UInt64.ofNat 80 + UInt64.ofNat (n - 80) = cA 1 + UInt64.ofNat n
    exact (offsetSplit _ _ _ lo).symm
  unfold inner
  rw [addr]
  exact byte.trans (congrArg ct.mem src)

private theorem headerFacts {cs : SvmState}
    (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) (i : Fin 7) :
    readPubkey cs (cA i.1 + 40) = (cSpecs[i.1]'i.isLt).owner ∧
    cs.readU64 (cA i.1 + 72) = (cSpecs[i.1]'i.isLt).lamports ∧
    cs.readU64 (cA i.1 + 80) = (cSpecs[i.1]'i.isLt).dataLen := by
  have h := hv.slotsValid i.1 i.isLt
  rw [ValidAccSlot, nondup i] at h
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem readWordState (s : SvmState) (p : Ptr) :
    s.readU64 p = memReadU64 s.mem p := rfl

private theorem headerSource {table u cs : SvmState}
    (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true)
    (marshal : marshalCpiCalleeState (accKey table perc) u.mem ((lay table).call.inv u) = some cs)
    (n : Nat) (lo : 40 ≤ n) (hi : n < 88) :
    cs.mem (cA 1 + UInt64.ofNat n) = u.mem (vaultPfl + UInt64.ofNat n) := by
  have specs := wireSpecs frame step spec priv
  have hv := marshaledValid marshal
  rw [specs, spec.dataLen] at hv
  have h := headerFacts hv ⟨1, by decide⟩
  simp only [readWordState, readKeyState] at h
  have agree := wireHigh frame step spec
  by_cases own : n < 72
  · have source := highKey agree (p := vaultPfl + 40) (by decide) (by decide)
    simp only [readKeyState] at source
    have initial := ownerInitial ⟨1, by decide⟩
    change memReadPubkey staged.mem (vaultPfl + 40) = (cSpecs[1]'(by decide)).owner at initial
    have key : memReadPubkey cs.mem (cA 1 + 40) = memReadPubkey u.mem (vaultPfl + 40) :=
      h.1.trans (source.trans initial).symm
    rw [offsetSplit (cA 1) n 40 lo, offsetSplit vaultPfl n 40 lo]
    exact (readKeyByte cs.mem (cA 1 + 40) (n - 40) (by omega)).symm.trans
      ((congrArg (fun k => pubkeyByte k (n - 40)) key).trans
        (readKeyByte u.mem (vaultPfl + 40) (n - 40) (by omega)))
  · by_cases lam : n < 80
    · have source := highWord agree (p := vaultPfl + 72) (by decide) (by decide)
      simp only [readWordState] at source
      have initial := congrArg SerializedAccSpec.lamports (specAt ⟨1, by decide⟩).symm
      change memReadU64 staged.mem (vaultPfl + 72) = (cSpecs[1]'(by decide)).lamports at initial
      have word : memReadU64 cs.mem (cA 1 + 72) = memReadU64 u.mem (vaultPfl + 72) :=
        h.2.1.trans (source.trans initial).symm
      rw [offsetSplit (cA 1) n 72 (by omega), offsetSplit vaultPfl n 72 (by omega)]
      exact byteOfWord word (n - 72) (by omega)
    · have source := highWord agree (p := vaultPfl + 80) (by decide) (by decide)
      simp only [readWordState] at source
      have initial := slotLenInitial ⟨1, by decide⟩
      change memReadU64 staged.mem (vaultPfl + 80) = (cSpecs[1]'(by decide)).dataLen at initial
      have word : memReadU64 cs.mem (cA 1 + 80) = memReadU64 u.mem (vaultPfl + 80) :=
        h.2.2.trans (source.trans initial).symm
      rw [offsetSplit (cA 1) n 80 (by omega), offsetSplit vaultPfl n 80 (by omega)]
      exact byteOfWord word (n - 80) (by omega)

private theorem headerGeometry {table u : SvmState}
    (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true) :
    PortfolioHeaderGeometry u.mem ((lay table).call.inv u) vaultPfl (accKey table perc) := by
  have specs := wireSpecs frame step spec priv
  have agree := wireHigh frame step spec
  have res := resolve agree _ (wireInfos frame spec) (wireMetas spec)
  have wr := writeFlag agree _ (wireInfos frame spec) (wireMetas spec) priv
  constructor
  · rw [specs]
    unfold SpanValid
    decide +kernel
  · intro cs marshal n lo hi
    rw [specs]
    exact headerSource frame step spec priv marshal n lo hi
  · intro ct n hi
    rw [wireCommitEq res specs wr ct, specs]
    by_cases pref : n < 40
    · rw [ite_eq_left pref]
      exact headerPrefix _ _ _ (infoBound spec) n pref
    · rw [ite_eq_right pref]
      by_cases own : n < 72
      · exact owner _ _ _ (infoBound spec) (wr ⟨1, by decide⟩) n (by omega) own
      · by_cases lam : n < 80
        · exact headerLamports _ _ _ (infoBound spec) (wr ⟨1, by decide⟩) n (by omega) lam
        · exact slotLength _ _ _ (infoBound spec) (wr ⟨1, by decide⟩) n (by omega) hi
  · intro cs marshal I hp
    have hv := marshaledValid marshal
    rw [specs, spec.dataLen] at hv
    have eq := I.unpack.symm.trans (unpacked hv)
    simp only [SvmStep.ok.injEq, Prod.mk.injEq, and_true] at eq
    obtain ⟨hd, hf, ho, ht, hm, hvault, htp, hi, hpid⟩ := eq
    rw [hd, hf, ht, hvault]
    intro x hx dirty
    dsimp [WireAuto.CpiBufAuto.Avoids, AgaveAuto.transferWrites,
      SplTokenSpecs.SplTransferFootprintGen, inSpan, inSpanNat, cpfl, cdex, ctoken, cvault,
      AccountView.dataPtr, ABI.accDataOffset, ABI.accLamportsOffset, Dex.vaultBalanceOff,
      Dex.totalCapitalOff, PflOff.capital, PortfolioHeader.capitalOff, ACC_MEM_LO] at hx dirty
    omega

private theorem linked {table u : SvmState}
    (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56)
    (tailMeta : SplTransport.TailMeta sPost table)
    (cfg : CpiStaging.CfgKept sPost table) (stagedCfg : CpiStaging.CfgKept table u)
    (bytes : memReadBytes u.mem ((lay table).call.inv u).dataPtr 9 =
      [IxOp.depositCollateral] ++ u64ToLeBytes 1000)
    (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true) :
    ∃ I : LinkedCoreDepositInputs table u (lay table) perc vaultPfl 1000,
      I.index = 1 ∧ Nonempty (PortfolioCommitGeometry u.mem ((lay table).call.inv u) vaultPfl) ∧
      PortfolioHeaderGeometry u.mem ((lay table).call.inv u) vaultPfl (accKey table perc) := by
  have agree := wireHigh frame step spec
  have res := resolve agree _ (wireInfos frame spec) (wireMetas spec)
  have specs := wireSpecs frame step spec priv
  have wr := writeFlag agree _ (wireInfos frame spec) (wireMetas spec) priv ⟨1, by decide⟩
  have own : memEq32 u.mem (infoAt (lay table).call.infosPtr ⟨1, by decide⟩).ownerPtr
      ((lay table).call.inv u).progKeyPtr = true := by
    apply (memEq32_iff_memReadPubkey ..).mpr
    rw [wireProgramKey step spec, tableProgram frame]
    exact (highKey agree (p := vaultPfl + 40) (by decide) (by decide)).trans (ownerInitial ⟨1, by decide⟩)
  let G := geometry res specs wr own (infoBound spec)
  have windows : ∀ v ∈ (lay table).views, AccWindow v := by
    intro v hv
    change v ∈ [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor
    all_goals decide +kernel
  have idx : (expectedCpiMetasList (lay table).entries)[1]? =
      some (expectedCpiMeta vaultPfl 1 0) := by rfl
  have found := (spec.lookup_window (tableHi step) (windows vaultPfl (by simp [lay, depositLayout]))
    windows idx).symm.trans (metaLookup agree _ (wireInfos frame spec) (wireMetas spec) ⟨1, by decide⟩)
  have len : table.readU64 (vaultPfl + ABI.accDataLenOffset) = 976 := by
    exact (highWord (tableHigh frame) (by decide) (by decide)).trans (slotLenInitial ⟨1, by decide⟩)
  refine ⟨{
    handler := linkedHandler frame tailMeta spec
    program := wireProgram step spec
    window := windows vaultPfl (by simp [lay, depositLayout])
    windows := windows
    index := 1
    w := 1
    sg := 0
    infoPtr := (lay table).call.infosPtr + 56
    idx := idx
    found := ?_
    wnz := by decide
    committed := mode frame step cfg stagedCfg spec
    lenMax := by rw [len]
                 decide
    fit := by rw [len]
              decide
    capitalMem := by
      unfold WireAuto.CpiBufAuto.inAccMem
      decide +kernel
    geometry := G.toCollateralCommitGeometry
    inputs := fun cs marshal => inputsFromWire frame step spec priv bytes marshal
  }, rfl, ⟨G⟩, headerGeometry frame step spec priv⟩
  have actual := congrArg (fun xs : List CpiAccountInfo => xs[1]?)
    (expectedActual (lay table).call.infosPtr)
  change some (expectedCpiInfo staged ((lay table).call.infosPtr + 56) vaultPfl) =
    some (infoAt (lay table).call.infosPtr ⟨1, by decide⟩) at actual
  have target : infoAt (lay table).call.infosPtr ⟨1, by decide⟩ =
      expectedCpiInfo table ((lay table).call.infosPtr + 56) vaultPfl :=
    (Option.some.inj actual).symm.trans
      (infoAgree (tableHigh frame) (acc := vaultPfl) (q := (lay table).call.infosPtr + 56)
        (by decide) (by decide)).symm
  exact found.trans (congrArg some target)

private theorem amountRead : s0.readU64 (pricing.ix.ptr + 1) = 1000 := by decide +kernel
private theorem rawAmountRead : s0.readU64 (17180008016 + 1) = 1000 := by
  exact amountRead

private theorem sumWord : (1000 : UInt64) + 1000 = 2000 := by decide +kernel

private theorem natWord : (1000 : UInt64).toNat = 1000 := by decide +kernel

private theorem alignedSupply : pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by
  decide +kernel
private theorem initialSupply : s0.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by decide +kernel
private theorem initialCapital : s0.readU64 (vaultPfl.dataPtr + PflOff.capital) = 1000 := by decide +kernel

/-- Dispatch credits the open portfolio and satisfies all three no-dilution bounds. -/
theorem open_vault_deposit_dispatch_no_dilution_witness :
    ∃ s1 before after,
      PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1 ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 = .ok (1000, 1000) before ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s1 = .ok (2000, 2000) after ∧
      s1.readU64 (vault.dataPtr + PvOff.totalShares) = 2000 ∧
      s1.readU64 (vaultPfl.dataPtr + PflOff.capital) = 2000 ∧
      1000 * vaultNavNat s0 vaultPfl ≤ 1000 * (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ∧
      (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s1 vaultPfl ≥
        (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s0 vaultPfl ∧
      1000 * vaultNavNat s1 vaultPfl ≤ 1000 * (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat := by
  obtain ⟨s1, run⟩ := Percolator.Verify.TypedVaultDepositWitness.open_vault_deposit_dispatch_exists
  have mul : Math.mulDiv64 (s0.readU64 (pricing.ix.ptr + 1))
      (pricing.aligned.readU64 (pricing.vault.dataPtr + PvOff.totalShares)) pricing.nav pricing.aligned =
        .ok 1000 sPre := by
    change Math.mulDiv64 (s0.readU64 (pricing.ix.ptr + 1))
      (pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares)) 1000 aligned = .ok 1000 sPre
    rw [amountRead, alignedSupply]
    exact mintRun
  have applyRun : pvApplyDepositReceipt pricing.receipt.dataPtr pricing.vault.dataPtr
      (s0.readU32 (pricing.receipt.dataPtr + PvRecOff.magic) != 0) pricing.slot
      (s0.readU64 (pricing.ix.ptr + 1)) 1000
      (s0.readU64 (pricing.vault.dataPtr + PvOff.totalShares) + 1000) sPre = .ok () sPost := by
    change pvApplyDepositReceipt receipt.dataPtr vault.dataPtr true 100 1000 1000 2000 sPre = .ok () sPost
    exact receiptRun
  have callback : ∀ table u,
      SymFrame (fun _ => False) sPost table → MathSpecs.StackStep sPost table 56 →
      SplTransport.TailMeta sPost table → CpiStaging.CfgKept sPost table →
      CpiStaging.CfgKept table u →
      let L := depositLayout (table.stackSp - 1208)
        pricing.dex pricing.pfl pricing.depositor pricing.token pricing.mint pricing.dexVault pricing.tokProg
      memReadBytes u.mem (L.call.inv u).dataPtr 9 =
        [IxOp.depositCollateral] ++ u64ToLeBytes (s0.readU64 (pricing.ix.ptr + 1)) →
      CpiInvokeSpec table u L.call pricing.perc ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ _I : LinkedCoreDepositInputs table u L pricing.perc pricing.pfl (s0.readU64 (pricing.ix.ptr + 1)),
        Nonempty (PortfolioCommitGeometry u.mem (L.call.inv u) pricing.pfl) ∧
        PortfolioHeaderGeometry u.mem (L.call.inv u) pricing.pfl (accKey table pricing.perc) := by
    dsimp only [pricing]
    rw [rawAmountRead]
    intro table u frame step tailMeta cfg stagedCfg bytes spec priv
    obtain ⟨I, _, commit, header⟩ := linked frame step tailMeta cfg stagedCfg bytes spec priv
    exact ⟨I, commit, header⟩
  have transferred : depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg 1000
      sPost = .ok () s1 := by
    obtain ⟨_, m, total, mintState, postState, applied, transferred, kept, arithmetic⟩ :=
      dispatch_pricing_mint pricing (by decide +kernel) run readLayout (by decide) (by decide +kernel)
    obtain ⟨hmul, htotal, _, _, _⟩ := arithmetic (by
      change pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0
      rw [alignedSupply]
      decide)
    cases hmul.symm.trans mul
    have totalEq : total = s0.readU64 (pricing.vault.dataPtr + PvOff.totalShares) + (1000 : UInt64) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, ← htotal, Nat.mod_eq_of_lt total.toNat_lt]
    rw [totalEq] at applied
    have postEq : postState = sPost := (SvmStep.ok.inj (applied.symm.trans applyRun)).2
    rw [postEq] at transferred
    dsimp only [pricing] at transferred
    rw [rawAmountRead] at transferred
    exact transferred
  have afterRoom : MathSpecs.StackRoom s1 216 := by
    obtain ⟨table, u, _, step, _, _, spec, _, _⟩ :=
      deposit_tail_spec supplyLayout.room supplyLayout.nonzero supplyLayout.headers transferred
    have bound : MathSpecs.StackRoom sPost (216 + 56 + 1208) := by
      unfold MathSpecs.StackRoom
      decide +kernel
    have stack := spec.frame.stack
    constructor
    · have initialNeed := bound.1
      have lower := stack.1
      have tableLower := step.1
      omega
    · exact Nat.le_trans stack.2 (Nat.le_trans step.2 bound.2)
  have result := dispatch_spot_no_dilution_final_nav pricing
    (mkts := [mkt]) (by decide +kernel) run readLayout (by decide) (by decide +kernel)
    (by
      change pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0
      rw [alignedSupply]
      decide)
    mul applyRun supplyLayout callback navGeometry scanInputs
    (by
      unfold MathSpecs.StackRoom
      decide +kernel)
    afterRoom rfl (by decide +kernel) (by
      rw [amountRead]
      decide)
  obtain ⟨before, after, result⟩ := result
  refine ⟨s1, before, after, run, ?_⟩
  simpa only [pricing, rawAmountRead, initialSupply, initialCapital, sumWord, natWord] using result

end Percolator.Verify.TypedVaultDepositWitnessFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultDepositWitnessFinal."
