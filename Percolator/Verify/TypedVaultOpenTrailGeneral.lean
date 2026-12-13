import Percolator.Verify.TypedVaultOpenDelayedDischarge

/-!
General trailing-account serialization and the transaction Clock refinement for #120.

The Clock premise is a model boundary. Agave's `SyscallGetClockSysvar` reads
`invoke_context.environment_config.sysvar_cache().get_clock()` in `syscalls/src/sysvar.rs`.
The `EnvironmentConfig` holds a shared `&SysvarCache` in `program-runtime/src/invoke_context.rs`.
CPI changes the invocation frame, not that transaction environment.

In contrast, LeanSVM's `Verify/CalleeLink.lean`, `marshalCpiCalleeStateWith`, constructs a
fresh state without initializing `slot`. `Runtime.lean`, `sysGetClock`, reads `s.slot`.
Consequently raw marshaling supplies zero. The refinement below explicitly supplies the
transaction slot and preserves every other field. It does not identify raw marshaling
with a same-transaction Clock environment. In particular, the raw-zero obstruction in
`requested_delayed_open_op7_incompatible` is an omitted transaction-environment field in
`CalleeLink.lean`, not evidence of a protocol failure under Agave's shared Clock sysvar.
The theorem proves the slot component of this refinement, including Core's actual Clock read.
-/

namespace Percolator.Verify.TypedVaultOpenTrailGeneral

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge

/-- Caller-side serialization geometry. These hypotheses concern caller accounts only. -/
structure SerializedTrail (s : SvmState) (views : List AccountView) : Prop where
  headers : ∀ a ∈ views, inAccMem a 88
  unique : (views.map (accKey s)).Nodup
  bounds : ∀ a ∈ views,
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64
  lengths : ∀ a ∈ views, s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  disjoint : ∀ i j (hi : i < views.length) (hj : j < views.length), i ≠ j →
    (views[i].toNat + 88 + (s.readU64 (views[i] + ABI.accDataLenOffset)).toNat ≤ views[j].toNat ∨
      views[j].toNat + 88 + (s.readU64 (views[j] + ABI.accDataLenOffset)).toNat ≤ views[i].toNat)

private theorem expected_length (s : SvmState) (p : Ptr) (vs : List AccountView) :
    (expectedCpiInfosList s p vs).length = vs.length := by
  induction vs generalizing p with
  | nil => rfl
  | cons a vs ih =>
    simp only [expectedCpiInfosList, List.length_cons, ih]

private theorem expected_get (s : SvmState) (p : Ptr) (vs : List AccountView)
    (i : Nat) (hi : i < vs.length) :
    ∃ q, (expectedCpiInfosList s p vs)[i]'(by
      rw [expected_length]
      exact hi) = expectedCpiInfo s q vs[i] := by
  induction vs generalizing p i with
  | nil => simp at hi
  | cons a vs ih =>
    cases i with
    | zero => exact ⟨p, rfl⟩
    | succ i =>
      obtain ⟨q, eq⟩ := ih (p + 56) i (by simpa using hi)
      exact ⟨q, eq⟩

/-- Construct arbitrary `7 + k` CPI geometry directly from serialized caller accounts. -/
theorem transport_geometry_of_serialized {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : SerializedTrail s views)
    (order : entries.map (·.1) = views) (count : views.length ≤ 15) (nine : ix.len = 9)
    (programSpan : inAccMem program 88) :
    TrailCpiTransport u (call.inv u) views (accKey s program) := by
  obtain ⟨resolve, _, unique, len⟩ := trail_resolve_positional wire hi
    (fun a ha => AccWindow.of_inAccMem88 (h.headers a ha)) order h.unique
  change (call.inv u).infos.length = views.length at len
  have infos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr views := wire.infos
  have get (i : Nat) (ht : i < (call.inv u).infos.length) :
      ∃ q, (call.inv u).infos[i] = expectedCpiInfo s q (views[i]'(by omega)) := by
    have hh : i < views.length := by omega
    obtain ⟨q, eq⟩ := expected_get s call.infosPtr views i hh
    exact ⟨q, by simpa only [infos] using eq⟩
  have shape : ∀ i (ht : i < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[i]'ht) (views[i]'(by omega)) := by
    intro i ht
    obtain ⟨_, sh⟩ := expectedCpiInfosList_shape call.infosPtr views wire.infosEnd
      h.headers h.bounds i (by simpa only [infos] using ht)
    simpa only [infos] using sh
  refine ⟨?_, resolve, unique, by omega, wire.dataLen.trans nine, len, shape, ?_, ?_⟩
  · rw [isProgInv_iff_readPubkey, wire.programPtr]
    apply readPubkey_eq_of_memEqRange (Nat.le_of_lt (inAccMem_hdr_key programSpan).2)
    intro x hx
    exact wire.above x (by
      have lower := (inAccMem_hdr_key programSpan).1
      have := hx.1
      omega)
  · intro i j ht jt ne
    constructor
    · obtain ⟨q, eq⟩ := get i ht
      obtain ⟨r, er⟩ := get j jt
      rw [eq, er]
      exact h.disjoint i j (by omega) (by omega) ne
    · have d := expectedCpiInfosList_disjoint_ptrs (s := s) call.infosPtr views wire.infosEnd
      simpa only [infos] using d i j (by simpa only [infos] using ht)
        (by simpa only [infos] using jt) ne
  · intro i ht
    obtain ⟨q, eq⟩ := get i ht
    rw [eq]
    constructor
    · change s.readU64 (views[i] + ABI.accDataLenOffset) =
        u.readU64 (views[i] + ABI.accLamportsOffset + 8)
      rw [UInt64.add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
      symm
      apply readU64_eq_of_memEqRange
        (Nat.le_of_lt (inAccMem_hdr_dataLen (h.headers views[i] (List.getElem_mem (by omega)))).2)
      intro x hx
      exact wire.above x (by
        have lower := (inAccMem_hdr_dataLen (h.headers views[i] (List.getElem_mem (by omega)))).1
        have := hx.1
        omega)
    · exact h.lengths views[i] (List.getElem_mem (by omega))

/-- Account words in the marshaled callee are the caller's words before CPI stack setup. -/
theorem initial_word_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 8 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.readU64 ((calleeView u (call.inv u) i).dataPtr + off) =
      s.readU64 ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + off) := by
  have hv : i < views.length := by
    rw [← geom.lengthEq]
    exact ht
  have sh := geom.shape i ht
  have dp : (views[i]'(by omega)).dataPtr.toNat = views[i].toNat + 88 :=
    dataPtr_toNat_of_lt (by
      have := sh.accNW
      omega)
  have field : (views[i].dataPtr + off).toNat = views[i].toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by
      have := sh.accNW
      omega), dp]
  have rb := geom.initial_word marshal i ht off fit
  rw [memReadU64_eq_readU64 u] at rb
  refine rb.trans (readU64_eq_of_memEqRange (by
    rw [field]
    have := sh.accNW
    omega) ?_)
  intro x hx
  apply wire.above x
  have := sh.accLo
  have := hx.1
  rw [field] at this
  omega

/-- Marshaling and exact word transport for every `0 ≤ k ≤ 8`, including the flat count.
No positivity restriction from open-portfolio freshness is imposed on serialization. -/
theorem trail_transport_of_serialized {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {k : Nat}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : SerializedTrail s views)
    (order : entries.map (·.1) = views) (count : views.length = 7 + k)
    (eight : k ≤ 8) (nine : ix.len = 9)
    (programSpan : inAccMem program 88) :
    ∃ raw, marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw ∧
      TrailCpiTransport u (call.inv u) views (accKey s program) ∧
      (∀ i (ht : i < (call.inv u).infos.length) (off : UInt64),
        off.toNat + 8 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat →
        raw.readU64 ((calleeView u (call.inv u) i).dataPtr + off) =
          s.readU64 ((views[i]'(by
            have len := (trail_resolve_positional wire hi
              (fun a ha => AccWindow.of_inAccMem88 (h.headers a ha)) order h.unique).2.2.2
            omega)).dataPtr + off)) ∧
      (∀ t i (ht : i < (call.inv u).infos.length),
        cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[i]'ht) = true →
        ∀ off : UInt64, off.toNat + 8 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat →
        memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) t)
            (((call.inv u).infos[i]'ht).dataPtr + off) =
          t.readU64 ((calleeView u (call.inv u) i).dataPtr + off)) := by
  have geom := transport_geometry_of_serialized wire hi h order (by omega) nine programSpan
  obtain ⟨raw, marshal⟩ := geom.marshal_exists
  refine ⟨raw, marshal, geom, ?_, ?_⟩
  · intro i ht off fit
    exact initial_word_from_caller wire hi geom marshal i ht off fit
  · intro t i ht writable off fit
    rw [(geom.shape i ht).dataEq]
    exact geom.committed_word marshal i ht writable off fit

/-- Every byte of every trailing account is transported, including typed market and leg data. -/
theorem initial_byte_of_serialized {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i : Nat) (hi : i < inv.infos.length) (off : Nat)
    (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
    raw.mem ((calleeView u inv i).dataPtr + UInt64.ofNat off) =
      u.mem ((views[i]'(by
        rw [← geom.lengthEq]
        exact hi)).dataPtr + UInt64.ofNat off) := by
  have specs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [geom.resolve]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos geom.unique
  have nd : ((cpiCalleeAccSpecs u.mem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi)).isDup = false := by
    simp only [specs, List.getElem_map]
    rfl
  have byte := marshalCpiCalleeState_data_byte marshal geom.resolve hi nd fit
  simpa only [(geom.shape i hi).dataEq] using byte

/-- The additional live IM, locked-MM, and ACTIVE-market facts survive a vault prefix
when its write footprint avoids the portfolio, market data, and account headers. -/
theorem openLegFacts_mem_frame {s t : SvmState} {p progId slot : Ptr}
    {mkts : List AccountView} {W : Ptr → Prop}
    (facts : OpenLegFacts p progId slot mkts s) (frame : MemStackOr s t W)
    (legs : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (legClear : ∀ j : UInt64, j.toNat < 8 → Avoids (Core.Kernels.legPtrAt p j) Leg.size W)
    (headers : ∀ m ∈ mkts, inAccMem m 88)
    (headerClear : ∀ m ∈ mkts, Avoids m 88 W)
    (markets : ∀ m ∈ mkts, SpanValid m.dataPtr Market.size)
    (marketClear : ∀ m ∈ mkts, Avoids m.dataPtr Market.size W)
    (program : inAccMem progId 32) (programClear : Avoids progId 32 W) :
    OpenLegFacts p progId slot mkts t := by
  have pid : readPubkey t progId = readPubkey s progId :=
    readPubkey_outside_writes frame program programClear
  intro j hj
  have leg := Leg.read_eq_of_memStackOr (legs j hj) frame (legClear j hj)
  dsimp only
  rw [leg]
  rcases facts j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
  · exact Or.inl inactive
  · exact Or.inr (Or.inl flat)
  · right
    right
    refine ⟨m, hm, ?_⟩
    have market := Market.read_eq_of_memStackOr (markets m hm) frame (marketClear m hm)
    have hdr := HdrEq.of_avoids frame (headers m hm) (headerClear m hm)
    rw [market, hdr.key, hdr.owner, hdr.dataLen, pid]
    exact ⟨ne, key, own, sz, mag, rest⟩

/-- Open freshness has no zero-count instance. The zero-count execution must use the flat path. -/
theorem openPortfolioFresh_zero_false {s : SvmState} {p progId start slot : Ptr}
    {mkts : List AccountView} : ¬ OpenPortfolioFresh p progId start 0 slot mkts s := by
  intro h
  have bad := UInt64.lt_iff_toNat_lt.mp h.nonempty
  change 0 < 0 at bad
  omega

/-- The exact single-field same-transaction refinement. The restored state equality
specifies preservation of every field, including all account and instruction bytes.
This is conditional on the explicit transaction Clock injection, not on raw marshaling alone. -/
theorem coreDispatchAtSlot_of_sameTx_clock {caller callee : SvmState} {inv : CpiInvocation}
    {program : Pubkey} (marshal : marshalCpiCalleeState program caller.mem inv = some callee)
    (input : Ptr) :
    let injected := { callee with slot := caller.slot }
    callee.slot = 0 ∧ injected.slot = caller.slot ∧
      { injected with slot := callee.slot } = callee ∧ injected.mem = callee.mem ∧
      coreDispatchAtSlot caller.slot input callee = Core.dispatch input injected ∧
      (∀ p, injected.readU64 p = callee.readU64 p) ∧
      (∀ p n, memReadBytes injected.mem p n = memReadBytes callee.mem p n) ∧
      (∃ t, Core.Kernels.getClockSlot injected = .ok caller.slot t) := by
  have zero : callee.slot = 0 := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
    split at marshal
    · exact (congrArg SvmState.slot (Option.some.inj marshal)).symm
    · contradiction
  have stack := (marshalCpiCalleeState_fields marshal).2.2.1
  have clock : ∃ t, getClockSlotWithErr Err.invalidAccountData
      { callee with slot := caller.slot } = .ok caller.slot t := by
    refine ⟨_, (getClockSlotWithErr_ok_iff _ _ _ _ ?_ ?_ ?_).mpr ⟨rfl, rfl⟩⟩
    · change 41 ≤ callee.stackSp.toNat
      rw [stack]
      decide
    · change callee.stackSp.toNat < ACC_MEM_LO.toNat
      rw [stack]
      decide
    · change callee.stackSp.toNat % 8 = 0
      rw [stack]
      decide
  have same : Core.Kernels.getClockSlot = getClockSlotWithErr Err.invalidAccountData := by
    simp only [Core.Kernels.getClockSlot, getClockSlotWithErr, LeanSVM.getClock,
      LeanSVM.loadU64, UInt64.add_zero]
  refine ⟨zero, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  rw [same]
  exact clock

/-- Positional resolution makes every serialized callee slot a full account. -/
theorem callee_specs_of_transport {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (geom : TrailCpiTransport u inv views program) :
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
  unfold cpiCalleeAccSpecs
  rw [geom.resolve]
  exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos geom.unique

/-- The marshaled account header is described by its corresponding caller CPI info. -/
theorem callee_header_of_transport {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i : Nat) (hi : i < inv.infos.length) :
    raw.mem (calleeView u inv i) = ABI.nonDupMarker ∧
      accKey raw (calleeView u inv i) = memReadPubkey u.mem (inv.infos[i]'hi).keyPtr ∧
      accOwner raw (calleeView u inv i) = memReadPubkey u.mem (inv.infos[i]'hi).ownerPtr ∧
      raw.readU64 (calleeView u inv i + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen := by
  have h := (marshalCpiCalleeState_valid_input marshal).slotsValid i (by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hi)
  unfold ValidAccSlot at h
  have spec : ((cpiCalleeAccSpecs u.mem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi)) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [callee_specs_of_transport geom, List.getElem_map]
  rw [spec] at h
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- All account keys and owners are transported positionally, for any trailing count. -/
theorem callee_header_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (headers : ∀ a ∈ views, inAccMem a 88)
    (stack : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (i : Nat) (hi : i < (call.inv u).infos.length) :
    accKey raw (calleeView u (call.inv u) i) = accKey s (views[i]'(by
      rw [← geom.lengthEq]
      exact hi)) ∧
    accOwner raw (calleeView u (call.inv u) i) = accOwner s (views[i]'(by
      rw [← geom.lengthEq]
      exact hi)) ∧
    raw.readU64 (calleeView u (call.inv u) i + ABI.accDataLenOffset) =
      s.readU64 (views[i]'(by
        rw [← geom.lengthEq]
        exact hi) + ABI.accDataLenOffset) := by
  have hv : i < views.length := by
    rw [← geom.lengthEq]
    exact hi
  obtain ⟨q, info⟩ := expected_get s call.infosPtr views i hv
  have eq : (call.inv u).infos[i] = expectedCpiInfo s q views[i] := by
    simpa only [wire.infos] using info
  obtain ⟨_, key, owner, len⟩ := callee_header_of_transport geom marshal i hi
  rw [eq] at key owner len
  have hdr := headers views[i] (List.getElem_mem hv)
  refine ⟨key.trans ?_, owner.trans ?_, len⟩
  · change memReadPubkey u.mem (views[i] + ABI.accKeyOffset) = accKey s views[i]
    rw [memReadPubkey_eq_readPubkey u]
    apply readPubkey_eq_of_memEqRange (Nat.le_of_lt (inAccMem_hdr_key hdr).2)
    intro x hx
    exact wire.above x (by
      have := (inAccMem_hdr_key hdr).1
      have := hx.1
      omega)
  · change memReadPubkey u.mem (views[i] + ABI.accOwnerOffset) = accOwner s views[i]
    rw [memReadPubkey_eq_readPubkey u]
    apply readPubkey_eq_of_memEqRange (Nat.le_of_lt (inAccMem_hdr_owner hdr).2)
    intro x hx
    exact wire.above x (by
      have := (inAccMem_hdr_owner hdr).1
      have := hx.1
      omega)

/-- The serialized stride contains the complete original account and its header. -/
theorem callee_stride_of_transport {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program) (i : Nat) (hi : i < inv.infos.length) :
    88 + (inv.infos[i]'hi).dataLen.toNat ≤
      ((cpiCalleeAccSpecs u.mem inv)[i]'(by
        rw [cpiCalleeAccSpecs_length geom.resolve]
        exact hi)).stride.toNat := by
  have spec : ((cpiCalleeAccSpecs u.mem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi)) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [callee_specs_of_transport geom, List.getElem_map]
  rw [spec]
  have fit : (inv.infos[i]'hi).dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    have bound := UInt64.le_iff_toNat_le.mp (geom.originalLength i hi).2
    have maxLen : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    have round : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [maxLen] at bound
    rw [round]
    omega
  have stride := (accStride_bounds (inv.infos[i]'hi).dataLen fit).1
  change 88 + (inv.infos[i]'hi).dataLen.toNat ≤
    (((inv.infos[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat
  omega

/-- Every callee account lies in account memory, including the whole original data. -/
theorem calleeView_inAccMem {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i : Nat) (hi : i < inv.infos.length) :
    inAccMem (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen.toNat) := by
  have valid := marshalCpiCalleeState_valid_input marshal
  have hs : i < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hi
  have ptr : (calleeView u inv i).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs u.mem inv) i :=
    valid.accPtr_toNat (Nat.le_of_lt hs)
  have total := accOffsetNat_add_stride_le_total hs
  have stride := callee_stride_of_transport geom i hi
  have nowrap := valid.noWrap
  change STACK_MEM_HI.toNat ≤ (calleeView u inv i).toNat ∧ _
  have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

/-- Distinct callee accounts have disjoint full header-and-data windows. -/
theorem callee_disjoint {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length) (ne : i ≠ j) :
    spansDisjoint (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen)
      (calleeView u inv j) (88 + (inv.infos[j]'hj).dataLen) := by
  have eightyEight : (88 : UInt64).toNat = 88 := rfl
  have valid := marshalCpiCalleeState_valid_input marshal
  have is : i < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hi
  have js : j < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hj
  have disj := valid.slots_disjoint is js ne
  have si := callee_stride_of_transport geom i hi
  have sj := callee_stride_of_transport geom j hj
  have bi := calleeView_inAccMem geom marshal i hi
  have bj := calleeView_inAccMem geom marshal j hj
  have ei : (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      have := bi.2
      change (88 : UInt64).toNat + _ < 2 ^ 64
      rw [eightyEight]
      omega)
  have ej : (88 + (inv.infos[j]'hj).dataLen).toNat = 88 + (inv.infos[j]'hj).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      have := bj.2
      change (88 : UInt64).toNat + _ < 2 ^ 64
      rw [eightyEight]
      omega)
  change spansDisjoint (calleeView u inv i) _ (calleeView u inv j) _ at disj
  unfold spansDisjoint at disj ⊢
  rw [ei, ej]
  rcases disj with left | right
  · left
    omega
  · right
    omega

private theorem u64ToLeBytes_word_of_memReadBytes {mem : UInt64 → UInt8} {p : Ptr} {op : UInt8} {amt : UInt64}
    (h : memReadBytes mem p 9 = [op] ++ u64ToLeBytes amt) :
    mem p = op ∧ (∀ i : Nat, i < 8 → mem (p + 1 + UInt64.ofNat i) = u64Byte amt i) := by
  have h1 := memReadBytes_add mem p 1 8
  rw [show (1 + 8 : Nat) = 9 from rfl, h] at h1
  simp only [memReadBytes, List.singleton_append] at h1
  have hOp : mem p = op := ((List.cons.inj h1).1).symm
  have hTail : memReadBytes mem (p + 1) 8 = u64ToLeBytes amt := by
    have hR := ((List.cons.inj h1).2).symm
    exact hR
  rw [memReadBytes_8_eq_u64ToLeBytes] at hTail
  have hAmt : memReadU64 mem (p + 1) = amt := u64ToLeBytes_injective hTail
  refine ⟨hOp, fun i hi => ?_⟩
  rw [← hAmt]
  have hBytes := memReadBytes_8_eq_u64ToLeBytes mem (p + 1)
  have hIdx := congrArg (·[i]?) hBytes
  have hByteAt : (memReadBytes mem (p + 1) 8)[i]? = some (mem (p + 1 + UInt64.ofNat i)) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [memReadBytes]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
    · simp [memReadBytes, u64_add_assoc]
  have hU64At : (u64ToLeBytes (memReadU64 mem (p + 1)))[i]? = some (u64Byte (memReadU64 mem (p + 1)) i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rw [hByteAt, hU64At] at hIdx
  exact Option.some.inj hIdx

private theorem readU64_of_u64Byte (cs : SvmState) (p v : UInt64)
    (hb : ∀ i : Nat, i < 8 → cs.mem (p + UInt64.ofNat i) = u64Byte v i) :
    cs.readU64 p = v := by
  rw [← memReadU64_eq_readU64 cs]
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes]
  have h0 : cs.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : cs.mem (p + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : cs.mem (p + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : cs.mem (p + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : cs.mem (p + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : cs.mem (p + 5) = u64Byte v 5 := hb 5 (by decide)
  have h6 : cs.mem (p + 6) = u64Byte v 6 := hb 6 (by decide)
  have h7 : cs.mem (p + 7) = u64Byte v 7 := hb 7 (by decide)
  simp [memReadBytes, u64ToLeBytes, u64_add_assoc, u64Byte, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Marshaling preserves the opcode and amount for an arbitrary resolved trailing count. -/
theorem callee_ix_read {calleeId : Pubkey} {u cs : SvmState} {inv : CpiInvocation}
    {op : UInt8} {amount : UInt64}
    (hIx9 : inv.dataLen = 9)
    (hBytes : memReadBytes u.mem inv.dataPtr 9 = [op] ++ u64ToLeBytes amount)
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs) :
    let cIxPtr := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8
    cs.readU8 cIxPtr = op ∧ cs.readU64 (cIxPtr + 1) = amount := by
  intro cIxPtr
  obtain ⟨hOp, hAmtB⟩ := u64ToLeBytes_word_of_memReadBytes hBytes
  have hB0 : cs.mem cIxPtr = op := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) (by
        rw [hIx9]
        decide)
    have hZ : (UInt64.ofNat 0) = 0 := rfl
    simp only [hZ, u64_add_0] at h
    exact h.trans hOp
  have hHv := marshalCpiCalleeState_valid_input hM
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) :=
    hHv.accPtr_toNat (Nat.le_refl _)
  have hNoW := hHv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hCIxNW : cIxPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 := by
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat = _
    rw [u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)) (b := 8)
      (by
          rw [hAfter, h8]
          omega), hAfter, h8]
  have hCIx1NW : (cIxPtr + 1).toNat = cIxPtr.toNat + 1 := u64_add_toNat_noWrap (by
      rw [hCIxNW, h1]
      omega)
  have h9 : (9 : UInt64).toNat = 9 := rfl
  rw [hIx9, h9] at hNoW
  have hByteAmt : ∀ i : Nat, i < 8 → cs.mem (cIxPtr + 1 + UInt64.ofNat i) = u64Byte amount i := by
    intro i hi
    have hD : cIxPtr + 1 + UInt64.ofNat i = cIxPtr + UInt64.ofNat (1 + i) := by
      refine UInt64.toNat_inj.mp ?_
      rw [u64_add_ofNat_toNat_noWrap (by
          rw [hCIx1NW, hCIxNW]
          omega), hCIx1NW,
        u64_add_ofNat_toNat_noWrap (by
            rw [hCIxNW]
            omega)]
      omega
    rw [hD]
    have hB := marshalCpiCalleeState_ix_byte hM (off := 1 + i) (by
        rw [hIx9]
        omega)
    have hS : inv.dataPtr + UInt64.ofNat (1 + i) = inv.dataPtr + 1 + UInt64.ofNat i := by
      refine UInt64.toNat_inj.mp ?_
      have hU0 : (1 : UInt64) + UInt64.ofNat i = UInt64.ofNat (1 + i) := by
        refine UInt64.toNat_inj.mp ?_
        simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 1 + i < 2 ^ 64)]
      rw [← hU0, u64_add_assoc]
    rw [hS] at hB
    exact hB.trans (hAmtB i hi)
  exact ⟨hB0, readU64_of_u64Byte cs (cIxPtr + 1) amount hByteAmt⟩

/-- The outer Core dispatch parser follows directly from the generic marshaling theorem. -/
theorem parseInput_marshalCpiCalleeState {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) :
    Input.parseIxOnly ACC_MEM_LO raw =
      .ok (UInt64.ofNat inv.infos.length, calleeView u inv 0, calleeIx u inv, calleeProgram u inv) raw := by
  have parsed := (marshalCpiCalleeState_valid_input marshal).parseIxOnly_valid
  simpa only [cpiCalleeAccSpecs_length geom.resolve] using parsed

/-- The fresh callee stack has the full room used by the open-leg Core proof. -/
theorem callee_stack_room {u raw : SvmState} {inv : CpiInvocation} {program : Pubkey}
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) :
    MathSpecs.StackRoom raw 1024 ∧ raw.stackSp.toNat % 8 = 0 := by
  have stack := (marshalCpiCalleeState_fields marshal).2.2.1
  unfold MathSpecs.StackRoom
  rw [stack]
  decide

/-- The strict Core parser accepts every nonduplicate marshaled `7 + k` layout. -/
theorem parseStrict7Trail_marshalCpiCalleeState {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (seven : 7 ≤ inv.infos.length) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts raw =
      .ok (calleeView u inv 0, calleeView u inv 1, calleeView u inv 2,
        calleeView u inv 3, calleeView u inv 4, calleeView u inv 5,
        calleeView u inv 6, calleeView u inv 7, UInt64.ofNat (inv.infos.length - 7),
        calleeIx u inv, calleeProgram u inv) raw := by
  have valid := marshalCpiCalleeState_valid_input marshal
  have len := cpiCalleeAccSpecs_length geom.resolve
  have bounded : inv.infos.length < 2 ^ 64 := by
    have := geom.count
    omega
  have number : UInt64.ofNat (cpiCalleeAccSpecs u.mem inv).length =
      UInt64.ofNat inv.infos.length := by rw [len]
  have ge : decide (UInt64.ofNat inv.infos.length ≥ 7) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
    exact seven
  have sub : UInt64.ofNat inv.infos.length - 7 = UInt64.ofNat (inv.infos.length - 7) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
      exact seven)]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : inv.infos.length - 7 < 2 ^ 64)]
    rfl
  have first : Input.firstAccount ACC_MEM_LO = calleeView u inv 0 := by
    unfold Input.firstAccount calleeView accPtr
    cases cpiCalleeAccSpecs u.mem inv with
    | nil => rfl
    | cons a rest => rfl
  have nd (i : Nat) (hi : i < 7) :
      AccountView.requireNonDup (calleeView u inv i) PErr.aliasedAccounts raw = .ok () raw := by
    exact (AccountView.requireNonDup_ok_iff ..).mpr
      ⟨(callee_header_of_transport geom marshal i (by omega)).1, rfl⟩
  unfold parseStrict7Trail Input.numAccounts
  refine TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.numAccsEq.symm, rfl⟩) ?_
  rw [number]
  refine TypedInsWithdrawExists.bind_step (TypedInsWithdrawExists.guard ge) ?_
  rw [first]
  refine TypedInsWithdrawExists.bind_step (valid.nextCursor_at (by omega : 0 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
  refine TypedInsWithdrawExists.bind_step (valid.nextCursor_at (by omega : 1 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
  refine TypedInsWithdrawExists.bind_step (valid.nextCursor_at (by omega : 2 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
  refine TypedInsWithdrawExists.bind_step (valid.nextCursor_at (by omega : 3 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
  refine TypedInsWithdrawExists.bind_step (valid.nextCursor_at (by omega : 4 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
  refine TypedInsWithdrawExists.bind_step (valid.nextCursor_at (by omega : 5 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
  refine TypedInsWithdrawExists.bind_step (valid.nextCursor_at (by omega : 6 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
  rw [sub]
  have skip := valid.skipAccounts_valid 7 (by omega)
  rw [len] at skip
  refine TypedInsWithdrawExists.bind_step skip ?_
  refine TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.ixLenEq.symm, rfl⟩) ?_
  refine TypedInsWithdrawExists.bind_step (nd 0 (by decide)) ?_
  refine TypedInsWithdrawExists.bind_step (nd 1 (by decide)) ?_
  refine TypedInsWithdrawExists.bind_step (nd 2 (by decide)) ?_
  refine TypedInsWithdrawExists.bind_step (nd 3 (by decide)) ?_
  refine TypedInsWithdrawExists.bind_step (nd 4 (by decide)) ?_
  refine TypedInsWithdrawExists.bind_step (nd 5 (by decide)) ?_
  refine TypedInsWithdrawExists.bind_step (nd 6 (by decide)) ?_
  rfl

/-- Header-preserving caller writes preserve the complete serialization geometry. -/
theorem SerializedTrail.mem_frame {s t : SvmState} {views : List AccountView} {W : Ptr → Prop}
    (h : SerializedTrail s views) (frame : MemStackOr s t W)
    (clear : ∀ a ∈ views, Avoids a 88 W) : SerializedTrail t views := by
  have hdr (a : AccountView) (ha : a ∈ views) : HdrEq s t a :=
    HdrEq.of_avoids frame (h.headers a ha) (clear a ha)
  have keys : views.map (accKey t) = views.map (accKey s) := by
    apply List.map_congr_left
    intro a ha
    exact (hdr a ha).key
  refine ⟨h.headers, ?_, ?_, ?_, ?_⟩
  · rw [keys]
    exact h.unique
  · intro a ha
    rw [(hdr a ha).dataLen]
    exact h.bounds a ha
  · intro a ha
    rw [(hdr a ha).dataLen]
    exact h.lengths a ha
  · intro i j hi hj ne
    rw [(hdr views[i] (List.getElem_mem hi)).dataLen,
      (hdr views[j] (List.getElem_mem hj)).dataLen]
    exact h.disjoint i j hi hj ne

/-- Every marshaled data byte comes from the original caller, before CPI buffer construction. -/
theorem initial_byte_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : Nat)
    (fit : off < ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.mem ((calleeView u (call.inv u) i).dataPtr + UInt64.ofNat off) =
      s.mem ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + UInt64.ofNat off) := by
  have hv : i < views.length := by
    rw [← geom.lengthEq]
    exact ht
  have sh := geom.shape i ht
  have dp : (views[i]'hv).dataPtr.toNat = views[i].toNat + 88 :=
    dataPtr_toNat_of_lt (by
      have := sh.accNW
      omega)
  have ptr : (views[i].dataPtr + UInt64.ofNat off).toNat = views[i].toNat + 88 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by
      rw [dp]
      have := sh.accNW
      omega), dp]
  refine (initial_byte_of_serialized geom marshal i ht off fit).trans (wire.above _ ?_)
  rw [ptr]
  have := sh.accLo
  omega

private theorem bytes_eq_of_offsets {mem₁ mem₂ : UInt64 → UInt8} {p q : Ptr} {n : Nat}
    (h : ∀ i, i < n → mem₁ (p + UInt64.ofNat i) = mem₂ (q + UInt64.ofNat i)) :
    memReadBytes mem₁ p n = memReadBytes mem₂ q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at first
    simp only [memReadBytes, first, List.cons.injEq, true_and]
    apply ih
    intro i hi
    have add (r : Ptr) : r + 1 + UInt64.ofNat i = r + UInt64.ofNat (i + 1) := by
      rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat i), ← UInt64.add_assoc]
      rfl
    rw [add, add]
    exact h (i + 1) (by omega)

/-- Arbitrary bounded data slices relocate byte-for-byte, independently of the trailing count. -/
theorem initial_bytes_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off n : Nat)
    (fit : off + n ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    memReadBytes raw.mem ((calleeView u (call.inv u) i).dataPtr + UInt64.ofNat off) n =
      memReadBytes s.mem ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + UInt64.ofNat off) n := by
  apply bytes_eq_of_offsets
  intro j hj
  have add (p : Ptr) : p + UInt64.ofNat off + UInt64.ofNat j = p + UInt64.ofNat (off + j) := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]
  rw [add, add]
  exact initial_byte_from_caller wire hi geom marshal i ht (off + j) (by omega)

/-- The typed four-byte fields used by Core and SPL relocate from the caller. -/
theorem initial_u32_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 4 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.readU32 ((calleeView u (call.inv u) i).dataPtr + off) =
      s.readU32 ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + off) := by
  have bytes := initial_bytes_from_caller wire hi geom marshal i ht off.toNat 4 fit
  simp only [UInt64.ofNat_toNat, memReadBytes_4_eq_u32ToLeBytes] at bytes
  exact u32ToLeBytes_injective bytes

/-- Embedded data pubkeys relocate just like header keys, at every bounded data offset. -/
theorem initial_pubkey_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 32 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    readPubkey raw ((calleeView u (call.inv u) i).dataPtr + off) =
      readPubkey s ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + off) := by
  have bytes := initial_bytes_from_caller wire hi geom marshal i ht off.toNat 32 fit
  simp only [UInt64.ofNat_toNat, memReadBytes_32_eq_pubkeyToBytes] at bytes
  exact pubkeyToBytes_injective bytes

/-- A writable positional meta and successful privilege validation grant effective write access. -/
theorem meta_write_of_resolved {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (priv : cpiPrivilegesValid u.mem inv = true)
    (i : Nat) (hi : i < inv.infos.length)
    (hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length)
    (writable : ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable = true)
    (key : (inv.infos[i]'hi).keyPtr =
      ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr) :
    cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true := by
  obtain ⟨_, _, _, nonzero, resolved, res, check⟩ := (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
  have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
  subst resolved
  have caller := (check i hm hi).1
  simp only [writable, Bool.not_true, Bool.false_or] at caller
  have ml : inv.metasLen ≠ 0 := by
    intro zero
    simp only [zero] at hm
    change i < 0 at hm
    omega
  have mp := nonzero ml
  have any : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isWritable && memEq32 u.mem (inv.infos[i]'hi).keyPtr m.pubkeyPtr) = true := by
    apply List.any_eq_true.mpr
    refine ⟨_, List.getElem_mem hm, ?_⟩
    simp only [writable, key, memEq32, beq_self_eq_true, Bool.true_and]
  have zl : (inv.metasLen == 0) = false := Bool.eq_false_iff.mpr (fun h => ml (beq_iff_eq.mp h))
  have zp : (inv.metasPtr == 0) = false := Bool.eq_false_iff.mpr (fun h => mp (beq_iff_eq.mp h))
  unfold cpiMetaAllowsWrite
  simp only [caller, Bool.not_true, zl, zp,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, any]

/-- The actual vault CPI grants all three payment/gate writes for any trailing-market count. -/
theorem payment_writable_of_transport {s u : SvmState} {a : Accs} {mkts : List AccountView}
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (i : Nat) (hi : i <
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length)
    (selected : i = 1 ∨ i = 3 ∨ i = 5) :
    cpiMetaAllowsWrite u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos[i]'hi)
      = true := by
  let inv := (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) := wire.metas
  have hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    rcases selected with rfl | rfl | rfl
    all_goals simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]
  change cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true
  apply meta_write_of_resolved (inv := inv) geom priv i hi hm
  · simp only [metas]
    rcases selected with rfl | rfl | rfl
    all_goals rfl
  · have key : (inv.infos[i]'hi).keyPtr =
        (WViews a mkts)[i]'(by
          rw [← geom.lengthEq]
          exact hi) + ABI.accKeyOffset := (geom.shape i hi).keyEq
    simp only [metas, key]
    rcases selected with rfl | rfl | rfl
    all_goals rfl

/-- All payment-access fields follow from caller lengths and the actual writable CPI metas. -/
theorem payment_access_of_transport {s u : SvmState} {a : Accs} {mkts : List AccountView}
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (geometry : VtGeomTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts) :
    TrailPaymentAccess u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) := by
  have seven : 7 ≤
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    rw [geom.lengthEq]
    simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨seven, payment_writable_of_transport wire geom priv, ?_, ?_, ?_⟩
  all_goals
    simp only [wire.infos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero,
      expectedCpiInfo, WViews, vtViewsTrail, List.cons_append, List.nil_append]
  · exact geometry.pFit
  · exact geometry.dFit
  · exact geometry.vFit

open LeanSVM.Verify.MathSpecs

/-- Caller account data for a nonempty trailing Op 7 invocation. The SPL record is
read in the caller address space with Core's program identity and token interpreter. -/
structure GeneralOp7TrailHyps (s : SvmState) (a : Accs) (mkts : List AccountView)
    (amount : UInt64) : Prop where
  nonempty : 1 ≤ mkts.length
  eight : mkts.length ≤ 8
  linked : ∃ fallback, s.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback
  room : StackRoom s 2000
  serialized : SerializedTrail s (WViews a mkts)
  program : inAccMem a.percProg 88
  headerClear : ∀ v ∈ a.percProg :: WViews a mkts, Avoids v 88 (Wall a)
  dataClear : ∀ v ∈ WViews a mkts,
    Avoids v.dataPtr (s.readU64 (v + ABI.accDataLenOffset)) (Wall a)
  spl : CoreSplFacts
    { s with
      cpiHandler := defaultCpiHandler
      callerProgramId := pubkeyToBytes (accKey s a.percProg)
      linkedCalleeProgs := [] }
    a.dex a.tokProg a.dexVault a.mint a.destTok amount
  positive : amount > 0
  dexOwner : accOwner s a.dex = accKey s a.percProg
  dexLength : s.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (a.dex.dataPtr + DexOff.magic) = MAGIC_DEX
  portfolioOwner : accOwner s a.vaultPfl = accKey s a.percProg
  portfolioLength : s.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size
  portfolioMagic : s.readU32 (a.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO
  portfolioDex : accKey s a.dex = readPubkey s (a.vaultPfl.dataPtr + PflOff.dex)
  portfolioAuthority : accKey s a.vaultAuthPda = readPubkey s (a.vaultPfl.dataPtr + PflOff.owner)
  capital : amount.toNat ≤ (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat
  totalCapital : amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.totalCapital)).toNat
  vaultBalance : amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.vaultBalance)).toNat
  noOverflow : (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
    (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64
  five : 5 * (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤
    (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
      (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat
  marketLengths : ∀ m ∈ mkts, s.readU64 (m + ABI.accDataLenOffset) = Market.size
  fresh : OpenLegFacts a.vaultPfl.dataPtr (a.percProg + ABI.accKeyOffset) s.slot mkts s

/-- Caller freshness survives the vault prefix and positional callee serialization. -/
theorem callee_fresh_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {call : CpiCallArgs}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (wire : CpiInvokeSpec P u call a.percProg ix entries (WViews a mkts))
    (geom : TrailCpiTransport u (call.inv u) (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem (call.inv u) = some cs) :
    let inv := call.inv u
    OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
      (UInt64.ofNat (inv.infos.length - 7)) { cs with slot := P.slot }.slot
      (calleeMarkets u inv) { cs with slot := P.slot } := by
  let inv := call.inv u
  let t := { cs with slot := P.slot }
  change TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  change OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
    (UInt64.ofNat (inv.infos.length - 7)) t.slot (calleeMarkets u inv) t
  have viewsLen := geom.lengthEq
  have len : inv.infos.length = 7 + mkts.length := by
    rw [geom.lengthEq]
    simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
  have bounded : mkts.length < 2 ^ 64 := by
    have := h.eight
    omega
  have stack : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 h.room.2
  have slot : P.slot = s.slot := by
    obtain ⟨m, stk, rfl⟩ := plain
    rfl
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: WViews a mkts) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have headers := h.serialized.headers
  have pflMem : a.vaultPfl ∈ WViews a mkts := by simp [WViews, vtViewsTrail]
  have mktMem (i : Nat) (hi : i < mkts.length) : mkts[i] ∈ WViews a mkts := by
    simp only [WViews, vtViewsTrail, List.mem_append]
    exact Or.inr (List.getElem_mem hi)
  have atMkt (i : Nat) (hi : i < mkts.length) :
      (WViews a mkts)[7 + i]'(by
        simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
        omega) = mkts[i] := by
    simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
      Nat.add_comm 7 i, Nat.add_succ, Nat.add_zero, List.getElem_cons_succ]
  have dataSpan (v : AccountView) (hv : v ∈ WViews a mkts) :
      SpanValid v.dataPtr (s.readU64 (v + ABI.accDataLenOffset)) := by
    have hd := headers v hv
    have bd := h.serialized.bounds v hv
    have upper := hd.2
    have dp := dataPtr_toNat_of_lt (a := v) (by omega)
    constructor
    · rw [dp]
      have := hd.1
      omega
    · rw [dp]
      omega
  have pflSpan : SpanValid a.vaultPfl.dataPtr PflOff.size := by
    simpa only [h.portfolioLength] using dataSpan a.vaultPfl pflMem
  have legOff (p j : Ptr) : Core.Kernels.legPtrAt p j = p + UInt64.ofNat (144 + j.toNat * 104) := by
    simp [Core.Kernels.legPtrAt, slotAddr, PortfolioHeader.size, Leg.size,
      UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.add_assoc]
  have legFit (j : UInt64) (hj : j.toNat < 8) :
      (UInt64.ofNat (144 + j.toNat * 104)).toNat + Leg.size.toNat ≤ PflOff.size.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    change 144 + j.toNat * 104 + 104 ≤ 976
    omega
  have legs (j : UInt64) (hj : j.toNat < 8) :
      SpanValid (Core.Kernels.legPtrAt a.vaultPfl.dataPtr j) Leg.size := by
    rw [legOff]
    exact pflSpan.subspan (legFit j hj)
  have marketSpan (m : AccountView) (hm : m ∈ mkts) : SpanValid m.dataPtr Market.size := by
    have mem : m ∈ WViews a mkts := by simp [WViews, vtViewsTrail, hm]
    simpa only [h.marketLengths m hm] using dataSpan m mem
  have facts : OpenLegFacts a.vaultPfl.dataPtr (a.percProg + ABI.accKeyOffset) P.slot mkts P := by
    rw [slot]
    apply openLegFacts_mem_frame h.fresh frame legs
    · intro j hj x hx
      apply h.dataClear a.vaultPfl pflMem x
      rw [h.portfolioLength]
      rw [legOff] at hx
      exact pflSpan.inSpan_sub (legFit j hj) hx
    · intro m hm
      exact headers m (by simp [WViews, vtViewsTrail, hm])
    · intro m hm
      exact h.headerClear m (by simp [WViews, vtViewsTrail, hm])
    · exact marketSpan
    · intro m hm
      simpa only [h.marketLengths m hm] using
        h.dataClear m (by simp [WViews, vtViewsTrail, hm])
    · exact inAccMem_hdr_key h.program
    · intro x hx
      exact h.headerClear a.percProg (by simp) x
        ((show SpanValid a.percProg 88 from h.program).inSpan_sub (by decide) hx)
  have header (i : Nat) (hi : i < inv.infos.length) :
      accKey t (calleeView u inv i) = accKey P ((WViews a mkts)[i]'(by omega)) ∧
      accOwner t (calleeView u inv i) = accOwner P ((WViews a mkts)[i]'(by omega)) ∧
      t.readU64 (calleeView u inv i + ABI.accDataLenOffset) =
        P.readU64 ((WViews a mkts)[i]'(by omega) + ABI.accDataLenOffset) :=
    callee_header_from_caller wire geom marshal headers stack i hi
  have infoLen (i : Nat) (hi : i < inv.infos.length) :
      (inv.infos[i]'hi).dataLen = s.readU64 ((WViews a mkts)[i]'(by omega) + ABI.accDataLenOffset) := by
    rw [← (callee_header_of_transport geom marshal i hi).2.2.2]
    change t.readU64 (calleeView u inv i + ABI.accDataLenOffset) = _
    rw [(header i hi).2.2]
    exact (hdr _ (List.mem_cons_of_mem _ (List.getElem_mem (by omega)))).dataLen
  have calleeSpan (i : Nat) (hi : i < inv.infos.length) :
      SpanValid (calleeView u inv i).dataPtr (inv.infos[i]'hi).dataLen := by
    have span := calleeView_inAccMem geom marshal i hi
    have dp := dataPtr_toNat_of_lt (a := calleeView u inv i) (by
      have := span.2
      omega)
    constructor
    · rw [dp]
      have := span.1
      omega
    · rw [dp]
      have upper := span.2
      omega
  have pflLen : (inv.infos[1]'(by omega)).dataLen = PflOff.size := by
    simpa [WViews, vtViewsTrail] using (infoLen 1 (by omega)).trans (by
      simpa [WViews, vtViewsTrail] using h.portfolioLength)
  have cpSpan : SpanValid (calleeView u inv 1).dataPtr PflOff.size := by
    simpa only [pflLen] using calleeSpan 1 (by omega)
  have byte (i : Nat) (hi : i < inv.infos.length) (off : Nat)
      (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
      t.mem ((calleeView u inv i).dataPtr + UInt64.ofNat off) =
        P.mem (((WViews a mkts)[i]'(by omega)).dataPtr + UInt64.ofNat off) := by
    exact initial_byte_from_caller wire stack geom marshal i hi off fit
  have relocate {α : Type} (c : TypedStructCodec α) {p q : Ptr}
      (hp : SpanValid p c.size) (hq : SpanValid q c.size)
      (eq : ∀ k, k < c.size.toNat → t.mem (p + UInt64.ofNat k) = P.mem (q + UInt64.ofNat k)) :
      c.read t p = c.read P q := by
    have left := c.readBytes_eq hp (ba := readByteArray P q c.size.toNat) (by
      intro k hk
      rw [byteArrayRead_readByteArray P q c.size.toNat k hk, eq k hk])
    have right := c.readBytes_eq hq (ba := readByteArray P q c.size.toNat) (by
      intro k hk
      exact byteArrayRead_readByteArray P q c.size.toNat k hk)
    exact left.symm.trans right
  have legRead (j : UInt64) (hj : j.toNat < 8) :
      Leg.read t (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j) =
        Leg.read P (Core.Kernels.legPtrAt a.vaultPfl.dataPtr j) := by
    apply relocate (svm_codec Leg) (by
      rw [legOff]
      exact cpSpan.subspan (legFit j hj)) (legs j hj)
    intro k hk
    rw [legOff, legOff, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add]
    simpa [WViews, vtViewsTrail] using byte 1 (by omega) (144 + j.toNat * 104 + k) (by
      rw [pflLen]
      change 144 + j.toNat * 104 + k < 976
      change k < 104 at hk
      omega)
  have mktLen (i : Nat) (hi : i < mkts.length) :
      (inv.infos[7 + i]'(by omega)).dataLen = Market.size := by
    rw [infoLen, atMkt i hi]
    exact h.marketLengths _ (List.getElem_mem hi)
  have marketRead (i : Nat) (hi : i < mkts.length) :
      Market.read t (calleeView u inv (7 + i)).dataPtr = Market.read P mkts[i].dataPtr := by
    apply relocate (svm_codec Market) (by
      simpa only [mktLen i hi] using calleeSpan (7 + i) (by omega))
      (marketSpan _ (List.getElem_mem hi))
    intro k hk
    simpa only [atMkt i hi] using byte (7 + i) (by omega) k (by rwa [mktLen i hi])
  have programSpan : inAccMem (calleeProgram u inv) 32 := by
    have valid := marshalCpiCalleeState_valid_input marshal
    have after := valid.accPtr_toNat (Nat.le_refl _)
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) at after
    have eightNat : (8 : UInt64).toNat = 8 := rfl
    have nw := valid.noWrap
    have add8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 := by
      rw [u64_add_toNat_noWrap (by omega), after]
      rfl
    have ptr : (calleeProgram u inv).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen.toNat := by
      rw [show calleeProgram u inv =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen from rfl,
        u64_add_toNat_noWrap (by
          rw [add8]
          omega), add8]
    change STACK_MEM_HI.toNat ≤ (calleeProgram u inv).toNat ∧ _
    rw [ptr]
    constructor
    · have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · omega
  have programKey : readPubkey t (calleeProgram u inv) = readPubkey P (a.percProg + ABI.accKeyOffset) :=
    by
      change readPubkey cs (calleeProgram u inv) = accKey P a.percProg
      exact marshalCpiCalleeState_progId (innerCpi := defaultCpiHandler) marshal
  have cmem (i : Nat) (hi : i < mkts.length) : calleeView u inv (7 + i) ∈ calleeMarkets u inv := by
    apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have members (m : AccountView) (hm : m ∈ calleeMarkets u inv) :
      ∃ i, ∃ hi : i < mkts.length, m = calleeView u inv (7 + i) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have bound := List.mem_range.mp hi
    exact ⟨i, by omega, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, programSpan, ?_, ?_, ?_⟩
  · apply UInt64.lt_iff_toNat_lt.mpr
    change 0 < (UInt64.ofNat (inv.infos.length - 7)).toNat
    rw [len, Nat.add_sub_cancel_left, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
    exact h.nonempty
  · change (UInt64.ofNat (inv.infos.length - 7)).toNat = (calleeMarkets u inv).length
    simp only [calleeMarkets, List.length_map, List.length_range, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · have chain (n k : Nat) (fit : k + n ≤ inv.infos.length) :
        TrailCursors (calleeView u inv k)
          ((List.range n).map (fun i => calleeView u inv (k + i))) t := by
      induction n generalizing k with
      | zero => trivial
      | succ n ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        cases n with
        | zero => rfl
        | succ n =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.comp_def]
          refine ⟨rfl, ?_, ?_⟩
          · have run := (marshalCpiCalleeState_valid_input marshal).nextCursor_at (k := k) (by
              rw [cpiCalleeAccSpecs_length geom.resolve]
              omega)
            rw [nextCursor_ok_iff] at run ⊢
            exact ⟨rfl, run.2⟩
          · simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
              Function.comp_def, Nat.add_zero, Nat.add_succ, Nat.succ_add] using ih (k + 1) (by omega)
    exact chain (inv.infos.length - 7) 7 (by omega)
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    have span := calleeView_inAccMem geom marshal (7 + i) (by omega)
    have bound := span.2
    exact ⟨span.1, by omega⟩
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    simpa only [mktLen i hi] using calleeSpan (7 + i) (by omega)
  · intro j hj
    rw [legOff]
    exact cpSpan.subspan (legFit j hj)
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    exact (callee_header_of_transport geom marshal (7 + i) (by omega)).1
  · intro x hx y hy eq
    obtain ⟨i, hi, rfl⟩ := members x hx
    obtain ⟨j, hj, rfl⟩ := members y hy
    have keys := h.serialized.unique
    have key (k : Nat) (hk : k < mkts.length) :
        accKey t (calleeView u inv (7 + k)) = accKey s mkts[k] := by
      rw [(header (7 + k) (by omega)).1, atMkt k hk]
      exact (hdr _ (List.mem_cons_of_mem _ (mktMem k hk))).key
    rw [key i hi, key j hj] at eq
    have same : 7 + i = 7 + j := keys.eq_of_getElem_eq
      (by simp only [List.length_map]
          omega) (by simp only [List.length_map]
                     omega) (by
        simpa only [List.getElem_map, atMkt i hi, atMkt j hj] using eq)
    exact congrArg (calleeView u inv) same
  · intro j hj
    dsimp only [OpenLegFacts]
    rw [legRead j hj]
    rcases facts j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
    · exact Or.inl inactive
    · exact Or.inr (Or.inl flat)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      right
      right
      refine ⟨calleeView u inv (7 + i), cmem i hi, ?_, ?_, ?_, ?_, ?_⟩
      · have span := calleeView_inAccMem geom marshal (7 + i) (by omega)
        intro zero
        rw [zero] at span
        have := span.1
        exact (by decide : ¬ STACK_MEM_HI.toNat ≤ (0 : UInt64).toNat) this
      · simpa only [(header (7 + i) (by omega)).1, atMkt i hi] using key
      · simpa only [(header (7 + i) (by omega)).2.1, atMkt i hi, programKey] using own
      · simpa only [(header (7 + i) (by omega)).2.2, atMkt i hi] using sz
      · simpa only [marketRead i hi] using And.intro mag rest

/-- Caller collateral facts relocate through the vault prefix and the resolved CPI image. -/
theorem callee_collateral_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount) :
    let inv :=
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
    CoreCollateralHyps { cs with slot := P.slot } ACC_MEM_LO
      (calleeView u inv 0) (calleeView u inv 1) (calleeView u inv 2) (calleeView u inv 3)
      (calleeView u inv 4) (calleeView u inv 5) (calleeView u inv 6) (calleeView u inv 7)
      (UInt64.ofNat (inv.infos.length - 7)) (calleeIx u inv) (calleeProgram u inv) amount := by
  let inv :=
    (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let vs := WViews a mkts
  let specs := cpiCalleeAccSpecs u.mem inv
  change CoreCollateralHyps t ACC_MEM_LO (cv 0) (cv 1) (cv 2) (cv 3) (cv 4) (cv 5) (cv 6)
    (cv 7) (UInt64.ofNat (inv.infos.length - 7)) (calleeIx u inv) (calleeProgram u inv) amount
  change TrailCpiTransport u inv vs (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  change cpiPrivilegesValid u.mem inv = true at priv
  change memReadBytes u.mem inv.dataPtr 9 = _ at bytes
  have len : inv.infos.length = 7 + mkts.length := by
    rw [geom.lengthEq]
    simp only [vs, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
  have viewsLen := geom.lengthEq
  have slen : specs.length = inv.infos.length := cpiCalleeAccSpecs_length geom.resolve
  have realLen := cpiCalleeAccSpecs_length geom.resolve
  have stack : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 h.room.2
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: vs) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have mem (i : Nat) (hi : i < inv.infos.length) : vs[i]'(by omega) ∈ vs :=
    List.getElem_mem (by omega)
  have header (i : Nat) (hi : i < inv.infos.length) :
      accKey t (cv i) = accKey s (vs[i]'(by omega)) ∧
      accOwner t (cv i) = accOwner s (vs[i]'(by omega)) ∧
      t.readU64 (cv i + ABI.accDataLenOffset) = s.readU64 (vs[i]'(by omega) + ABI.accDataLenOffset) := by
    obtain ⟨key, own, sz⟩ := callee_header_from_caller wire geom marshal h.serialized.headers stack i hi
    exact ⟨key.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).key,
      own.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).owner,
      sz.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).dataLen⟩
  have infoLen (i : Nat) (hi : i < inv.infos.length) :
      (inv.infos[i]'hi).dataLen = s.readU64 (vs[i]'(by omega) + ABI.accDataLenOffset) := by
    rw [← (callee_header_of_transport geom marshal i hi).2.2.2]
    exact (header i hi).2.2
  have sizes : (inv.infos[0]'(by omega)).dataLen = DexOff.size ∧
      (inv.infos[1]'(by omega)).dataLen = PflOff.size ∧
      (inv.infos[3]'(by omega)).dataLen = 165 ∧
      (inv.infos[4]'(by omega)).dataLen = 82 ∧
      (inv.infos[5]'(by omega)).dataLen = 165 := by
    simp only [infoLen, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ]
    exact ⟨h.dexLength, h.portfolioLength, h.spl.destSz, h.spl.mintSz, h.spl.vaultSz⟩
  have dataSpan (i : Nat) (hi : i < inv.infos.length) :
      SpanValid (vs[i]'(by omega)).dataPtr (inv.infos[i]'hi).dataLen := by
    have hd := h.serialized.headers _ (mem i hi)
    have bd := h.serialized.bounds _ (mem i hi)
    have upper := hd.2
    have dp := dataPtr_toNat_of_lt (a := vs[i]'(by omega)) (by omega)
    rw [infoLen]
    constructor
    · rw [dp]
      have := hd.1
      omega
    · rw [dp]
      omega
  have byte (i : Nat) (hi : i < inv.infos.length) (off : Nat)
      (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
      t.mem ((cv i).dataPtr + UInt64.ofNat off) =
        s.mem ((vs[i]'(by omega)).dataPtr + UInt64.ofNat off) := by
    refine (initial_byte_from_caller wire stack geom marshal i hi off fit).trans ?_
    have span := dataSpan i hi
    have offNat : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by
      change off < 2 ^ 64
      have := UInt64.toNat_lt (inv.infos[i]'hi).dataLen
      omega)
    have inside : inSpan (vs[i]'(by omega)).dataPtr (inv.infos[i]'hi).dataLen
        ((vs[i]'(by omega)).dataPtr + UInt64.ofNat off) := by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by
        rw [offNat]
        have := span.2
        omega), offNat]
      omega
    exact ((frame.accMemUnchanged span (by
      change Avoids (vs[i]'(by omega)).dataPtr (inv.infos[i]'hi).dataLen (Wall a)
      rw [infoLen]
      exact h.dataClear _ (mem i hi))) _ inside).symm
  have dataBytes (i : Nat) (hi : i < inv.infos.length) (off : UInt64) (n : Nat)
      (fit : off.toNat + n ≤ (inv.infos[i]'hi).dataLen.toNat) :
      memReadBytes t.mem ((cv i).dataPtr + off) n =
        memReadBytes s.mem ((vs[i]'(by omega)).dataPtr + off) n := by
    apply bytes_eq_of_offsets
    intro k hk
    rw [← UInt64.ofNat_toNat (x := off), UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add]
    exact byte i hi (off.toNat + k) (by omega)
  have word (i : Nat) (hi : i < inv.infos.length) (off : UInt64)
      (fit : off.toNat + 8 ≤ (inv.infos[i]'hi).dataLen.toNat) :
      t.readU64 ((cv i).dataPtr + off) = s.readU64 ((vs[i]'(by omega)).dataPtr + off) := by
    have eq := dataBytes i hi off 8 fit
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes] at eq
    exact u64ToLeBytes_injective eq
  have u32 (i : Nat) (hi : i < inv.infos.length) (off : UInt64)
      (fit : off.toNat + 4 ≤ (inv.infos[i]'hi).dataLen.toNat) :
      t.readU32 ((cv i).dataPtr + off) = s.readU32 ((vs[i]'(by omega)).dataPtr + off) := by
    have eq := dataBytes i hi off 4 fit
    rw [memReadBytes_4_eq_u32ToLeBytes, memReadBytes_4_eq_u32ToLeBytes] at eq
    exact u32ToLeBytes_injective eq
  have key (i : Nat) (hi : i < inv.infos.length) (off : UInt64)
      (fit : off.toNat + 32 ≤ (inv.infos[i]'hi).dataLen.toNat) :
      readPubkey t ((cv i).dataPtr + off) = readPubkey s ((vs[i]'(by omega)).dataPtr + off) := by
    have eq := dataBytes i hi off 32 fit
    rw [memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes] at eq
    exact pubkeyToBytes_injective eq
  have valid := marshalCpiCalleeState_valid_input marshal
  have fields := marshalCpiCalleeState_fields marshal
  have spec (i : Nat) (hi : i < inv.infos.length) :
      specs[i]'(by omega) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [specs, callee_specs_of_transport geom, List.getElem_map]
  have nd (i : Nat) (hi : i < inv.infos.length) : (specs[i]'(by omega)).isDup = false := by
    rw [spec i hi]
    rfl
  have slotValid (i : Nat) (hi : i < inv.infos.length) := valid.slotsValid i (by omega : i < specs.length)
  have bounds (i : Nat) (hi : i < inv.infos.length) :
      inAccMem (cv i) (88 + (inv.infos[i]'hi).dataLen.toNat) :=
    calleeView_inAccMem geom marshal i hi
  have disjoint (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length) (ne : i ≠ j) :
      spansDisjoint (cv i) (88 + (inv.infos[i]'hi).dataLen) (cv j) (88 + (inv.infos[j]'hj).dataLen) :=
    callee_disjoint geom marshal i j hi hj ne
  have programKey : readPubkey t (calleeProgram u inv) = accKey s a.percProg := by
    change readPubkey cs (calleeProgram u inv) = _
    rw [marshalCpiCalleeState_progId (innerCpi := defaultCpiHandler) marshal]
    exact (hdr _ (by simp)).key
  have nine : inv.dataLen = 9 := geom.ixLen
  have amountRead : t.readU64 ((calleeIx u inv).ptr + 1) = amount :=
    (callee_ix_read nine bytes marshal).2
  have room : StackRoom t 529 ∧ t.stackSp.toNat % 8 = 0 := by
    change StackRoom cs 529 ∧ cs.stackSp.toNat % 8 = 0
    exact ⟨(callee_stack_room marshal).1.mono (by omega), (callee_stack_room marshal).2⟩
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) := wire.metas
  have metaLen : 7 ≤ (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]
  have writable (i : Nat) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      cpiMetaAllowsWrite u.mem inv (inv.infos[i]'(by omega)) = true := by
    apply meta_write_of_resolved geom priv i (by omega) (by omega)
    · simp only [metas]
      rcases sel with rfl | rfl | rfl | rfl
      all_goals rfl
    · simp only [(geom.shape i (by omega)).keyEq, metas]
      rcases sel with rfl | rfl | rfl | rfl
      all_goals rfl
  have signer : cpiMetaAllowsSign u.mem inv (inv.infos[2]'(by omega)) = true := by
    obtain ⟨_, _, _, nonzero, resolved, res, check⟩ :=
      (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
    have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
    subst resolved
    have auth := (check 2 (by omega) (by omega)).2
    have atMeta : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[2]'(by omega) =
        expectedCpiMeta a.vaultAuthPda 0 1 := by
      simp only [metas]
      rfl
    simp only [atMeta, expectedCpiMeta, show ((1 : UInt8) != 0) = true from rfl,
      Bool.not_true, Bool.false_or] at auth
    have ml : inv.metasLen ≠ 0 := by
      intro eq
      rw [eq] at metaLen
      change 7 ≤ 0 at metaLen
      omega
    have mp := nonzero ml
    have any : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).any
        (fun m => m.isSigner && memEq32 u.mem (inv.infos[2]'(by omega)).keyPtr m.pubkeyPtr) = true := by
      apply List.any_eq_true.mpr
      refine ⟨_, List.getElem_mem (by omega : 2 <
        (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length), ?_⟩
      rw [atMeta, (geom.shape 2 (by omega)).keyEq]
      change true && memEq32 u.mem (a.vaultAuthPda + ABI.accKeyOffset)
        (a.vaultAuthPda + ABI.accKeyOffset) = true
      simp only [memEq32_self]
      rfl
    unfold cpiMetaAllowsSign
    simp only [beq_false_of_ne ml, beq_false_of_ne mp, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, auth, any, Bool.and_true]
  have wr (i : Nat) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      t.mem (cv i + ABI.accIsWritableOffset) ≠ 0 ∧ (specs[i]'(by omega)).isWritable = 1 := by
    have sv := slotValid i (by omega)
    unfold ValidAccSlot at sv
    rw [nd i (by omega)] at sv
    have sw : (specs[i]'(by omega)).isWritable = 1 := by
      rw [spec i (by omega)]
      simp only [cpiCalleeAccSpec, writable i sel, ↓reduceIte]
    refine ⟨?_, sw⟩
    change cs.readU8 (cv i + ABI.accIsWritableOffset) ≠ 0
    rw [sv.2.2.1, sw]
    decide
  have ownerSig : t.mem (cv 2 + ABI.accIsSignerOffset) ≠ 0 := by
    have sv := slotValid 2 (by omega)
    unfold ValidAccSlot at sv
    rw [nd 2 (by omega)] at sv
    change cs.readU8 (cv 2 + ABI.accIsSignerOffset) ≠ 0
    rw [sv.2.1, spec 2 (by omega)]
    simp only [cpiCalleeAccSpec, signer, ↓reduceIte]
    decide
  have slotTable : t.callerSlotPrivileges = pinCpiCallerSlots (fun p =>
      ((List.range specs.length).find? fun i => p == cv i + ABI.accLamportsOffset).bind fun i =>
        match specs[i]? with
        | some specEntry => if specEntry.isDup then none else some (specEntry.isSigner != 0, specEntry.isWritable != 0)
        | none => none) := by
    have table {pid : Pubkey} {m : Ptr → UInt8} {iv : CpiInvocation} {raw : SvmState}
        (hm : marshalCpiCalleeState pid m iv = some raw) :
        raw.callerSlotPrivileges = pinCpiCallerSlots (fun p =>
          ((List.range (cpiCalleeAccSpecs m iv).length).find? fun i =>
            p == calleeView { mem := m } iv i + ABI.accLamportsOffset).bind fun i =>
            match (cpiCalleeAccSpecs m iv)[i]? with
            | some entry => if entry.isDup then none else some (entry.isSigner != 0, entry.isWritable != 0)
            | none => none) := by
      unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hm
      split at hm
      · cases hm
        rfl
      · cases hm
    change cs.callerSlotPrivileges = _
    exact table marshal
  have slotLookup (i : Nat) (hi : i < inv.infos.length) :
      t.callerSlotPrivileges (cv i + ABI.accLamportsOffset) =
        some ((specs[i]'(by omega)).isSigner != 0, (specs[i]'(by omega)).isWritable != 0) := by
    have ptr (j : Nat) (hj : j < inv.infos.length) :
        (cv j + ABI.accLamportsOffset).toNat = (cv j).toNat + 72 := by
      have bd := bounds j hj
      exact u64_add_toNat_noWrap (by
        change (cv j).toNat + 72 < 2 ^ 64
        have := bd.2
        omega)
    have nz : cv i + ABI.accLamportsOffset ≠ 0 := by
      intro eq
      have lo := (bounds i hi).1
      have pos : 0 < STACK_MEM_HI.toNat := by decide
      have eqNat := congrArg UInt64.toNat eq
      rw [ptr i hi] at eqNat
      change (cv i).toNat + 72 = 0 at eqNat
      omega
    have neq (j : Nat) (hj : j < inv.infos.length) (ne : j ≠ i) :
        cv i + ABI.accLamportsOffset ≠ cv j + ABI.accLamportsOffset := by
      intro eq
      have eqNat := congrArg UInt64.toNat eq
      rw [ptr i hi, ptr j hj] at eqNat
      have dj := disjoint i j hi hj (Ne.symm ne)
      have bi := bounds i hi
      have bj := bounds j hj
      have lenNat (k : Nat) (hk : k < inv.infos.length) :
          (88 + (inv.infos[k]'hk).dataLen).toNat = 88 + (inv.infos[k]'hk).dataLen.toNat := by
        exact u64_add_toNat_noWrap (by
          have := (bounds k hk).2
          change 88 + _ < 2 ^ 64
          omega)
      unfold spansDisjoint at dj
      rw [lenNat i hi, lenNat j hj] at dj
      rcases dj with left | right
      · omega
      · omega
    have find : ∀ xs : List Nat, (∀ j ∈ xs, j < inv.infos.length) → i ∈ xs →
        xs.find? (fun j => cv i + ABI.accLamportsOffset == cv j + ABI.accLamportsOffset) = some i := by
      intro xs
      induction xs with
      | nil => simp
      | cons j js ih =>
        intro bound member
        by_cases eq : j = i
        · subst j
          simp only [List.find?, beq_self_eq_true]
        · simp only [List.find?, beq_false_of_ne (neq j (bound j (by simp)) eq)]
          exact ih (fun k hk => bound k (List.mem_cons_of_mem _ hk))
            (List.mem_cons.mp member |>.resolve_left (Ne.symm eq))
    rw [slotTable]
    unfold pinCpiCallerSlots
    rw [beq_false_of_ne nz]
    dsimp only
    rw [find _ (by
      intro j hj
      have := List.mem_range.mp hj
      omega) (List.mem_range.mpr (by omega))]
    simp only [Option.bind_some, List.getElem?_eq_getElem (by omega : i < specs.length),
      nd i hi, Bool.false_eq_true, ↓reduceIte]
  have caller (i : Nat) (hi : i < inv.infos.length) : CallerAccount t (cv i) := by
    have bd := bounds i hi
    have lo : ACC_MEM_LO.toNat ≤ (cv i).toNat := by
      have loc := valid.accPtr_toNat (k := i) (by omega)
      change (cv i).toNat = _ at loc
      omega
    refine ⟨lo, ?_, ?_⟩
    · have := bd.2
      omega
    · rw [slotLookup i hi]
      simp only [Option.isSome_some, Bool.or_true]
  have callerWr (i : Nat) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      SplTokenSpecs.accCallerWritable t (cv i) = true := by
    unfold SplTokenSpecs.accCallerWritable
    rw [slotLookup i (by omega), (wr i sel).2]
    rfl
  have fullNat (i : Nat) (hi : i < inv.infos.length) :
      (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat := by
    exact u64_add_toNat_noWrap (by
      have := (bounds i hi).2
      change 88 + _ < 2 ^ 64
      omega)
  have addr (i : Nat) (hi : i < inv.infos.length) (off : Nat)
      (fit : off ≤ 88 + (inv.infos[i]'hi).dataLen.toNat) :
      (cv i + UInt64.ofNat off).toNat = (cv i).toNat + off := by
    apply u64_add_ofNat_toNat_noWrap
    have := (bounds i hi).2
    omega
  have subDisjoint (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length)
      (o n p q : Nat) (fi : o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat)
      (fj : p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat)
      (sep : i ≠ j ∨ o + n ≤ p ∨ p + q ≤ o) :
      spansDisjoint (cv i + UInt64.ofNat o) (UInt64.ofNat n)
        (cv j + UInt64.ofNat p) (UInt64.ofNat q) := by
    have bi := (bounds i hi).2
    have bj := (bounds j hj).2
    have nn : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (by
      change n < 2 ^ 64
      omega)
    have qn : (UInt64.ofNat q).toNat = q := UInt64.toNat_ofNat_of_lt (by
      change q < 2 ^ 64
      omega)
    unfold spansDisjoint
    rw [addr i hi o (by omega), addr j hj p (by omega), nn, qn]
    by_cases eq : i = j
    · subst j
      rcases sep with ne | left | right
      · exact False.elim (ne rfl)
      · left
        omega
      · right
        omega
    · have dj := disjoint i j hi hj eq
      unfold spansDisjoint at dj
      rw [fullNat i hi, fullNat j hj] at dj
      rcases dj with left | right
      · left
        omega
      · right
        omega
  have windowDisjoint (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length)
      (n q : UInt64) (fi : n.toNat ≤ 88 + (inv.infos[i]'hi).dataLen.toNat)
      (fj : q.toNat ≤ 88 + (inv.infos[j]'hj).dataLen.toNat) (ne : i ≠ j) :
      spansDisjoint (cv i) n (cv j) q := by
    simpa only [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using
      subDisjoint i j hi hj 0 n.toNat 0 q.toNat (by omega) (by omega) (Or.inl ne)
  have baselineSlots (sl : UInt64 × Bool) (hs : sl ∈ t.cpiBaselineSlots) :
      ∃ i, ∃ hi : i < inv.infos.length, sl = (cv i, (specs[i]'(by omega)).isWritable != 0) := by
    have base := marshalCpiCalleeStateWith_baseline marshal
    change sl ∈ cs.cpiBaselineSlots at hs
    rw [base.2] at hs
    obtain ⟨⟨specEntry, i⟩, member, eq⟩ := List.mem_filterMap.mp hs
    have hi : i < specs.length := by
      have := List.mem_zipIdx member
      omega
    have spEq : specEntry = specs[i]'hi := by
      simpa only [Nat.sub_zero] using (List.mem_zipIdx member).2.2
    have ii : i < inv.infos.length := by omega
    refine ⟨i, ii, ?_⟩
    simpa only [spEq, nd i ii, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] using eq.symm
  have lenRead (i : Nat) (hi : i < inv.infos.length) :
      memReadU64 t.mem (cv i + 80) = (inv.infos[i]'hi).dataLen := by
    rw [memReadU64_eq_readU64 t]
    exact (callee_header_of_transport geom marshal i hi).2.2.2
  have baseOk : CoreBaselineOk t (cv 0) (cv 1) PflOff.size := by
    intro _
    refine ⟨t.mem, (marshalCpiCalleeStateWith_baseline marshal).1, ?_, ?_⟩
    · change cpiDirectDiffValid cs.mem cs.mem cs.callerProgramId cs.cpiBaselineSlots = true
      rw [fields.2.2.2.1]
      apply cpiDirectDiffValid_refl
      intro sl hs
      obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
      dsimp only
      rw [lenRead i hi]
      have max := UInt64.le_iff_toNat_le.mp (geom.originalLength i hi).2
      change (inv.infos[i]'hi).dataLen.toNat ≤ 10485760 at max
      change (inv.infos[i]'hi).dataLen.toNat + 10240 < 2 ^ 64
      omega
    · intro sl hs
      obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
      dsimp only
      have bd := bounds i hi
      rw [lenRead i hi]
      refine ⟨bd.1, (by
        have := bd.2
        omega), ?_⟩
      by_cases special : i = 0 ∨ i = 1
      · left
        have writableSlot : (specs[i]'(by omega)).isWritable = 1 :=
          (wr i (by
            rcases special with eq | eq
            · exact Or.inl eq
            · exact Or.inr (Or.inl eq))).2
        refine ⟨(by
          rw [writableSlot]
          rfl), ?_, ?_⟩
        · rw [memReadBytes_32_eq_pubkeyToBytes]
          change (pubkeyToBytes (accOwner t (cv i)) == t.callerProgramId) = true
          change (pubkeyToBytes (accOwner t (cv i)) == cs.callerProgramId) = true
          rw [fields.2.2.2.1, (header i hi).2.1]
          have own : accOwner s (vs[i]'(by omega)) = accKey P a.percProg := by
            rw [(hdr _ (by simp)).key]
            rcases special with rfl | rfl
            · exact h.dexOwner
            · exact h.portfolioOwner
          rw [own]
          exact beq_self_eq_true _
        · have avoid (j : Nat) (hj : j = 0 ∨ j = 1) (n : Nat)
              (fit : 176 + n ≤ 88 + (inv.infos[j]'(by omega)).dataLen.toNat) :
              spansDisjoint (cv i + 80) 8 ((cv j).dataPtr + 88) (UInt64.ofNat n) := by
            change spansDisjoint (cv i + 80) 8 (cv j + 88 + 88) (UInt64.ofNat n)
            rw [UInt64.add_assoc]
            exact subDisjoint i j hi (by omega) 80 8 176 n (by omega) fit (by
              by_cases eq : i = j
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inl eq)
          intro x hx writes
          rcases writes with dexWrite | pflWrite
          · exact Avoids.span (avoid 0 (Or.inl rfl) 48 (by
            rw [sizes.1]
            decide)) x hx dexWrite
          · exact Avoids.span (avoid 1 (Or.inr rfl) 320 (by
            rw [sizes.2.1]
            decide)) x hx pflWrite
      · right
        have ne0 : i ≠ 0 := fun eq => special (Or.inl eq)
        have ne1 : i ≠ 1 := fun eq => special (Or.inr eq)
        constructor
        · apply windowDisjoint i 0 hi (by omega) _ _ _ _ ne0
          · rw [fullNat]
            exact Nat.le_refl _
          · rw [sizes.1]
            decide
        · apply windowDisjoint i 1 hi (by omega) _ _ _ _ ne1
          · rw [fullNat]
            exact Nat.le_refl _
          · rw [sizes.2.1]
            decide
  have h0 := header 0 (by omega)
  have h1 := header 1 (by omega)
  have h2 := header 2 (by omega)
  have h3 := header 3 (by omega)
  have h4 := header 4 (by omega)
  have h5 := header 5 (by omega)
  have h6 := header 6 (by omega)
  simp only [vs, vtViewsTrail, List.cons_append, List.nil_append,
    List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6
  have w0 (off : UInt64) (fit : off.toNat + 8 ≤ (DexOff.size : UInt64).toNat) :
      t.readU64 ((cv 0).dataPtr + off) = s.readU64 (a.dex.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      word 0 (by omega) off (by rwa [sizes.1])
  have z0 (off : UInt64) (fit : off.toNat + 4 ≤ (DexOff.size : UInt64).toNat) :
      t.readU32 ((cv 0).dataPtr + off) = s.readU32 (a.dex.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      u32 0 (by omega) off (by rwa [sizes.1])
  have k0 (off : UInt64) (fit : off.toNat + 32 ≤ (DexOff.size : UInt64).toNat) :
      readPubkey t ((cv 0).dataPtr + off) = readPubkey s (a.dex.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      key 0 (by omega) off (by rwa [sizes.1])
  have b0 (off : UInt64) (fit : off.toNat < (DexOff.size : UInt64).toNat) :
      t.mem ((cv 0).dataPtr + off) = s.mem (a.dex.dataPtr + off) := by
    simpa only [UInt64.ofNat_toNat, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      byte 0 (by omega) off.toNat (by rwa [sizes.1])
  have w1 (off : UInt64) (fit : off.toNat + 8 ≤ (PflOff.size : UInt64).toNat) :
      t.readU64 ((cv 1).dataPtr + off) = s.readU64 (a.vaultPfl.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      word 1 (by omega) off (by rwa [sizes.2.1])
  have z1 (off : UInt64) (fit : off.toNat + 4 ≤ (PflOff.size : UInt64).toNat) :
      t.readU32 ((cv 1).dataPtr + off) = s.readU32 (a.vaultPfl.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      u32 1 (by omega) off (by rwa [sizes.2.1])
  have k1 (off : UInt64) (fit : off.toNat + 32 ≤ (PflOff.size : UInt64).toNat) :
      readPubkey t ((cv 1).dataPtr + off) = readPubkey s (a.vaultPfl.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      key 1 (by omega) off (by rwa [sizes.2.1])
  have w3 (off : UInt64) (fit : off.toNat + 8 ≤ (165 : UInt64).toNat) :
      t.readU64 ((cv 3).dataPtr + off) = s.readU64 (a.destTok.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      word 3 (by omega) off (by rwa [sizes.2.2.1])
  have z3 (off : UInt64) (fit : off.toNat + 4 ≤ (165 : UInt64).toNat) :
      t.readU32 ((cv 3).dataPtr + off) = s.readU32 (a.destTok.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      u32 3 (by omega) off (by rwa [sizes.2.2.1])
  have k3 (off : UInt64) (fit : off.toNat + 32 ≤ (165 : UInt64).toNat) :
      readPubkey t ((cv 3).dataPtr + off) = readPubkey s (a.destTok.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      key 3 (by omega) off (by rwa [sizes.2.2.1])
  have b3 (off : UInt64) (fit : off.toNat < (165 : UInt64).toNat) :
      t.mem ((cv 3).dataPtr + off) = s.mem (a.destTok.dataPtr + off) := by
    simpa only [UInt64.ofNat_toNat, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      byte 3 (by omega) off.toNat (by rwa [sizes.2.2.1])
  have b4 (off : UInt64) (fit : off.toNat < (82 : UInt64).toNat) :
      t.mem ((cv 4).dataPtr + off) = s.mem (a.mint.dataPtr + off) := by
    simpa only [UInt64.ofNat_toNat, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      byte 4 (by omega) off.toNat (by rwa [sizes.2.2.2.1])
  have w5 (off : UInt64) (fit : off.toNat + 8 ≤ (165 : UInt64).toNat) :
      t.readU64 ((cv 5).dataPtr + off) = s.readU64 (a.dexVault.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      word 5 (by omega) off (by rwa [sizes.2.2.2.2])
  have z5 (off : UInt64) (fit : off.toNat + 4 ≤ (165 : UInt64).toNat) :
      t.readU32 ((cv 5).dataPtr + off) = s.readU32 (a.dexVault.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      u32 5 (by omega) off (by rwa [sizes.2.2.2.2])
  have k5 (off : UInt64) (fit : off.toNat + 32 ≤ (165 : UInt64).toNat) :
      readPubkey t ((cv 5).dataPtr + off) = readPubkey s (a.dexVault.dataPtr + off) := by
    simpa only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      key 5 (by omega) off (by rwa [sizes.2.2.2.2])
  have b5 (off : UInt64) (fit : off.toNat < (165 : UInt64).toNat) :
      t.mem ((cv 5).dataPtr + off) = s.mem (a.dexVault.dataPtr + off) := by
    simpa only [UInt64.ofNat_toNat, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      byte 5 (by omega) off.toNat (by rwa [sizes.2.2.2.2])
  have spl : CoreSplFacts t (cv 0) (cv 6) (cv 5) (cv 4) (cv 3) amount := by
    refine {
      handler := fields.2.2.2.2.2
      budget := ?_
      directMode := ?_
      callerLen := ?_
      dexSpan := ?_
      tokSpan := ?_
      vaultSpan := ?_
      mintSpan := ?_
      destSpan := ?_
      disjDV := ?_
      disjDM := ?_
      disjDD := ?_
      disjDT := ?_
      disjVD := ?_
      disjVM := ?_
      disjDMt := ?_
      disjBal := ?_
      tokNonDup := (callee_header_of_transport geom marshal 6 (by omega)).1
      mintNonDup := (callee_header_of_transport geom marshal 4 (by omega)).1
      vaultNonDup := (callee_header_of_transport geom marshal 5 (by omega)).1
      tokKey := h6.1.trans h.spl.tokKey
      dexMint := ?_
      dexVault := ?_
      destNeVault := ?_
      mintNeDest := ?_
      vaultNeMint := ?_
      vaultOwn := h5.2.1.trans h.spl.vaultOwn
      mintOwn := h4.2.1.trans h.spl.mintOwn
      destOwn := h3.2.1.trans h.spl.destOwn
      vaultSz := h5.2.2.trans h.spl.vaultSz
      mintSz := h4.2.2.trans h.spl.mintSz
      destSz := h3.2.2.trans h.spl.destSz
      vaultWritable := callerWr 5 (by simp)
      destWritable := callerWr 3 (by simp)
      mintInit := ?_
      mintDec := ?_
      vaultInit := ?_
      destInit := ?_
      vaultMint := ?_
      destMint := ?_
      vaultNN := ?_
      destNN := ?_
      vaultAuth := ?_
      noDel := ?_
      debit := ?_
      credit := ?_
      slots := ?_
      pda := ?_
      offCurve := ?_ }
    · change cs.txDataAllocated ≤ MAX_TX_DATA_ALLOC
      rw [fields.2.2.2.2.1]
      change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC
      rw [allocated]
      obtain ⟨m, stk, rfl⟩ := plain
      exact h.spl.budget
    · have noLinked {pid : Pubkey} {m : Ptr → UInt8} {iv : CpiInvocation} {raw : SvmState}
          (hm : marshalCpiCalleeState pid m iv = some raw) : raw.linkedCalleeProgs = [] := by
        unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hm
        split at hm
        · cases hm
          rfl
        · cases hm
      change ¬ cs.linkedCalleeProgs.contains _
      rw [noLinked marshal]
      decide
    · change cs.callerProgramId.length = 32
      rw [fields.2.2.2.1]
      simp only [pubkeyToBytes, u64ToLeBytes, List.length_append, List.length_cons, List.length_nil]
    · have bd := bounds 0 (by omega)
      refine ⟨bd.1, ?_⟩
      rw [sizes.1] at bd
      have size : 224 ≤ 88 + DexOff.size.toNat := by decide
      have := bd.2
      omega
    · have bd := bounds 6 (by omega)
      refine ⟨bd.1, ?_⟩
      have := bd.2
      omega
    · simpa [sizes.2.2.2.2] using bounds 5 (by omega)
    · simpa [sizes.2.2.2.1] using bounds 4 (by omega)
    · simpa [sizes.2.2.1] using bounds 3 (by omega)
    · apply windowDisjoint 0 5 (by omega) (by omega) 224 253
      · rw [sizes.1]
        decide
      · rw [sizes.2.2.2.2]
        decide
      · decide
    · apply windowDisjoint 0 4 (by omega) (by omega) 224 170
      · rw [sizes.1]
        decide
      · rw [sizes.2.2.2.1]
        decide
      · decide
    · apply windowDisjoint 0 3 (by omega) (by omega) 224 253
      · rw [sizes.1]
        decide
      · rw [sizes.2.2.1]
        decide
      · decide
    · apply windowDisjoint 0 6 (by omega) (by omega) 224 88
      · rw [sizes.1]
        decide
      · change 88 ≤ 88 + _
        omega
      · decide
    · apply windowDisjoint 5 3 (by omega) (by omega) 253 253
      · rw [sizes.2.2.2.2]
        decide
      · rw [sizes.2.2.1]
        decide
      · decide
    · apply windowDisjoint 5 4 (by omega) (by omega) 253 170
      · rw [sizes.2.2.2.2]
        decide
      · rw [sizes.2.2.2.1]
        decide
      · decide
    · apply windowDisjoint 3 4 (by omega) (by omega) 253 170
      · rw [sizes.2.2.1]
        decide
      · rw [sizes.2.2.2.1]
        decide
      · decide
    · change spansDisjoint (cv 5 + 88 + 64) 8 (cv 3 + 88 + 64) 8
      rw [UInt64.add_assoc, UInt64.add_assoc]
      exact subDisjoint 5 3 (by omega) (by omega) 152 8 152 8
        (by rw [sizes.2.2.2.2]
            decide) (by rw [sizes.2.2.1]
                        decide) (Or.inl (by decide))
    · rw [h4.1, k0 DexOff.quoteMint (by decide)]
      exact h.spl.dexMint
    · rw [h5.1, k0 DexOff.vaultPda (by decide)]
      exact h.spl.dexVault
    · rw [h3.1, h5.1]
      exact h.spl.destNeVault
    · rw [h4.1, h3.1]
      exact h.spl.mintNeDest
    · rw [h5.1, h4.1]
      exact h.spl.vaultNeMint
    · rw [b4 45 (by decide)]
      exact h.spl.mintInit
    · rw [b4 44 (by decide), b0 DexOff.decimals (by decide)]
      exact h.spl.mintDec
    · rw [b5 108 (by decide)]
      exact h.spl.vaultInit
    · rw [b3 108 (by decide)]
      exact h.spl.destInit
    · have eq := k5 0 (by decide)
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.vaultMint
    · have eq := k3 0 (by decide)
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.destMint
    · rw [z5 109 (by decide)]
      exact h.spl.vaultNN
    · rw [z3 109 (by decide)]
      exact h.spl.destNN
    · rw [k5 32 (by decide), h5.1]
      exact h.spl.vaultAuth
    · rw [z5 72 (by decide), k5 76 (by decide), h5.1]
      exact h.spl.noDel
    · change amount.toNat ≤ (t.readU64 ((cv 5).dataPtr + 64)).toNat
      rw [w5 64 (by decide)]
      exact h.spl.debit
    · change (t.readU64 ((cv 3).dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
      rw [w3 64 (by decide)]
      exact h.spl.credit
    · intro v member
      rcases List.mem_cons.mp member with rfl | member
      · exact caller 5 (by omega)
      rcases List.mem_cons.mp member with rfl | member
      · exact caller 4 (by omega)
      rcases List.mem_cons.mp member with rfl | member
      · exact caller 3 (by omega)
      · exact False.elim (List.not_mem_nil member)
    · change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey t (cv 0))
          (t.mem ((cv 0).dataPtr + DexOff.vaultBump))) cs.callerProgramId = _
      rw [h0.1, h5.1, b0 DexOff.vaultBump (by decide), fields.2.2.2.1,
        (hdr _ (by simp)).key]
      exact h.spl.pda
    · rw [h5.1]
      exact h.spl.offCurve
  have parsed : parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts t =
      .ok (cv 0, cv 1, cv 2, cv 3, cv 4, cv 5, cv 6, cv 7,
        UInt64.ofNat (inv.infos.length - 7), calleeIx u inv, calleeProgram u inv) t := by
    have seven : 7 ≤ inv.infos.length := by omega
    have valid := validSerializedInput_of_mem_eq (s1 := cs) (s2 := t) rfl valid
    have len := cpiCalleeAccSpecs_length geom.resolve
    have bounded : inv.infos.length < 2 ^ 64 := by
      have := geom.count
      omega
    have number : UInt64.ofNat (cpiCalleeAccSpecs u.mem inv).length =
        UInt64.ofNat inv.infos.length := by rw [len]
    have ge : decide (UInt64.ofNat inv.infos.length ≥ 7) = true := by
      apply decide_eq_true
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
      exact seven
    have sub : UInt64.ofNat inv.infos.length - 7 = UInt64.ofNat (inv.infos.length - 7) := by
      apply UInt64.toNat_inj.mp
      rw [u64_sub_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
        exact seven)]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : inv.infos.length - 7 < 2 ^ 64)]
      rfl
    have first : Input.firstAccount ACC_MEM_LO = calleeView u inv 0 := by
      unfold Input.firstAccount calleeView accPtr
      cases cpiCalleeAccSpecs u.mem inv with
      | nil => rfl
      | cons a rest => rfl
    have nd (i : Nat) (hi : i < 7) :
        AccountView.requireNonDup (calleeView u inv i) PErr.aliasedAccounts t = .ok () t := by
      exact (AccountView.requireNonDup_ok_iff ..).mpr
        ⟨(callee_header_of_transport geom marshal i (by omega)).1, rfl⟩
    unfold parseStrict7Trail Input.numAccounts
    refine TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.numAccsEq.symm, rfl⟩) ?_
    rw [number]
    refine TypedInsWithdrawExists.bind_step (TypedInsWithdrawExists.guard ge) ?_
    rw [first]
    refine TypedInsWithdrawExists.bind_step
      (valid.nextCursor_at (by omega : 0 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
    refine TypedInsWithdrawExists.bind_step
      (valid.nextCursor_at (by omega : 1 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
    refine TypedInsWithdrawExists.bind_step
      (valid.nextCursor_at (by omega : 2 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
    refine TypedInsWithdrawExists.bind_step
      (valid.nextCursor_at (by omega : 3 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
    refine TypedInsWithdrawExists.bind_step
      (valid.nextCursor_at (by omega : 4 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
    refine TypedInsWithdrawExists.bind_step
      (valid.nextCursor_at (by omega : 5 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
    refine TypedInsWithdrawExists.bind_step
      (valid.nextCursor_at (by omega : 6 < (cpiCalleeAccSpecs u.mem inv).length)) ?_
    rw [sub]
    have skip := valid.skipAccounts_valid 7 (by omega)
    rw [len] at skip
    refine TypedInsWithdrawExists.bind_step skip ?_
    refine TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.ixLenEq.symm, rfl⟩) ?_
    refine TypedInsWithdrawExists.bind_step (nd 0 (by decide)) ?_
    refine TypedInsWithdrawExists.bind_step (nd 1 (by decide)) ?_
    refine TypedInsWithdrawExists.bind_step (nd 2 (by decide)) ?_
    refine TypedInsWithdrawExists.bind_step (nd 3 (by decide)) ?_
    refine TypedInsWithdrawExists.bind_step (nd 4 (by decide)) ?_
    refine TypedInsWithdrawExists.bind_step (nd 5 (by decide)) ?_
    refine TypedInsWithdrawExists.bind_step (nd 6 (by decide)) ?_
    rfl
  refine {
    spl := spl
    parse := parsed
    pflSpan := ?_
    disjDP := ?_
    disjPV := ?_
    disjPM := ?_
    disjPD := ?_
    disjPT := ?_
    ixLen := ?_
    amtLoad := amountRead
    amtPos := h.positive
    ownerSig := ownerSig
    dexWr := (wr 0 (by simp)).1
    pflWr := (wr 1 (by simp)).1
    dexOwn := h0.2.1.trans (h.dexOwner.trans programKey.symm)
    dexLen := h0.2.2.trans h.dexLength
    dexMagic := ?_
    pflOwn := h1.2.1.trans (h.portfolioOwner.trans programKey.symm)
    pflLen := h1.2.2.trans h.portfolioLength
    pflMagic := ?_
    pflDex := ?_
    pflOwner := ?_
    tokND := spl.tokNonDup
    mintND := spl.mintNonDup
    vaultND := spl.vaultNonDup
    tokId := spl.tokKey
    dexMint := spl.dexMint
    dexVault := spl.dexVault
    destNeVault := spl.destNeVault
    capGe := ?_
    noOvTot := ?_
    imOk := ?_
    totCapGe := ?_
    vBalGe := ?_
    room := room.1
    align := room.2
    baseOk := baseOk }
  · simpa only [sizes.2.1] using bounds 1 (by omega)
  · apply windowDisjoint 0 1 (by omega) (by omega) (224) (88 + PflOff.size)
    · rw [sizes.1]
      decide
    · rw [sizes.2.1]
      decide
    · decide
  · apply windowDisjoint 1 5 (by omega) (by omega) (88 + PflOff.size) (253)
    · rw [sizes.2.1]
      decide
    · rw [sizes.2.2.2.2]
      decide
    · decide
  · apply windowDisjoint 1 4 (by omega) (by omega) (88 + PflOff.size) (170)
    · rw [sizes.2.1]
      decide
    · rw [sizes.2.2.2.1]
      decide
    · decide
  · apply windowDisjoint 1 3 (by omega) (by omega) (88 + PflOff.size) (253)
    · rw [sizes.2.1]
      decide
    · rw [sizes.2.2.1]
      decide
    · decide
  · apply windowDisjoint 1 6 (by omega) (by omega) (88 + PflOff.size) (88)
    · rw [sizes.2.1]
      decide
    · change 88 ≤ 88 + _
      omega
    · decide
  · change inv.dataLen ≥ 9
    rw [nine]
    exact UInt64.le_refl _
  · rw [z0 DexOff.magic (by decide)]
    exact h.dexMagic
  · rw [z1 PflOff.magic (by decide)]
    exact h.portfolioMagic
  · rw [h0.1, k1 PflOff.dex (by decide)]
    exact h.portfolioDex
  · rw [h2.1, k1 PflOff.owner (by decide)]
    exact h.portfolioAuthority
  · rw [w1 PflOff.capital (by decide)]
    exact h.capital
  · rw [w1 PflOff.capital (by decide), w1 PflOff.totalLockedMm (by decide)]
    exact h.noOverflow
  · rw [w1 PflOff.capital (by decide), w1 PflOff.totalLockedMm (by decide),
      w1 PflOff.totalIm (by decide)]
    have five := h.five
    omega
  · rw [w0 DexOff.totalCapital (by decide)]
    exact h.totalCapital
  · rw [w0 DexOff.vaultBalance (by decide)]
    exact h.vaultBalance

theorem callee_open_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount) :
    OpenOp7CalleeFacts u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      amount { cs with slot := P.slot } := by
  let inv :=
    (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let vs := WViews a mkts
  change OpenOp7CalleeFacts u inv amount t
  change TrailCpiTransport u inv vs (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  have len : inv.infos.length = 7 + mkts.length := by
    rw [geom.lengthEq]
    simp only [vs, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
  have viewsLen := geom.lengthEq
  have stack : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 h.room.2
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: vs) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have mem (i : Nat) (hi : i < inv.infos.length) : vs[i]'(by omega) ∈ vs :=
    List.getElem_mem (by omega)
  have header (i : Nat) (hi : i < inv.infos.length) :
      accKey t (cv i) = accKey s (vs[i]'(by omega)) ∧
      accOwner t (cv i) = accOwner s (vs[i]'(by omega)) ∧
      t.readU64 (cv i + ABI.accDataLenOffset) = s.readU64 (vs[i]'(by omega) + ABI.accDataLenOffset) := by
    obtain ⟨key, own, sz⟩ := callee_header_from_caller wire geom marshal h.serialized.headers stack i hi
    exact ⟨key.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).key,
      own.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).owner,
      sz.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).dataLen⟩
  have infoLen (i : Nat) (hi : i < inv.infos.length) :
      (inv.infos[i]'hi).dataLen = s.readU64 (vs[i]'(by omega) + ABI.accDataLenOffset) := by
    rw [← (callee_header_of_transport geom marshal i hi).2.2.2]
    exact (header i hi).2.2
  have sizes : (inv.infos[0]'(by omega)).dataLen = DexOff.size ∧
      (inv.infos[1]'(by omega)).dataLen = PflOff.size ∧
      (inv.infos[3]'(by omega)).dataLen = 165 ∧
      (inv.infos[4]'(by omega)).dataLen = 82 ∧
      (inv.infos[5]'(by omega)).dataLen = 165 := by
    simp only [infoLen, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ]
    exact ⟨h.dexLength, h.portfolioLength, h.spl.destSz, h.spl.mintSz, h.spl.vaultSz⟩
  have dataSpan (i : Nat) (hi : i < inv.infos.length) :
      SpanValid (vs[i]'(by omega)).dataPtr (inv.infos[i]'hi).dataLen := by
    have hd := h.serialized.headers _ (mem i hi)
    have bd := h.serialized.bounds _ (mem i hi)
    have upper := hd.2
    have dp := dataPtr_toNat_of_lt (a := vs[i]'(by omega)) (by omega)
    rw [infoLen]
    constructor
    · rw [dp]
      have := hd.1
      omega
    · rw [dp]
      omega
  have byte (i : Nat) (hi : i < inv.infos.length) (off : Nat)
      (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
      t.mem ((cv i).dataPtr + UInt64.ofNat off) =
        s.mem ((vs[i]'(by omega)).dataPtr + UInt64.ofNat off) := by
    refine (initial_byte_from_caller wire stack geom marshal i hi off fit).trans ?_
    have span := dataSpan i hi
    have offNat : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by
      change off < 2 ^ 64
      have := UInt64.toNat_lt (inv.infos[i]'hi).dataLen
      omega)
    have inside : inSpan (vs[i]'(by omega)).dataPtr (inv.infos[i]'hi).dataLen
        ((vs[i]'(by omega)).dataPtr + UInt64.ofNat off) := by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by
        rw [offNat]
        have := span.2
        omega), offNat]
      omega
    exact ((frame.accMemUnchanged span (by
      change Avoids (vs[i]'(by omega)).dataPtr (inv.infos[i]'hi).dataLen (Wall a)
      rw [infoLen]
      exact h.dataClear _ (mem i hi))) _ inside).symm
  have dataBytes (i : Nat) (hi : i < inv.infos.length) (off : UInt64) (n : Nat)
      (fit : off.toNat + n ≤ (inv.infos[i]'hi).dataLen.toNat) :
      memReadBytes t.mem ((cv i).dataPtr + off) n =
        memReadBytes s.mem ((vs[i]'(by omega)).dataPtr + off) n := by
    apply bytes_eq_of_offsets
    intro k hk
    rw [← UInt64.ofNat_toNat (x := off), UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add]
    exact byte i hi (off.toNat + k) (by omega)
  have word (i : Nat) (hi : i < inv.infos.length) (off : UInt64)
      (fit : off.toNat + 8 ≤ (inv.infos[i]'hi).dataLen.toNat) :
      t.readU64 ((cv i).dataPtr + off) = s.readU64 ((vs[i]'(by omega)).dataPtr + off) := by
    have eq := dataBytes i hi off 8 fit
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes] at eq
    exact u64ToLeBytes_injective eq
  have bounds (i : Nat) (hi : i < inv.infos.length) :
      inAccMem (cv i) (88 + (inv.infos[i]'hi).dataLen.toNat) :=
    calleeView_inAccMem geom marshal i hi
  have disjoint (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length) (ne : i ≠ j) :
      spansDisjoint (cv i) (88 + (inv.infos[i]'hi).dataLen)
        (cv j) (88 + (inv.infos[j]'hj).dataLen) := callee_disjoint geom marshal i j hi hj ne
  have fullNat (i : Nat) (hi : i < inv.infos.length) :
      (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat := by
    exact u64_add_toNat_noWrap (by
      have := (bounds i hi).2
      change 88 + _ < 2 ^ 64
      omega)
  have addr (i : Nat) (hi : i < inv.infos.length) (off : Nat)
      (fit : off ≤ 88 + (inv.infos[i]'hi).dataLen.toNat) :
      (cv i + UInt64.ofNat off).toNat = (cv i).toNat + off := by
    apply u64_add_ofNat_toNat_noWrap
    have := (bounds i hi).2
    omega
  have subDisjoint (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length)
      (o n p q : Nat) (fi : o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat)
      (fj : p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat)
      (sep : i ≠ j ∨ o + n ≤ p ∨ p + q ≤ o) :
      spansDisjoint (cv i + UInt64.ofNat o) (UInt64.ofNat n)
        (cv j + UInt64.ofNat p) (UInt64.ofNat q) := by
    have bi := (bounds i hi).2
    have bj := (bounds j hj).2
    have nn : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (by
      change n < 2 ^ 64
      omega)
    have qn : (UInt64.ofNat q).toNat = q := UInt64.toNat_ofNat_of_lt (by
      change q < 2 ^ 64
      omega)
    unfold spansDisjoint
    rw [addr i hi o (by omega), addr j hj p (by omega), nn, qn]
    by_cases eq : i = j
    · subst j
      rcases sep with ne | left | right
      · exact False.elim (ne rfl)
      · left
        omega
      · right
        omega
    · have dj := disjoint i j hi hj eq
      unfold spansDisjoint at dj
      rw [fullNat i hi, fullNat j hj] at dj
      rcases dj with left | right
      · left
        omega
      · right
        omega
  have clear (i : Nat) (hi : i < inv.infos.length) (j : Nat) (hj : j < inv.infos.length)
      (off : Nat) (fit : off + 8 ≤ (inv.infos[j]'hj).dataLen.toNat) :
      Avoids (cv i) 88 (inSpan ((cv j).dataPtr + UInt64.ofNat off) 8) := by
    apply Avoids.span
    change spansDisjoint (cv i) 88 (cv j + 88 + UInt64.ofNat off) 8
    rw [UInt64.add_assoc]
    change spansDisjoint (cv i) 88 (cv j + (UInt64.ofNat 88 + UInt64.ofNat off)) 8
    rw [← UInt64.ofNat_add]
    have sep : i ≠ j ∨ 0 + 88 ≤ 88 + off ∨ 88 + off + 8 ≤ 0 := by
      by_cases eq : i = j
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl eq
    simpa only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 88 = 88 from rfl,
      show UInt64.ofNat 8 = 8 from rfl, UInt64.add_zero] using
      subDisjoint i j hi hj 0 88 (88 + off) 8 (by omega) (by omega) sep
  refine {
    collateral := callee_collateral_of_general h frame plain step allocated wire geom marshal priv bytes
    parsed := ?_
    opcode := (callee_ix_read geom.ixLen bytes marshal).1
    fresh := callee_fresh_of_general h frame plain step wire geom marshal
    room := (callee_stack_room marshal).1
    five := ?_
    headerMem := ?_
    headerClear := ?_ }
  · have valid := validSerializedInput_of_mem_eq (s1 := cs) (s2 := t) rfl
      (marshalCpiCalleeState_valid_input marshal)
    simpa only [cpiCalleeAccSpecs_length geom.resolve] using valid.parseIxOnly_valid
  · have w1 (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :=
      word 1 (by omega) off (by rwa [sizes.2.1])
    simp only [vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ] at w1
    rw [w1 PflOff.totalIm (by decide), w1 PflOff.capital (by decide),
      w1 PflOff.totalLockedMm (by decide)]
    exact h.five
  · intro i hi
    change inAccMem (cv i) 88
    have bd := bounds i hi
    exact ⟨bd.1, by have := bd.2
                    omega⟩
  · intro i hi x hx writes
    rcases writes with cap | total | balance | vault | dest
    · exact clear i hi 1 (by omega) PflOff.capital.toNat
        (by rw [sizes.2.1]
            decide) x hx cap
    · exact clear i hi 0 (by omega) DexOff.totalCapital.toNat
        (by rw [sizes.1]
            decide) x hx total
    · exact clear i hi 0 (by omega) DexOff.vaultBalance.toNat
        (by rw [sizes.1]
            decide) x hx balance
    · exact clear i hi 5 (by omega) 64 (by
      rw [sizes.2.2.2.2]
      decide) x hx vault
    · exact clear i hi 3 (by omega) 64 (by
      rw [sizes.2.2.1]
      decide) x hx dest

theorem payment_access_of_general {s u : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true) :
    TrailPaymentAccess u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) := by
  have seven : 7 ≤
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    rw [geom.lengthEq]
    simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨seven, payment_writable_of_transport wire geom priv, ?_, ?_, ?_⟩
  all_goals
    simp only [wire.infos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero,
      expectedCpiInfo, WViews, vtViewsTrail, List.cons_append, List.nil_append]
  · exact h.portfolioLength ▸ Nat.le_refl _
  · have sz : s.readU64 (a.destTok + ABI.accDataLenOffset) = 165 := h.spl.destSz
    rw [sz]
    decide
  · have sz : s.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 := h.spl.vaultSz
    rw [sz]
    decide

/-- General caller read facts survive the vault prefix for every nonempty trail up to eight markets. -/
theorem stable_core_op7_of_general {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    StableCoreOp7TrailReadFacts s a mkts amount := by
  intro P frame plain step
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: WViews a mkts) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have key := (hdr a.percProg (by simp)).key
  have serial := h.serialized.mem_frame frame
    (fun v hv => h.headerClear v (List.mem_cons_of_mem _ hv))
  have fields : P.cpiHandler = s.cpiHandler ∧ P.slot = s.slot ∧
      P.txDataAllocated = s.txDataAllocated := by
    obtain ⟨m, stk, rfl⟩ := plain
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fallback, ?_, fields.2.2 ▸ budget, ?_⟩
  · rw [fields.1, fields.2.1, key]
    exact handler
  · intro u allocated wire
    dsimp only
    intro bytes priv
    have order :
        (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries.map
          (·.1) = WViews a mkts := by
      simp [VLTrail, vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, WViews, vtViewsTrail,
        List.map_map, Function.comp_def]
    change CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts) at wire
    obtain ⟨raw, marshal, geom, _, _⟩ := trail_transport_of_serialized (k := mkts.length) wire
      (Nat.le_trans step.2 h.room.2) serial order
      (by simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil])
      h.eight rfl h.program
    refine ⟨geom, ?_, fun cs hm =>
      callee_open_of_general h frame plain step allocated wire geom hm priv bytes⟩
    have seven : 7 ≤
        ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
          a.dexVault a.tokProg mkts).call.inv u).infos.length := by
      rw [geom.lengthEq]
      simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
      omega
    refine ⟨seven, payment_writable_of_transport wire geom priv, ?_, ?_, ?_⟩
    all_goals
      simp only [wire.infos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero,
        expectedCpiInfo, WViews, vtViewsTrail, List.cons_append, List.nil_append]
    · rw [(hdr a.vaultPfl (by simp [WViews, vtViewsTrail])).dataLen, h.portfolioLength]
      exact Nat.le_refl _
    · have sz : s.readU64 (a.destTok + ABI.accDataLenOffset) = 165 := h.spl.destSz
      rw [(hdr a.destTok (by simp [WViews, vtViewsTrail])).dataLen, sz]
      decide
    · have sz : s.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 := h.spl.vaultSz
      rw [(hdr a.dexVault (by simp [WViews, vtViewsTrail])).dataLen, sz]
      decide

open Percolator.PercolatorVault

theorem vault_withdraw_open_lp_dispatch_general {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (general : 0 < (payoutOfFull a ix s).toNat →
      GeneralOp7TrailHyps s a mkts (payoutOfFull a ix s))
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) := by
  exact vault_withdraw_open_lp_of_core_op7 input a mkts ix progId s hOpen safe hdr room align layT nh fh
    h qh BH PH (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

theorem vault_withdraw_delayed_dispatch_general {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (general : 0 < (payoutOfFull a ix s).toNat →
      GeneralOp7TrailHyps s a mkts (payoutOfFull a ix s))
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  have _ := hOpen
  exact vault_withdraw_delayed_of_core_op7 input a mkts ix progId s hDelay hPendPos hBurnLe hMatured
    safe hdr room align layT nh fh h BH PH
    (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

theorem vault_delayed_request_and_dispatch_general {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hOpen : 1 ≤ mktsW.length ∧ mktsW.length ≤ 8)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (general : 0 < (payoutOfFull a ixW s1').toNat →
      GeneralOp7TrailHyps s1' a mktsW (payoutOfFull a ixW s1'))
    (fallback : VerifyCpiHandler)
    (handler : s1'.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s1' a.percProg) (coreDispatchAtSlot s1'.slot) fallback)
    (budget : s1'.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (opcode : s1'.readU8 ixW.ptr = 3) :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      PercolatorVault.dispatch inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s1' (WViews a mktsW) x) ∧
      payoutOfFull a ixW s1' =
        (let reqShares := s0.readU64 (ixR.ptr + 1)
         let capAtReq := UInt64.ofNat (floorMulDiv reqShares.toNat
           (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
             s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
           (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
         let live := payoutOf a ixW s1'
         let capLim := UInt64.ofNat (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat capAtReq.toNat reqShares.toNat)
         if live ≤ capLim then live else capLim) ∧
      (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
        v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  have _ := hOpen
  exact vault_delayed_request_and_dispatch_of_core_op7 inputR inputW r a mktsR mktsW ixR ixW
    progIdR progIdW s0 s1' hDelay hdrR roomR alignR layR rh fhR hMatured hBurnLeReq hSync safe hdrW
    roomW alignW layT nhW fhW hB1W BH PH
    (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

#print axioms vault_withdraw_open_lp_dispatch_general
#print axioms vault_withdraw_delayed_dispatch_general
#print axioms vault_delayed_request_and_dispatch_general

#print axioms stable_core_op7_of_general
#print axioms callee_open_of_general
#print axioms callee_collateral_of_general
#print axioms callee_fresh_of_general
#print axioms trail_transport_of_serialized
#print axioms coreDispatchAtSlot_of_sameTx_clock

end Percolator.Verify.TypedVaultOpenTrailGeneral

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenTrailGeneral."
