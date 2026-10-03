/-
  The descent of the symbolic SWITCH's BC access.

  BC's `Eval-Switch-Symbolic` accesses a place at type `symbolic s bool` and
  writes the selected singleton at the accessed path. Following that access
  through the LLBCα binding either reaches the observed tagged literal along a
  physical spine (`SpineCtx`), or stops at the first shared borrow, whose
  current view BC accessed and wrote. This is the analogue, for a symbolic
  target, of `updateView_of_access` (Refinement/ViewUpdate/ViewUpdate.lean).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.SpineCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate
import all BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

open private BorrowCheck.BC.Value.BlockedAdtAccess bcWrite_nil_inv bcWrite_box_inv
  bcWrite_mutBorrow_inv bcWrite_shrBorrow_inv bcWrite_mutLoan_inv bcWrite_shrLoan_inv
  bcWrite_tuple_inv bcWrite_cons_inv bcWrite_resLoan_inv
  from BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate

/-- The result of the descent at a value `v` whose image BC accessed at the
    target `symbolic s bool` and wrote `τ_n`, giving `τ'`: either the observed
    tagged literal behind a physical spine, or the first shared borrow on the
    path, with BC's access and write inside its current view. -/
def SymbolicDescentOutcome (Γ : LftCtx) (s : SymbolId) (τ_n : BC.Value)
    (v : Value) (τ' : BC.Value) : Prop :=
  (∃ (C : SpineCtx) (c : Bool), C.Valid ∧
    v = C.plug (.lit (some (s, true)) ⟨false, .bool c⟩) ∧
    ∀ x : Value, x.toBC = τ_n → (C.plug x).toBC = τ') ∨
  (∃ (C : SpineCtx) (ℓ : LoanId) (P_b : Projs) (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (σ σ' : BC.Value) (Q : Projs) (Pi_b : BC.PathElems),
    C.Valid ∧ v = C.plug (.shrBorrow ℓ P_b α₀ τ₀ α σ) ∧ α ≠ none ∧
    BC.Access Γ σ Q .immut (.symbolic s .bool) Pi_b ∧
    BC.Write σ Pi_b τ_n σ' ∧
    ∀ x : Value, x.toBC = .shrBorrow α σ' → (C.plug x).toBC = τ')

private theorem SymbolicDescentOutcome.map {Γ : LftCtx} {s : SymbolId} {τ_n : BC.Value}
    {v w : Value} {τ' τ'' : BC.Value}
    (wrap : SpineCtx → SpineCtx) (K : Value → Value)
    (hvalid : ∀ {C : SpineCtx}, C.Valid → (wrap C).Valid)
    (hplug : ∀ (C : SpineCtx) (x : Value), (wrap C).plug x = K (C.plug x))
    (hv : v = K w)
    (hbc : ∀ u : Value, u.toBC = τ'' → (K u).toBC = τ')
    (h : SymbolicDescentOutcome Γ s τ_n w τ'') :
    SymbolicDescentOutcome Γ s τ_n v τ' := by
  rcases h with ⟨C, c, hC, hw, hcont⟩ |
    ⟨C, ℓ, P_b, α₀, τ₀, α, σ, σ', Q, Pi_b, hC, hw, hα, hacc, hwr, hcont⟩
  · refine Or.inl ⟨wrap C, c, hvalid hC, by rw [hplug, hv, hw], ?_⟩
    intro x hx
    rw [hplug]
    exact hbc _ (hcont x hx)
  · refine Or.inr ⟨wrap C, ℓ, P_b, α₀, τ₀, α, σ, σ', Q, Pi_b, hvalid hC,
      by rw [hplug, hv, hw], hα, hacc, hwr, ?_⟩
    intro x hx
    rw [hplug]
    exact hbc _ (hcont x hx)

private theorem _root_.BorrowCheck.BC.Access.not_from_blocked_symbolic
    {Γ : LftCtx} {source : BC.Value} {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa}
    {s : SymbolId} {τ_lit : BC.Literal.Ty}
    (ha : BC.Access Γ source P k (.symbolic s τ_lit) Pi)
    (hb : source.BlockedAdtAccess Γ) : False := by
  cases ha with
  | base hp ht hPi => subst source; exact hb
  | enterMutableLoan hv hd hp hPi hi => subst hv; exact hb hd
  | enterReservedLoan hv hl hk hp hPi hi =>
      subst hv
      exact BC.LftDead.iff_not_liveNonempty.mp hb hl
  | derefBox hv hp hPi hi | derefMutBorrow hv hp hPi hk hi
  | derefSharedBorrow hv hp hPi hk hi | enterSharedLoan hv hk hp hPi hi
  | fieldTuple hv hg hp hPi hi | fieldCons hv hg hp hPi hi =>
      subst hv
      exact hb

private theorem literal_toBC_bool {l : Literal} (h : l.toBC = .bool) :
    ∃ c, l = ⟨false, .bool c⟩ := by
  obtain ⟨t, lit⟩ := l
  cases t with
  | true => simp [Literal.toBC] at h
  | false =>
      cases lit with
      | bool c => exact ⟨c, rfl⟩
      | u32 n | i32 n => simp [Literal.toBC, BC.Literal.Val.ty] at h

set_option maxRecDepth 2048 in
/-- Follow BC's access at `symbolic s bool` through a well-formed value. -/
theorem symbolicDescent {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {s : SymbolId} {Α : BC.LftSet} {v : Value}
    {τ τ' τ_n : BC.Value} {P : Projs} {Pi : BC.PathElems}
    (hw : v.WellFormed D Δ Γ Α)
    (hl : v.AllValidLifetimes Γ) (hclosed : v.ClosedCycles) (hto : v.toBC = τ)
    (ha : BC.Access Γ τ P .immut (.symbolic s .bool) Pi)
    (hwrite : BC.Write τ Pi τ_n τ') :
    SymbolicDescentOutcome Γ s τ_n v τ' := by
  subst τ
  cases v with
  | lit q l =>
      cases q with
      | none =>
          simp only [Value.toBC] at ha
          cases ha with
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
          | enterSharedLoan hv | fieldTuple hv | fieldCons hv | enterReservedLoan hv => cases hv
      | some tag =>
          obtain ⟨s', visible⟩ := tag
          cases visible with
          | false =>
              simp only [Value.toBC] at ha
              cases ha with
              | base hp ht hPi => cases ht
              | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
              | enterSharedLoan hv | fieldTuple hv | fieldCons hv
              | enterReservedLoan hv => cases hv
          | true =>
              simp only [Value.toBC] at ha hwrite
              cases ha with
              | base hp ht hPi =>
                  subst hp; subst hPi
                  injection ht with hs hlit
                  subst hs
                  obtain ⟨c, rfl⟩ := literal_toBC_bool hlit.symm
                  have hout := bcWrite_nil_inv hwrite
                  subst τ'
                  exact Or.inl ⟨.hole, c, trivial, rfl, fun x hx => hx⟩
              | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
              | enterSharedLoan hv | fieldTuple hv | fieldCons hv
              | enterReservedLoan hv => cases hv
  | ifThenElse s b child other =>
      cases b with
      | false | true =>
          simp only [Value.toBC] at ha
          cases ha with
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
          | enterSharedLoan hv | fieldTuple hv | fieldCons hv | enterReservedLoan hv => cases hv
  | var | bot | activatedResBorrow =>
      exact (ha.not_from_blocked_symbolic (by
        simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
  | resBorrow res =>
      cases res with
      | false => exact ((hw.2.2.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked_symbolic (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
  | cyclicMutLoan => exact hclosed.root_not_target.elim
  | cyclicResBorrow => exact hclosed.cyclicResBorrow_elim.elim
  | mutLoan vis ℓ a₀ a f ts =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked_symbolic (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess]
            exact fun hd => hd.not_live hl.2.1)).elim
  | virtualMutLoan a₀ a child f ts =>
      exact (ha.not_from_blocked_symbolic (by
        simp only [Value.toBC, BC.Value.BlockedAdtAccess]
        exact fun hd => hd.not_live hl.2.1)).elim
  | cyclicResLoan vis ℓ b₀ b f ts child =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked_symbolic (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess]
            exact fun hd => hd.not_live hl.2.1)).elim
  | activatedResLoan a p c b f child =>
      exact (ha.not_from_blocked_symbolic (by
        simpa only [Value.toBC, BC.Value.BlockedAdtAccess] using hw.1)).elim
  | deadMutBorrow a p c child =>
      have hd : BC.LftDead Γ a := by
        cases child with
        | none => exact hw.2.1
        | some => exact hw.2.1
      have hla : BC.LftLiveOpt Γ a := by
        cases child with
        | none => exact hl.1
        | some => exact hl.1
      cases a with
      | some a => exact (hd.not_live hla).elim
      | none =>
          exact (ha.not_from_blocked_symbolic (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
  | deadShrBorrow a t child =>
      have hd : BC.LftDead Γ a := by
        cases child with
        | none => exact hw.1
        | some => exact hw.1
      have hla : BC.LftLiveOpt Γ a := by
        cases child with
        | none => exact hl.1
        | some => exact hl.1
      cases a with
      | some a => exact (hd.not_live hla).elim
      | none =>
          exact (ha.not_from_blocked_symbolic (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
  | cyclicMutBorrow ℓ a p c child =>
      cases a with
      | some a => exact (hw.2.1.not_live hl.1).elim
      | none =>
          exact (ha.not_from_blocked_symbolic (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
  | box child =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | derefBox hv hP hPi ha =>
          cases hv; subst P; subst Pi
          obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_box_inv hwrite
          have hresult := symbolicDescent (v := child) hw hl hclosed.unbox rfl ha hchildWrite
          exact hresult.map SpineCtx.box Value.box (fun hC => hC) (fun _ _ => rfl) rfl
            (fun u hu => by simp only [Value.toBC, hu])
      | base hp ht hPi => cases ht
      | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv | enterSharedLoan hv
      | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | mutBorrow ℓ a₀ a p child =>
      simp only [Value.toBC] at ha hwrite
      cases a with
      | none => exact (ha.not_from_blocked_symbolic trivial).elim
      | some a =>
          cases ha with
          | derefMutBorrow hv hP hPi hk ha =>
              cases hv; subst P; subst Pi
              obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_mutBorrow_inv hwrite
              have hresult := symbolicDescent hw.2.2.1 hl.2.2.2
                (hclosed.child (e := .deref) trivial rfl) rfl ha hchildWrite
              exact hresult.map (SpineCtx.mutBorrow ℓ a₀ (some a) p)
                (Value.mutBorrow ℓ a₀ (some a) p) (fun hC => hC) (fun _ _ => rfl) rfl
                (fun u hu => by simp only [Value.toBC, hu])
          | base hp ht hPi => cases ht
          | derefBox hv | derefSharedBorrow hv | enterMutableLoan hv | enterSharedLoan hv
          | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | shrBorrow ℓ Pb a₀ initial a current =>
      simp only [Value.toBC] at ha hwrite
      cases a with
      | none => exact (ha.not_from_blocked_symbolic trivial).elim
      | some a =>
          cases ha with
          | derefSharedBorrow hv hP hPi hk ha =>
              cases hv; subst P; subst Pi
              obtain ⟨out, rfl, hw⟩ := bcWrite_shrBorrow_inv hwrite
              refine Or.inr ⟨.hole, ℓ, Pb, a₀, initial, some a, current, out, _, _,
                trivial, rfl, by simp, ha, hw, fun x hx => hx⟩
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | enterMutableLoan hv | enterSharedLoan hv
          | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | resLoan res ℓ a₀ a p child vis b₀ b f ts =>
      cases vis with
      | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hl.2.2.1).elim
      | true =>
          cases res with
          | false =>
              exact (ha.not_from_blocked_symbolic (by
                simp only [Value.toBC, BC.Value.BlockedAdtAccess]
                exact fun hd => (hd.leDead hw.2.1).not_live hl.2.2.1)).elim
          | true =>
              simp only [Value.toBC] at ha hwrite
              cases ha with
              | enterReservedLoan hv hα hk hP hPi ha =>
                  cases hv; subst P; subst Pi
                  obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_resLoan_inv hwrite
                  have hresult := symbolicDescent hw.2.2.2.1 hl.2.2.2.2.1
                    (hclosed.child (e := .loan) trivial rfl) rfl ha hchildWrite
                  exact hresult.map (SpineCtx.resLoan ℓ a₀ a p true b₀ b f ts)
                    (fun u => Value.resLoan true ℓ a₀ a p u true b₀ b f ts)
                    (fun hC => hC) (fun _ _ => rfl) rfl
                    (fun u hu => by simp only [Value.toBC, hu])
              | base hp ht hPi => cases ht
              | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
              | enterSharedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | shrLoan vis ℓ a child =>
      cases vis with
      | false =>
          simp only [Value.toBC] at ha hwrite
          have hresult := symbolicDescent hw.2 hl.2
            (hclosed.child (e := .loan) trivial rfl) rfl ha hwrite
          exact hresult.map (SpineCtx.shrLoan false ℓ a) (Value.shrLoan false ℓ a)
            (fun hC => hC) (fun _ _ => rfl) rfl
            (fun u hu => by simpa only [Value.toBC] using hu)
      | true =>
          simp only [Value.toBC] at ha hwrite
          cases ha with
          | enterSharedLoan hv hk hP hPi ha =>
              cases hv; subst P; subst Pi
              obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_shrLoan_inv hwrite
              have hresult := symbolicDescent hw.2 hl.2
                (hclosed.child (e := .loan) trivial rfl) rfl ha hchildWrite
              exact hresult.map (SpineCtx.shrLoan true ℓ a) (Value.shrLoan true ℓ a)
                (fun hC => hC) (fun _ _ => rfl) rfl
                (fun u hu => by simp only [Value.toBC, hu])
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
          | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | fakeMutLoan a child =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | enterMutableLoan hv hd hP hPi ha =>
          cases hv; subst P; subst Pi
          obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_mutLoan_inv hwrite
          have hresult := symbolicDescent (v := child) hw hl.2
            (hclosed.child (e := .loan) trivial rfl) rfl ha hchildWrite
          exact hresult.map (SpineCtx.fakeMutLoan a) (Value.fakeMutLoan a)
            (fun hC => hC) (fun _ _ => rfl) rfl
            (fun u hu => by simp only [Value.toBC, hu])
      | base hp ht hPi => cases ht
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterSharedLoan hv
      | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | tuple vs =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | fieldTuple hv hget hP hPi ha =>
          cases hv; subst P; subst Pi
          rename_i leaf i P Pi
          obtain ⟨hindex, he⟩ := List.getElem?_eq_some_iff.mp hget
          have hiv : i < vs.length := by simpa only [List.length_map] using hindex
          have hleaf : vs[i].toBC = leaf := by simpa only [List.getElem_map] using he
          obtain ⟨old, out, hget', rfl, hchildWrite⟩ := bcWrite_tuple_inv hwrite
          cases Option.some.inj (hget.symm.trans hget')
          have hresult := symbolicDescent (Values.WellFormed.get hw i hiv)
            (Values.AllValidLifetimes.get hl i hiv)
            (hclosed.child (e := .field i) trivial
              (by simpa only [Value.childAt] using List.getElem?_eq_getElem hiv))
            hleaf ha hchildWrite
          exact hresult.map (SpineCtx.tuple vs i) (fun u => Value.tuple (vs.set i u))
            (fun hC => ⟨hiv, hC⟩) (fun _ _ => rfl)
            (by rw [List.set_getElem_self])
            (fun u hu => by simp only [Value.toBC, List.map_set, hu])
      | base hp ht hPi => cases ht
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
      | enterSharedLoan hv | enterReservedLoan hv | fieldCons hv => cases hv
  | adt U n cons as args vs =>
      cases cons with
      | false =>
          cases as with
          | none =>
              obtain ⟨⟨Td, hT, hshape, hrest⟩, htail⟩ := hw
              cases hshape.mpr rfl
          | some as =>
              simp only [Value.toBC] at ha
              cases ha with
              | base hp ht hPi => cases ht
              | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
              | enterSharedLoan hv | enterReservedLoan hv | fieldTuple hv
              | fieldCons hv => cases hv
      | true =>
          simp only [Value.toBC] at ha hwrite
          cases ha with
          | fieldCons hv hget hP hPi ha =>
              cases hv; subst P; subst Pi
              rename_i leaf i P Pi
              obtain ⟨hindex, he⟩ := List.getElem?_eq_some_iff.mp hget
              have hiv : i < vs.length := by simpa only [List.length_map] using hindex
              have hleaf : vs[i].toBC = leaf := by simpa only [List.getElem_map] using he
              obtain ⟨old, out, hget', rfl, hchildWrite⟩ := bcWrite_cons_inv hwrite
              cases Option.some.inj (hget.symm.trans hget')
              have hvl : Values.AllValidLifetimes Γ vs := by
                cases as with
                | none => exact hl
                | some => exact hl.2.2
              have hresult := symbolicDescent (Values.WellFormed.get hw.2.1 i hiv)
                (Values.AllValidLifetimes.get hvl i hiv)
                (hclosed.child (e := .field i) trivial
                  (by simpa only [Value.childAt] using List.getElem?_eq_getElem hiv))
                hleaf ha hchildWrite
              exact hresult.map (SpineCtx.adt U n as args vs i)
                (fun u => Value.adt U n true as args (vs.set i u))
                (fun hC => ⟨hiv, hC⟩) (fun _ _ => rfl)
                (by rw [List.set_getElem_self])
                (fun u hu => by simp only [Value.toBC, List.map_set, hu])
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
          | enterSharedLoan hv | enterReservedLoan hv | fieldTuple hv => cases hv
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

/-- The descent lifted to the binding of the accessed variable: the binding
    `root` at the current-frame index `i` of `p.var` is either a spine to the
    observed tagged literal or a spine to the first shared borrow, and BC's
    written environment is the image of the corresponding single-binding
    update. -/
theorem symbolicDescentPlace {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path} {s : SymbolId}
    {τ_n : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.symbolic s .bool) π)
    (hwr : BC.EnvWrite Ω.toBC π τ_n Ω_c) :
    ∃ (i : Nat) (root : Value), Ω.findVarPos p.var = some i ∧ Ω.lookup i = some root ∧
      ((∃ (C : SpineCtx) (c : Bool), C.Valid ∧
          root = C.plug (.lit (some (s, true)) ⟨false, .bool c⟩) ∧
          ∀ x : Value, x.toBC = τ_n → (Ω.update i (C.plug x)).toBC = Ω_c) ∨
       (∃ (C : SpineCtx) (ℓ : LoanId) (P_b : Projs) (α₀ : Lifetime) (τ₀ : BC.Value)
          (α : Option Lifetime) (σ σ' : BC.Value) (Q : Projs) (Pi_b : BC.PathElems),
          C.Valid ∧ root = C.plug (.shrBorrow ℓ P_b α₀ τ₀ α σ) ∧ α ≠ none ∧
          BC.Access Γ σ Q .immut (.symbolic s .bool) Pi_b ∧
          BC.Write σ Pi_b τ_n σ' ∧
          ∀ x : Value, x.toBC = .shrBorrow α σ' → (Ω.update i (C.plug x)).toBC = Ω_c)) := by
  have hwfE : Env.WellFormedAndLive D Δ Γ Ω := by
    have h := hinv.core.wellFormedAndLive
    rwa [Env.consAnonList_nil] at h
  have hccE : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  cases hacc with
  | @base i_r σ Pi_r hfind_r hlook_r hacc_inner hpath =>
      subst hpath
      obtain ⟨i_l, v_b, hfind_l, hlook_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind_r hlook_r
      cases hwr with
      | @base old_r out_r hlook_wr hwrite_r hΩc =>
          have hσ : σ = old_r := Option.some.inj (hlook_r.symm.trans hlook_wr)
          subst hσ
          obtain ⟨b_l, hmem_l⟩ := Env.mem_bindings_of_lookup hlook_l
          have hwf_b : v_b.WellFormed D Δ Γ ∅ :=
            hwfE.bindingsWf (b_l, v_b) hmem_l
          have hal_b : v_b.AllValidLifetimes Γ := hwfE.allLive (b_l, v_b) hmem_l
          have hout := symbolicDescent hwf_b hal_b (hccE.root hlook_l)
            hto_eq hacc_inner hwrite_r
          have finish : ∀ {v_new : Value}, v_new.toBC = out_r →
              (Ω.update i_l v_new).toBC = Ω_c := by
            intro v_new hto_new
            subst hΩc
            obtain ⟨b_r, hget_r, hbrval⟩ := Option.map_eq_some_iff.mp hlook_wr
            obtain ⟨x_r, old_r'⟩ := b_r
            obtain ⟨b_lp, hget_l, hbval⟩ := Option.map_eq_some_iff.mp hlook_l
            subst hbval
            subst hbrval
            have hx : x_r = p.var := by
              rw [BC.Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind_r
              obtain ⟨hlt, hp, -⟩ := hfind_r
              have hget : Ω.toBC.bindings[i_r] = (x_r, old_r') :=
                Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget_r)
              rw [hget] at hp
              simpa using hp
            subst hx
            have hlt_l : i_l < Ω.curFrame.bindings.length := by
              have hf := hfind_l
              rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hf
              exact hf.1
            have hget_lc : Ω.curFrame.bindings[i_l]? = some b_lp := by
              rw [Env.curFrame_bindings_getElem? hlt_l]
              exact hget_l
            have hupdb := bindingsToBC_update hto_new
              hfind_l hget_lc hfind_r hget_r
            have hget_r' :
                (bindingsToBC Ω.curFrame.bindings)[i_r]? =
                  some (p.var, old_r') := hget_r
            unfold Env.toBC BC.Env.update
            rw [Env.curFrame_bindings_update Ω i_l v_new hget_lc]
            simp only [hget_r']
            exact congrArg BC.Env.mk hupdb
          refine ⟨i_l, v_b, hfind_l, hlook_l, ?_⟩
          rcases hout with ⟨C, c, hC, hroot, hcont⟩ |
            ⟨C, ℓ, P_b, α₀, τ₀, α, σ_b, σ_b', Q, Pi_b, hC, hroot, hα, hacc_b, hwr_b, hcont⟩
          · exact Or.inl ⟨C, c, hC, hroot, fun x hx => finish (hcont x hx)⟩
          · exact Or.inr ⟨C, ℓ, P_b, α₀, τ₀, α, σ_b, σ_b', Q, Pi_b, hC, hroot, hα, hacc_b,
              hwr_b, fun x hx => finish (hcont x hx)⟩

end BorrowCheck.LLBCA

end
