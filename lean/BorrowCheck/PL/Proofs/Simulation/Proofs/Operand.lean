module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.MoveRoot
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Merge
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Operands

An LLBC operand evaluation from a virtual state is matched by the PL evaluation
of the operand in the actual state; the LLBC result becomes a new pending root. -/

variable {D : BC.DeclCtx}

/-! ## Variables of operands -/

mutual

/-- The variables of the places of an operand. -/
def opVars : BC.Operand → List String
  | .move p => [p.var]
  | .copy p => [p.var]
  | .lit _ => []
  | .tuple ops => opsVars ops
  | .cons _ _ _ _ ops => opsVars ops

/-- The variables of the places of a list of operands. -/
def opsVars : List BC.Operand → List String
  | [] => []
  | op :: ops => opVars op ++ opsVars ops

end

/-- The variables of the places of an rvalue. -/
def rvVars : BC.Rvalue → List String
  | .op o | .unOp _ o | .cast o _ | .new o => opVars o
  | .mutBorrow p | .shrBorrow p | .resBorrow p => [p.var]
  | .binOp _ o₀ o₁ => opVars o₀ ++ opVars o₁
  | .fnPtr .. => []

theorem opsVars_getElem {ops : List BC.Operand} {k : Nat} (hk : k < ops.length) {x : String}
    (hx : x ∈ opVars ops[k]) : x ∈ opsVars ops := by
  induction ops generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons op ops ih =>
      cases k with
      | zero => exact List.mem_append_left _ hx
      | succ k => exact List.mem_append_right _ (ih (Nat.lt_of_succ_lt_succ hk) hx)

theorem nat_le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega

theorem fresh_string (L : List String) : ∃ s : String, s ∉ L := by
  refine ⟨String.ofList (List.replicate ((L.map String.length).sum + 1) 'x'), fun h => ?_⟩
  have hle : (String.ofList (List.replicate ((L.map String.length).sum + 1) 'x')).length ≤
      (L.map String.length).sum :=
    nat_le_sum_of_mem (List.mem_map_of_mem h)
  simp at hle
  omega

/-! ## Constructor field types -/

/-- For a field type whose lifetimes and type variables are bound by `T_d`, the
    PL instantiation of `Op-Cons` agrees with the LLBC one. -/
private theorem map_some_flatMap_free (αs : List BC.Lifetime) :
    List.map some (List.flatMap (fun a => [BC.LftVar.free a]) αs) =
      αs.map (fun x => some (BC.LftVar.free x)) := by
  induction αs with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

theorem operandSubst_eq_substDecl {T_d : BC.TypeDecl} {αs : List BC.Lifetime}
    {τs : List BC.Value} (hα : αs.length = T_d.lifetimes.length)
    (hτ : τs.length = T_d.typeVars.length) {τ : BC.Value}
    (hl : τ.allLifetimes ⊆ T_d.boundLifetimes) (ht : τ.typeVars ⊆ T_d.boundTypeVars) :
    τ.subst (PL.TypeDecl.operandSubst T_d αs τs) = τ.substDecl T_d (αs.map some) τs := by
  refine LLBCA.Call.subst_eq_substDecl_of_support τ (fun α hα' => ?_) (fun a ha => ?_)
  · have hm := hl hα'
    simp only [BC.TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨b, hb, rfl⟩ := hm
    obtain ⟨i, hi⟩ : ∃ i, T_d.lifetimes.findIdx? (fun b' => decide (b'.name = b.name)) = some i := by
      cases h : T_d.lifetimes.findIdx? (fun b' => decide (b'.name = b.name)) with
      | none =>
          rw [List.findIdx?_eq_none_iff] at h
          simpa using h b hb
      | some i => exact ⟨i, rfl⟩
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    simp [BC.TypeDecl.lftArg, hi, BC.Subst.applyLft, TypeDecl.operandSubst, BC.Subst.ofParams,
      List.findIdx?_map, ← List.map_eq_flatMap, Function.comp_def, List.getElem?_eq_getElem
          (show i < αs.length by omega)]
  · have hm := ht ha
    simp only [BC.TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨b, hb, rfl⟩ := hm
    obtain ⟨j, hj⟩ : ∃ j, T_d.typeVars.findIdx? (fun b' => decide (b'.name = b.name)) = some j := by
      cases h : T_d.typeVars.findIdx? (fun b' => decide (b'.name = b.name)) with
      | none =>
          rw [List.findIdx?_eq_none_iff] at h
          simpa using h b hb
      | some j => exact ⟨j, rfl⟩
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    have hbeq : (fun x : BC.TyVarBinder => x.name == b.name) =
        fun b' => decide (b'.name = b.name) := rfl
    simp [BC.TypeDecl.tyArg, hj, BC.Subst.applyTy, TypeDecl.operandSubst, BC.Subst.ofParams,
      List.findIdx?_map, Function.comp_def, hbeq, List.getElem?_eq_getElem (show j < τs.length by omega)]

/-! ## Copies -/

section Copy

theorem Copy.layRel {v w : LLBC.Value} (h : LLBC.Copy D v w) : LayRel D v w := by
  induction h with
  | lit hv hw =>
      subst hv hw
      exact LayRel.refl _
  | fnPtr hv hw =>
      subst hv hw
      exact LayRel.refl _
  | shrBorrow hv hw hc =>
      subst hv hw
      intro τ hτ
      simp only [LLBC.Value.layout, Option.some.injEq] at hτ
      subst hτ
      exact ⟨.shrBorrow LLBC.erasedLifetime _, by simp [LLBC.Value.layout], .shrBorrow rfl rfl hc⟩
  | tuple hv hw hlen _ ih =>
      subst hv hw
      intro τ hτ
      simp only [LLBC.Value.layout, Option.bind_eq_bind, Option.pure_def] at hτ
      obtain ⟨τs, hτs, hτe⟩ := Option.bind_eq_some_iff.mp hτ
      simp only [Option.some.injEq] at hτe
      subst hτe
      obtain ⟨τs', hτs', hlenτ, hall⟩ := mapM_layRel hlen ih τs hτs
      exact ⟨.tuple τs', by simp [LLBC.Value.layout, hτs'], .tuple rfl rfl hlenτ hall⟩
  | shrLoan hv _ ih =>
      subst hv
      intro τ hτ
      exact ih τ (by simpa [LLBC.Value.layout] using hτ)
  | adt hv hw =>
      subst hv hw
      intro τ hτ
      exact ⟨τ, by simpa [LLBC.Value.layout] using hτ, .refl rfl⟩

theorem Copy.plain {v w : LLBC.Value} (h : LLBC.Copy D v w) : Plain w := by
  induction h with
  | lit _ hw => exact .lit hw
  | fnPtr _ hw => exact .fnPtr hw
  | shrBorrow _ hw => exact .shrBorrow hw
  | tuple _ hw hlen _ ih =>
      subst hw
      refine .tuple rfl fun u hu => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ih i (hlen ▸ hi)
  | shrLoan _ _ ih => exact ih
  | adt _ hw hlen _ ih =>
      subst hw
      refine .adt rfl fun u hu => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ih i (hlen ▸ hi)

theorem Copy.layoutWf {v w : LLBC.Value} (h : LLBC.Copy D v w) (hwf : LayoutWf D v) :
    LayoutWf D w := by
  induction h with
  | lit hv hw =>
      subst hv hw
      exact hwf
  | fnPtr hv hw =>
      subst hv hw
      exact hwf
  | @shrBorrow _ _ _ _ τ' hv hw _ =>
      subst hw
      exact .intro ⟨.shrBorrow LLBC.erasedLifetime τ', by simp [LLBC.Value.layout]⟩
        (fun _ hu => by cases hu) trivial
  | @tuple v' w' vs ws hv hw hlen hall ih =>
      subst hv hw
      cases hwf with
      | intro hl hch _ =>
          obtain ⟨τ, hτ⟩ := hl
          obtain ⟨τ', hτ', _⟩ := Copy.layRel (.tuple rfl rfl hlen hall) τ hτ
          refine .intro ⟨τ', hτ'⟩ (fun u hu => ?_) trivial
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          exact ih i (hlen ▸ hi) (hch _ (List.getElem_mem _))
  | shrLoan hv _ ih =>
      subst hv
      cases hwf with
      | intro _ hch _ => exact ih (hch _ (List.mem_singleton_self _))
  | @adt v' w' T n τs vs ws hv hw hlen hall ih =>
      subst hv hw
      cases hwf with
      | intro hl hch hloc =>
          obtain ⟨τ, hτ⟩ := hl
          obtain ⟨τ', hτ', _⟩ := Copy.layRel (.adt rfl rfl hlen hall) τ hτ
          refine .intro ⟨τ', hτ'⟩ (fun u hu => ?_) ?_
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
            exact ih i (hlen ▸ hi) (hch _ (List.getElem_mem _))
          · obtain ⟨T_d, hT, hτl, hn, αs, hαs, hvl, hcomp⟩ := hloc
            refine ⟨T_d, hT, hτl, hn, αs, hαs, hlen.symm.trans hvl, fun i hi hi' => ?_⟩
            exact LayRel.compatible (Copy.layRel (hall i (by omega))) (hcomp i (by omega) hi')

/-- Every shared borrow of a copy comes from a shared borrow of the source, along
    fields and shared-loan contents. -/
theorem Copy.sb_bwd {v w : LLBC.Value} (h : LLBC.Copy D v w) :
    ∀ {X : LLBC.PathElems} {ℓ : LLBC.LoanId} {τ' : BC.Value},
      LLBC.Read w X (.shrBorrow ℓ τ') →
      ∃ X' τ, LLBC.Read v X' (.shrBorrow ℓ τ) ∧ BC.Compat D τ τ' ∧
        ∀ e ∈ X', e ≠ LLBC.PathElem.cycle := by
  induction h with
  | lit hv hw =>
      subst hv hw
      intro X ℓ τ' hr
      cases hr with
      | base _ he => cases he
      | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
      | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv
  | fnPtr hv hw =>
      subst hv hw
      intro X ℓ τ' hr
      cases hr with
      | base _ he => cases he
      | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
      | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv
  | shrBorrow hv hw hc =>
      subst hv hw
      intro X ℓ τ' hr
      cases hr with
      | base hX he =>
          cases he
          exact ⟨[], _, .base rfl rfl, hc, fun _ he => by cases he⟩
      | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
      | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv
  | tuple hv hw hlen _ ih =>
      subst hv hw
      intro X ℓ τ' hr
      cases hr with
      | base _ he => cases he
      | fieldTuple hv' hi hX hr' =>
          cases hv'
          subst hX
          obtain ⟨hil, hget⟩ := List.getElem?_eq_some_iff.mp hi
          subst hget
          obtain ⟨X', τ, hr₀, hc, hX'⟩ := ih _ (hlen ▸ hil) hr'
          refine ⟨.field _ :: X', τ, .fieldTuple rfl (List.getElem?_eq_getElem (hlen ▸ hil)) rfl hr₀,
            hc, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · simp
          · exact hX' e he
      | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
      | cyclicResLoan hv | fieldAdt hv => cases hv
  | adt hv hw hlen _ ih =>
      subst hv hw
      intro X ℓ τ' hr
      cases hr with
      | base _ he => cases he
      | fieldAdt hv' hi hX hr' =>
          cases hv'
          subst hX
          obtain ⟨hil, hget⟩ := List.getElem?_eq_some_iff.mp hi
          subst hget
          obtain ⟨X', τ, hr₀, hc, hX'⟩ := ih _ (hlen ▸ hil) hr'
          refine ⟨.field _ :: X', τ, .fieldAdt rfl (List.getElem?_eq_getElem (hlen ▸ hil)) rfl hr₀,
            hc, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · simp
          · exact hX' e he
      | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
      | cyclicResLoan hv | fieldTuple hv => cases hv
  | shrLoan hv _ ih =>
      subst hv
      intro X ℓ τ' hr
      obtain ⟨X', τ, hr₀, hc, hX'⟩ := ih hr
      refine ⟨.loan :: X', τ, .shrLoan rfl rfl hr₀, hc, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · simp
      · exact hX' e he

variable {H : Heap} {Ω : LLBC.Env} {σ : IdSubst}

theorem Copy.rel {v w : LLBC.Value} (h : LLBC.Copy D v w) :
    ∀ {n : Nat} {π π' : Path} {v_l : Value}, Rel D H Ω σ (n + 1) π v_l v →
      Rel D H Ω σ 1 π' v_l w := by
  induction h with
  | lit hv hw =>
      subst hv hw
      intro n π π' v_l hrel
      have hl := hrel.lit_inv
      subst hl
      exact .literal rfl rfl rfl hrel.localOK.1
  | fnPtr hv hw =>
      subst hv hw
      intro n π π' v_l hrel
      have hl := hrel.fnPtr_inv
      subst hl
      exact .fnPtr rfl rfl rfl hrel.localOK.1
  | shrBorrow hv hw hc =>
      subst hv hw
      intro n π π' v_l hrel
      obtain ⟨π'', τ_l, hvl, hσ, htgt⟩ := hrel.shrBorrow_inv
      have hlc := hrel.localOK.1
      subst hvl
      refine .shrBorrow rfl rfl rfl hσ (fun ρ_l v_r hsl => ?_)
        (hlc.layRel (Copy.layRel (.shrBorrow rfl rfl hc)))
      obtain ⟨x, hx, hxc, _⟩ := (htgt ρ_l v_r hsl).elim
      obtain ⟨τx, hτx, hcx⟩ := hxc
      exact .intro hx ⟨τx, hτx, .trans hcx hc⟩ (.zero rfl)
  | tuple hv hw hlen hall ih =>
      subst hv hw
      intro n π π' v_l hrel
      obtain ⟨vs_l, hvl, hlen', hrels⟩ := hrel.tuple_inv
      have hlc := hrel.localOK.1
      subst hvl
      refine .tuple (n := 0) rfl rfl rfl (hlen'.trans hlen) (fun i hi => ?_)
        (hlc.layRel (Copy.layRel (.tuple rfl rfl hlen hall)))
      exact ih i (hlen' ▸ hi) (hrels i hi)
  | shrLoan hv _ ih =>
      subst hv
      intro n π π' v_l hrel
      exact ih hrel.shrLoan_inv.2
  | adt hv hw hlen hall ih =>
      subst hv hw
      intro n π π' v_l hrel
      obtain ⟨vs_l, hvl, hlen', hrels⟩ := hrel.adt_inv
      have hlc := hrel.localOK.1
      subst hvl
      refine .adt (n := 0) rfl rfl rfl (hlen'.trans hlen) (fun i hi => ?_)
        (hlc.layRel (Copy.layRel (.adt rfl rfl hlen hall)))
      exact ih i (hlen' ▸ hi) (hrels i hi)

end Copy

/-! ## The operand simulation -/

theorem HeapRead.ofExt' {H H' : Heap} {π : Path} {w : Value} (hext : HeapExt H H')
    (h : HeapRead H π w) : HeapRead H' π w := by
  cases h with
  | base hπ hl hr =>
      subst hπ
      exact .base rfl (by rw [hext _ (Heap.mem_dom_of_lookup hl)]; exact hl) hr

theorem updAll_snoc (H : Heap) (φs : List BlockId) (vs : List Value) (hlen : φs.length = vs.length)
    (φ : BlockId) (v : Value) :
    updAll H (φs ++ [φ]) (vs ++ [v]) = (updAll H φs vs).update φ (.value v) := by
  induction φs generalizing H vs with
  | nil =>
      cases vs with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons φ' φs ih =>
      cases vs with
      | nil => cases hlen
      | cons v' vs => exact ih _ vs (Nat.succ.inj hlen)

theorem pendEnv_snoc (tmp : String) (φs : List BlockId) (φ : BlockId) :
    pendEnv tmp (φs ++ [φ]) = .binding tmp φ :: pendEnv tmp φs := by
  simp [pendEnv]

theorem read_lit_inv {lv : BC.Literal.Val} {X : LLBC.PathElems} {x : LLBC.Value}
    (h : LLBC.Read (.lit lv) X x) : X = [] ∧ x = .lit lv := by
  cases h with
  | base hX hx => exact ⟨hX, hx⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
  | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

theorem read_fnPtr_inv {f : String} {τs : List BC.Value} {X : LLBC.PathElems}
    {x : LLBC.Value} (h : LLBC.Read (.fnPtr f τs) X x) : X = [] ∧ x = .fnPtr f τs := by
  cases h with
  | base hX hx => exact ⟨hX, hx⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
  | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

theorem Reach.append {Ω : LLBC.Env} {X : LLBC.PathElems} :
    ∀ {ρ : LLBC.Path} {x : LLBC.Value}, Reach Ω ρ → LLBC.EnvRead Ω (ρ ++ X) x →
      (∀ e ∈ X, e ≠ LLBC.PathElem.cycle) → Reach Ω (ρ ++ X) := by
  induction X with
  | nil =>
      intro ρ x hr _ _
      rw [Sim.Path.append_nil]
      exact hr
  | cons e X ih =>
      intro ρ x hr hx hX
      obtain ⟨u, hu, hux⟩ := EnvRead.prefix hx
      obtain ⟨y, hy, _⟩ := Read.split (P := [e]) hux
      have hr' : Reach Ω (ρ ++ [e]) := .child hr hu hy (hX e (List.mem_cons_self ..)) rfl
      have hx' : LLBC.EnvRead Ω (ρ ++ [e] ++ X) x := by
        rw [Sim.Path.append_assoc]
        exact hx
      have := ih hr' hx' (fun e' he' => hX e' (List.mem_cons_of_mem _ he'))
      rw [Sim.Path.append_assoc] at this
      exact this

section Sim

variable {S : State} {tmp : String}

/-- Pushing a literal. -/
theorem VInv.pushLit {Hv : Heap} {Ω_p : Env} {Ω : LLBC.Env} (h : VInv D S tmp Hv Ω_p Ω)
    (lv : BC.Literal.Val) :
    ∃ φ, φ ∉ Hv.dom ∧ VInv D S tmp (Hv.update φ (.value (.lit lv))) (.binding tmp φ :: Ω_p)
      (Ω.cons (.named tmp) (.lit lv)) := by
  obtain ⟨σ, hn⟩ := h.nInv
  refine h.push hn (.lit rfl) (.intro ⟨lv.toType, by simp [LLBC.Value.layout]⟩
    (fun _ hu => by cases hu) trivial) (fun _ => .literal rfl rfl rfl ⟨lv.toType, lv.toType,
      by simp [Value.layout], by simp [LLBC.Value.layout], .refl rfl⟩)
    (fun _ _ _ hr => by cases (read_lit_inv hr).2) (fun _ _ _ hr => by cases (read_lit_inv hr).2)
    (by simp)

/-- Pushing a function pointer to a declared function. -/
theorem VInv.pushFnPtr {Hv : Heap} {Ω_p : Env} {Ω : LLBC.Env} (h : VInv D S tmp Hv Ω_p Ω)
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} (hf : D.HasFunDecl f f_d)
    (hlen : τs.length = f_d.typeVars.length) :
    ∃ φ, φ ∉ Hv.dom ∧ VInv D S tmp (Hv.update φ (.value (.fnPtr f τs)))
      (.binding tmp φ :: Ω_p) (Ω.cons (.named tmp) (.fnPtr f τs)) := by
  obtain ⟨σ, hn⟩ := h.nInv
  have hlr : (LLBC.Value.fnPtr f τs).layout D =
      some (f_d.sig (LLBC.FunDecl.erasedArgs f_d) (LLBC.FunDecl.erasedLayoutArgs f_d) τs) := by
    simp only [LLBC.Value.layout]
    rw [hf]
    rfl
  have hll : (Value.fnPtr f τs).layout D =
      some (f_d.sig (LLBC.FunDecl.erasedArgs f_d) (LLBC.FunDecl.erasedLayoutArgs f_d) τs) := by
    simp only [Value.layout]
    rw [hf]
    rfl
  refine h.push hn (.fnPtr rfl) (.intro ⟨_, hlr⟩ (fun _ hu => by cases hu) ⟨f_d, hf, hlen⟩)
    (fun _ => .fnPtr rfl rfl rfl ⟨_, _, hll, hlr, .refl rfl⟩)
    (fun _ _ _ hr => by cases (read_fnPtr_inv hr).2)
    (fun _ _ _ hr => by cases (read_fnPtr_inv hr).2)
    (by simp)

theorem EvalOp.simV (hD : D.WellFormed)
    {Ω_a Ω'_a : LLBC.Env} {op : BC.Operand}
    {v : LLBC.Value} (hop : LLBC.EvalOp D Ω_a op v Ω'_a) :
    ∀ {m : Nat} {Hv : Heap} {Ω_p : Env}, VInv D S tmp Hv Ω_p (vEnv tmp m Ω_a) →
      tmp ∉ opVars op →
      ∃ v_l φ, PL.EvalOp D S op v_l ∧ φ ∉ Hv.dom ∧
        VInv D S tmp (Hv.update φ (.value v_l)) (.binding tmp φ :: Ω_p)
          (vEnv tmp (m + 1) (LLBC.Env.consAnon v Ω'_a)) := by
  induction hop using LLBC.EvalOp.rec
    (motive_2 := fun Ω_a ops vs Ω'_a _ =>
      ∀ {m : Nat} {Hv : Heap} {Ω_p : Env}, VInv D S tmp Hv Ω_p (vEnv tmp m Ω_a) →
        tmp ∉ opsVars ops →
        ∃ vs_l φs, vs_l.length = ops.length ∧ φs.length = ops.length ∧
          (∀ k (hk : k < ops.length) (hk' : k < vs_l.length), PL.EvalOp D S ops[k] vs_l[k]) ∧
          (∀ φ ∈ φs, φ ∉ Hv.dom) ∧ φs.Nodup ∧
          VInv D S tmp (updAll Hv φs vs_l) (pendEnv tmp φs ++ Ω_p)
            (consNamedList tmp vs.reverse (vEnv tmp m Ω'_a))) with
  | @move Ω₀ Ω₀' op' p v' π τ_bot hop hplace hmv hc hw =>
      subst hop
      intro m Hv Ω_p hvi hx
      have hpx : p.var ≠ tmp := fun he => hx (he ▸ List.mem_singleton_self _)
      obtain ⟨σ, hn⟩ := hvi.nInv
      have hpl := Place.ren (ren_vEnv m Ω₀) hpx hplace
      obtain ⟨w_l, π_s, hpl', _, hloc⟩ := hvi.place hn hpx hpl
      obtain ⟨φ, hφ, hvi'⟩ := hvi.move hn hpl.read_at_output (Place.reach (hn.rel 1) hpl) hloc
        (HeapRead.ofExt' hvi.ext hpl'.read) (Ren.moveable hmv (ren_vEnv m Ω₀)) hc
        (vEnv_envWrite m hw)
      exact ⟨w_l, φ, .move rfl hpl', hφ, hvi'⟩
  | @copy Ω₀ Ω₀' op' p v' w π hop hplace hcopy hΩ =>
      subst hop hΩ
      intro m Hv Ω_p hvi hx
      have hpx : p.var ≠ tmp := fun he => hx (he ▸ List.mem_singleton_self _)
      obtain ⟨σ, hn⟩ := hvi.nInv
      have hpl := Place.ren (ren_vEnv m _) hpx hplace
      obtain ⟨w_l, π_s, hpl', hrel, _⟩ := hvi.place hn hpx hpl
      have hrd := hpl.read_at_output
      have hreach := Place.reach (hn.rel 1) hpl
      obtain ⟨φ, hφ, hvi'⟩ := hvi.push hn (Copy.plain hcopy)
        (Copy.layoutWf hcopy (hn.env.layoutWf_read hrd)) (fun _ => Copy.rel hcopy (hrel 1))
        (fun X ℓ τ hX ρ_l u hu hloan => by
          obtain ⟨X', τ₀, hr₀, hc, _⟩ := Copy.sb_bwd hcopy hX
          obtain ⟨u', hu', τ_u, hτu, hcu⟩ := hn.env.shrBorrowLoan _ _ ℓ τ₀ u (hrd.append hr₀) hu hloan
          exact ⟨u', hu', τ_u, hτu, .trans hcu hc⟩)
        (fun X ℓ τ hX ρ_l u hu => by
          obtain ⟨X', τ₀, hr₀, _, hX'⟩ := Copy.sb_bwd hcopy hX
          exact .shrBorrow (Reach.append hreach (hrd.append hr₀) hX') (hrd.append hr₀) hu rfl)
        (Place.ids_subset hvi.closed hpl').1
      exact ⟨w_l, φ, .copy rfl hpl', hφ, hvi'⟩
  | lit hop hv hΩ =>
      subst hop hv hΩ
      intro m Hv Ω_p hvi _
      obtain ⟨φ, hφ, hvi'⟩ := hvi.pushLit _
      exact ⟨_, φ, .lit rfl rfl, hφ, hvi'⟩
  | @tuple Ω₀ Ω₀' op' v' ops vs hop hv hops ih =>
      subst hop hv
      intro m Hv Ω_p hvi hx
      have hvs : vs.length = ops.length := by
        cases hops with
        | eval _ _ _ hvalues _ => exact hvalues
      obtain ⟨vs_l, φs, hl, hφl, hev, hfr, hnd, hvi'⟩ := ih hvi hx
      obtain ⟨φ, hφ, hvi''⟩ := VInv.merge hvi' (hl.trans hvs.symm) (hφl.trans hvs.symm) hfr hnd
        (.inl ⟨rfl, rfl⟩) trivial
      exact ⟨.tuple vs_l, φ, .tuple rfl rfl hl.symm (fun i hi => hev i hi (by omega)), hφ, hvi''⟩
  | @cons Ω₀ Ω₀' op' v' T n T_d αs τs τ_f ops vs hop hdecl hn hαs hτs hops hτf hlen hcomp hv
      ih =>
      subst hop hv hτf
      intro m Hv Ω_p hvi hx
      have hvs : vs.length = ops.length := by
        cases hops with
        | eval _ _ _ hvalues _ => exact hvalues
      obtain ⟨vs_l, φs, hl, hφl, hev, hfr, hnd, hvi'⟩ := ih hvi hx
      have hroot := hvi'.pendRoots (hl.trans hvs.symm) (hφl.trans hvs.symm) hnd
      have hfl : vs.length = (T_d.ctor n).types.length := by
        simpa [BC.TypeDecl.fieldTypes] using hlen
      have hmem : T_d.ctor n ∈ T_d.constructors := by
        simp only [BC.TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
        exact List.getElem_mem hn
      obtain ⟨hcons, -⟩ := hD.typeDecl hdecl
      have hsupp := hcons.1 _ hmem
      have hcomp' : ∀ k (hk : k < vs_l.length),
          vs_l[k].Compatible D ((T_d.ctor n).types[k].subst (TypeDecl.operandSubst T_d αs τs)) := by
        intro k hk
        have hk' : k < vs.length := by omega
        obtain ⟨τ_l, τ_r, hτl, hτr, hc₁⟩ := (hroot k hk').1
        obtain ⟨τ_v, hτv, hc₂⟩ := hcomp k hk'
        have hτv' : vs[k].layout D = some τ_v := hτv
        rw [hτr] at hτv'
        cases hτv'
        have hkf : k < (T_d.ctor n).types.length := by omega
        have hsub := operandSubst_eq_substDecl (τs := τs) hαs.symm hτs.symm
          (hsupp _ (List.getElem_mem hkf)).1 (hsupp _ (List.getElem_mem hkf)).2
        refine ⟨τ_l, hτl, ?_⟩
        rw [hsub]
        have hft : (T_d.fieldTypes n (αs.map some) τs)[k]'(by omega) =
            (T_d.ctor n).types[k].substDecl T_d (αs.map some) τs := by
          simp [BC.TypeDecl.fieldTypes, Function.comp_def, BC.LftVar.ofOpt, map_some_flatMap_free]
        rw [← hft]
        exact .trans hc₁ hc₂
      obtain ⟨φ, hφ, hvi''⟩ := VInv.merge hvi' (hl.trans hvs.symm) (hφl.trans hvs.symm) hfr hnd
        (.inr ⟨T, n, τs, rfl, rfl⟩)
        ⟨T_d, hdecl, hτs.symm, hn, αs.map some, by simp [hαs],
          by simpa [← List.map_eq_flatMap, Function.comp_def] using hlen,
          fun i hi _ => by simpa [← List.map_eq_flatMap, Function.comp_def] using hcomp i hi⟩
      have htypes := BC.Constructor.length_types (T_d.ctor n)
      exact ⟨.adt T n τs vs_l, φ, .cons rfl hdecl hn hαs.symm hτs.symm hl.symm (by omega)
        (fun i hi => hev i hi (by omega)) rfl hcomp' rfl, hφ, hvi''⟩
  | @eval Ω₀ Ω₀' ops vs Ωs henvs h0 hlast hvalues hall ih =>
      rename_i m Hv Ω_p hvi hx
      have key : ∀ j (hj : j ≤ ops.length), ∃ vs_l φs, vs_l.length = j ∧ φs.length = j ∧
          (∀ k (hk : k < j) (hk' : k < vs_l.length), PL.EvalOp D S (ops[k]'(by omega)) vs_l[k]) ∧
          (∀ φ ∈ φs, φ ∉ Hv.dom) ∧ φs.Nodup ∧
          VInv D S tmp (updAll Hv φs vs_l) (pendEnv tmp φs ++ Ω_p)
            (vEnv tmp (m + j) (LLBC.Env.consAnonList (vs.take j).reverse (Ωs[j]'(by omega)))) := by
        intro j
        induction j with
        | zero =>
            intro _
            refine ⟨[], [], rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp, .nil, ?_⟩
            have h0' : Ωs[0]'(by omega) = Ω₀ := h0
            simp only [List.take_zero, List.reverse_nil, Nat.add_zero, h0']
            exact hvi
        | succ j ihj =>
            intro hj
            obtain ⟨vs_l, φs, hl, hφl, hev, hfr, hnd, hvj⟩ := ihj (by omega)
            have hj' : j < ops.length := by omega
            obtain ⟨v_l, φ, hevj, hφ, hvj'⟩ :=
              ih j hj' (m := m + j) hvj (fun hm => hx (opsVars_getElem hj' hm))
            have hφH : φ ∉ Hv.dom := fun hm =>
              hφ ((mem_dom_updAll (hφl.trans hl.symm)).mpr (.inl hm))
            have hφφ : φ ∉ φs := fun hm =>
              hφ ((mem_dom_updAll (hφl.trans hl.symm)).mpr (.inr hm))
            refine ⟨vs_l ++ [v_l], φs ++ [φ], by simp [hl], by simp [hφl], ?_, ?_, ?_, ?_⟩
            · intro k hk hk'
              by_cases hkj : k < j
              · rw [List.getElem_append_left (by omega)]
                exact hev k hkj (by omega)
              · have hkj' : k = j := by omega
                subst hkj'
                rw [List.getElem_append_right (by omega)]
                simp only [hl, Nat.sub_self, List.getElem_cons_zero]
                exact hevj
            · intro φ' hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hfr φ' hm
              · rw [List.mem_singleton.mp hm]
                exact hφH
            · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton φ,
                fun a ha b hb hab => hφφ (by rw [List.mem_singleton.mp hb] at hab; exact hab ▸ ha)⟩
            · rw [updAll_snoc _ _ _ (hφl.trans hl.symm), pendEnv_snoc]
              have htake : (vs.take (j + 1)).reverse = vs[j]'(by omega) :: (vs.take j).reverse := by
                rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
                simp
              rw [htake, ← Nat.add_assoc]
              exact hvj'
      obtain ⟨vs_l, φs, hl, hφl, hev, hfr, hnd, hvn⟩ := key ops.length le_rfl
      refine ⟨vs_l, φs, hl, hφl, fun k hk hk' => hev k hk hk', hfr, hnd, ?_⟩
      have hlast' : Ωs[ops.length]'(by omega) = Ω₀' := hlast
      rw [List.take_of_length_le (by omega), hlast'] at hvn
      have := vEnv_consAnonList (tmp := tmp) m vs.reverse Ω₀'
      rw [List.length_reverse, hvalues] at this
      rw [this] at hvn
      exact hvn

/-- The operand-list part of `EvalOp.simV`: the results become `n` pending roots. -/
theorem EvalOps.simV (hD : D.WellFormed)
    {Ω₀ Ω₀' : LLBC.Env} {ops : List BC.Operand} {vs : List LLBC.Value}
    (hops : LLBC.EvalOps D Ω₀ ops vs Ω₀') {m : Nat} {Hv : Heap} {Ω_p : Env}
    (hvi : VInv D S tmp Hv Ω_p (vEnv tmp m Ω₀)) (hx : tmp ∉ opsVars ops) :
    ∃ vs_l φs, vs_l.length = ops.length ∧ φs.length = ops.length ∧
      (∀ k (hk : k < ops.length) (hk' : k < vs_l.length), PL.EvalOp D S ops[k] vs_l[k]) ∧
      (∀ φ ∈ φs, φ ∉ Hv.dom) ∧ φs.Nodup ∧
      VInv D S tmp (updAll Hv φs vs_l) (pendEnv tmp φs ++ Ω_p)
        (consNamedList tmp vs.reverse (vEnv tmp m Ω₀')) := by
  cases hops with
  | @eval _ _ _ _ Ωs henvs h0 hlast hvalues hall =>
      have key : ∀ j (hj : j ≤ ops.length), ∃ vs_l φs, vs_l.length = j ∧ φs.length = j ∧
          (∀ k (hk : k < j) (hk' : k < vs_l.length), PL.EvalOp D S (ops[k]'(by omega)) vs_l[k]) ∧
          (∀ φ ∈ φs, φ ∉ Hv.dom) ∧ φs.Nodup ∧
          VInv D S tmp (updAll Hv φs vs_l) (pendEnv tmp φs ++ Ω_p)
            (vEnv tmp (m + j) (LLBC.Env.consAnonList (vs.take j).reverse (Ωs[j]'(by omega)))) := by
        intro j
        induction j with
        | zero =>
            intro _
            refine ⟨[], [], rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp, .nil, ?_⟩
            have h0' : Ωs[0]'(by omega) = Ω₀ := h0
            simp only [List.take_zero, List.reverse_nil, Nat.add_zero, h0']
            exact hvi
        | succ j ihj =>
            intro hj
            obtain ⟨vs_l, φs, hl, hφl, hev, hfr, hnd, hvj⟩ := ihj (by omega)
            have hj' : j < ops.length := by omega
            obtain ⟨v_l, φ, hevj, hφ, hvj'⟩ :=
              EvalOp.simV hD (hall j hj') (m := m + j) hvj (fun hm => hx (opsVars_getElem hj' hm))
            have hφH : φ ∉ Hv.dom := fun hm =>
              hφ ((mem_dom_updAll (hφl.trans hl.symm)).mpr (.inl hm))
            have hφφ : φ ∉ φs := fun hm =>
              hφ ((mem_dom_updAll (hφl.trans hl.symm)).mpr (.inr hm))
            refine ⟨vs_l ++ [v_l], φs ++ [φ], by simp [hl], by simp [hφl], ?_, ?_, ?_, ?_⟩
            · intro k hk hk'
              by_cases hkj : k < j
              · rw [List.getElem_append_left (by omega)]
                exact hev k hkj (by omega)
              · have hkj' : k = j := by omega
                subst hkj'
                rw [List.getElem_append_right (by omega)]
                simp only [hl, Nat.sub_self, List.getElem_cons_zero]
                exact hevj
            · intro φ' hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hfr φ' hm
              · rw [List.mem_singleton.mp hm]
                exact hφH
            · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton φ,
                fun a ha b hb hab => hφφ (by rw [List.mem_singleton.mp hb] at hab; exact hab ▸ ha)⟩
            · rw [updAll_snoc _ _ _ (hφl.trans hl.symm), pendEnv_snoc]
              have htake : (vs.take (j + 1)).reverse = vs[j]'(by omega) :: (vs.take j).reverse := by
                rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
                simp
              rw [htake, ← Nat.add_assoc]
              exact hvj'
      obtain ⟨vs_l, φs, hl, hφl, hev, hfr, hnd, hvn⟩ := key ops.length le_rfl
      refine ⟨vs_l, φs, hl, hφl, fun k hk hk' => hev k hk hk', hfr, hnd, ?_⟩
      have hlast' : Ωs[ops.length]'(by omega) = Ω₀' := hlast
      rw [List.take_of_length_le (by omega), hlast'] at hvn
      have := vEnv_consAnonList (tmp := tmp) m vs.reverse Ω₀'
      rw [List.length_reverse, hvalues] at this
      rw [this] at hvn
      exact hvn

end Sim

end BorrowCheck.PL.Sim

end
