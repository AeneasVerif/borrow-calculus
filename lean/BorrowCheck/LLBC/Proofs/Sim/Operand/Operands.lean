module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Preservation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Operands
@[expose] public section

namespace BorrowCheck.LLBCA

/-- Annotation-insensitive potential; only a real bottom has zero potential. -/
def Value.operandNodes : Value → Nat
  | .bot none _ => 0
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ Α_c _ _ _ _ _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v
  | .activatedResBorrow _ _ _ _ v | .activatedResLoan _ _ _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ Α_c _ _ _ _ v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) | .bot (some v) _
  | .ifThenElse _ _ v _ _ =>
      1 + v.operandNodes
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => 1 + (vs.map Value.operandNodes).sum
  | _ => 1
termination_by v => sizeOf v

namespace OperandSimulation

theorem nodes_zero {v : Value} (h : v.operandNodes = 0) : ∃ τ, v = .bot none τ := by
  cases v with
  | lit tag lv => simp [Value.operandNodes] at h
  | ifThenElse s b v τ_i_0 τ => simp [Value.operandNodes] at h
  | var a v => simp [Value.operandNodes] at h
  | tuple vs => simp [Value.operandNodes] at h
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.operandNodes] at h
  | mutBorrow ℓ α₀ α τ₀ τ v => simp [Value.operandNodes] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none => simp [Value.operandNodes] at h
      | some v => simp [Value.operandNodes] at h
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp [Value.operandNodes] at h
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v => simp [Value.operandNodes] at h
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v => simp [Value.operandNodes] at h
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | fnPtr =>
      simp [Value.operandNodes] at h
  | virtualMutLoan α₀ α v τ ts => simp [Value.operandNodes] at h
  | fakeMutLoan α v => simp [Value.operandNodes] at h
  | shrLoan vis ℓ α v => simp [Value.operandNodes] at h
  | shrBorrow ℓ α₀ τ₀ α τ => simp [Value.operandNodes] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.operandNodes] at h
      | some v => simp [Value.operandNodes] at h
  | box v => simp [Value.operandNodes] at h
  | adt T tag cons αs τs vs => simp [Value.operandNodes] at h
  | variants T tag τs vs V => simp [Value.operandNodes] at h
  | bot ov τ =>
      cases ov with
      | none => exact ⟨τ, rfl⟩
      | some v => simp [Value.operandNodes] at h

private theorem sum_set_eq {α : Type} (f : α → Nat) {vs : List α}
    {i : Nat} {v v' : α} (hg : vs[i]? = some v) :
    ((vs.set i v').map f).sum + f v = (vs.map f).sum + f v' := by
  induction vs generalizing i with
  | nil => simp at hg
  | cons u vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst v
          simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hg
          have hi := ih hg
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
          omega

theorem write_nodes {v out old : Value} {P : PathElems} {τ : BC.Ty}
    (hw : Write v P (.bot none τ) out) (hr : Read v P old) :
    out.operandNodes + old.operandNodes = v.operandNodes := by
  generalize hn : Value.bot none τ = new at hw
  induction hw generalizing old with
  | base hP hout =>
      subst hP; subst hout; subst hn
      have he := hr.det (.base rfl rfl)
      subst old
      simp [Value.operandNodes]
  | var hv hP hout hw ih | activatedResBorrow hv hP hout hw ih
  | activatedResLoan hv hP hout hw ih | resLoan hv hP hout hw ih | cyclicResLoan hv hP hout hw ih
  | ifThenElse hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | derefBox hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | derefMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | cyclicMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | pinnedMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | virtualMutLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | fakeMutLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | bot hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | deadShrBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | deadMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | shrLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hn
      simp only [Value.operandNodes]
      omega
  | @fieldTuple v new out vi vi' vs i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child hg) hn
      have hs := sum_set_eq (v' := vi') Value.operandNodes hg
      simp only [Value.operandNodes]
      omega
  | @fieldAdt v new out vi vi' T tag cons αs τs vs _ _ _ i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child hg) hn
      have hs := sum_set_eq (v' := vi') Value.operandNodes hg
      simp only [Value.operandNodes]
      omega
  | @fieldVariants v new out vi vi' T tag τs vs V i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child hg) hn
      have hs := sum_set_eq (v' := vi') Value.operandNodes hg
      simp only [Value.operandNodes]
      omega

def ElementEvolution (a b : EnvElem × LLBC.EnvElem) : Prop :=
  (a = (.frame, .frame) ∧ b = (.frame, .frame)) ∨
  ∃ bs bt v v' w w',
    a = (.binding bs v, .binding bt w) ∧ b = (.binding bs v', .binding bt w') ∧
      v'.operandNodes ≤ v.operandNodes ∧ (v'.operandNodes = v.operandNodes → w' = w)

def EnvEvolution (Ω_r : Env) (Ω_l : LLBC.Env) (Ω'_r : Env) (Ω'_l : LLBC.Env) : Prop :=
  List.Forall₂ ElementEvolution (Ω_r.elems.zip Ω_l.elems) (Ω'_r.elems.zip Ω'_l.elems)

theorem EnvEvolution.cons {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env}
    {bs bt : Binder} {v v' : Value} {w w' : LLBC.Value}
    (h : EnvEvolution Ω_r Ω_l Ω'_r Ω'_l) (hle : v'.operandNodes ≤ v.operandNodes)
    (he : v'.operandNodes = v.operandNodes → w' = w) :
    EnvEvolution ⟨.binding bs v :: Ω_r.elems, Ω_r.upConstraints⟩ (Ω_l.cons bt w)
      ⟨.binding bs v' :: Ω'_r.elems, Ω'_r.upConstraints⟩ (Ω'_l.cons bt w') :=
  List.Forall₂.cons (Or.inr ⟨bs, bt, v, v', w, w', rfl, rfl, hle, he⟩) h

theorem EnvEvolution.frame {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env}
    (h : EnvEvolution Ω_r Ω_l Ω'_r Ω'_l) :
    EnvEvolution Ω_r.pushFrame Ω_l.pushFrame Ω'_r.pushFrame Ω'_l.pushFrame :=
  List.Forall₂.cons (Or.inl ⟨rfl, rfl⟩) h

theorem EnvEvolution.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ Ω_r Ω_l) : EnvEvolution Ω_r Ω_l Ω_r Ω_l := by
  induction h with
  | empty hr hl => subst hr; subst hl; exact .nil
  | frame hr hl h ih => subst hr; subst hl; exact ih.frame
  | binding hr hl hv h ih => subst hr; subst hl; exact ih.cons le_rfl (fun _ => rfl)

theorem ElementEvolution.trans {a b c : EnvElem × LLBC.EnvElem}
    (h₀ : ElementEvolution a b) (h₁ : ElementEvolution b c) : ElementEvolution a c := by
  rcases h₀ with ⟨rfl, rfl⟩ | ⟨bs, bt, v₀, v₁, w₀, w₁, rfl, rfl, hle₀, he₀⟩
  · rcases h₁ with ⟨he, rfl⟩ | ⟨bs, bt, v, v', w, w', he, hc, hle, heq⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · cases he
  · rcases h₁ with ⟨he, hc⟩ | ⟨bs', bt', v₁', v₂, w₁', w₂, he, rfl, hle₁, he₁⟩
    · cases he
    · simp only [Prod.mk.injEq, EnvElem.binding.injEq, LLBC.EnvElem.binding.injEq] at he
      rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      refine Or.inr ⟨_, _, _, _, _, _, rfl, rfl, hle₁.trans hle₀, ?_⟩
      intro heq
      exact (he₁ (by omega)).trans (he₀ (by omega))

private theorem evolution_list_trans {as bs cs : List (EnvElem × LLBC.EnvElem)}
    (h₀ : List.Forall₂ ElementEvolution as bs) (h₁ : List.Forall₂ ElementEvolution bs cs) :
    List.Forall₂ ElementEvolution as cs := by
  induction h₀ generalizing cs with
  | nil => cases h₁; exact .nil
  | cons hv hs ih =>
      cases h₁ with
      | cons hv' hs' => exact .cons (hv.trans hv') (ih hs')

theorem EnvEvolution.trans {Ω₀ Ω₁ Ω₂ : Env} {Λ₀ Λ₁ Λ₂ : LLBC.Env}
    (h₀ : EnvEvolution Ω₀ Λ₀ Ω₁ Λ₁) (h₁ : EnvEvolution Ω₁ Λ₁ Ω₂ Λ₂) :
    EnvEvolution Ω₀ Λ₀ Ω₂ Λ₂ :=
  evolution_list_trans h₀ h₁

theorem ElementEvolution.equal_nodes {bs bt bs' bt' : Binder}
    {v v' : Value} {w w' : LLBC.Value}
    (h : ElementEvolution (.binding bs v, .binding bt w) (.binding bs' v', .binding bt' w'))
    (heq : v'.operandNodes = v.operandNodes) : w' = w := by
  rcases h with ⟨he, he'⟩ | ⟨bs₀, bt₀, v₀, v₁, w₀, w₁, he, he', hle, hc⟩
  · cases he
  · simp only [Prod.mk.injEq, EnvElem.binding.injEq, LLBC.EnvElem.binding.injEq] at he he'
    rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rcases he' with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact hc heq

theorem EnvEvolution.held_inv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {held : List Value} {ws : List LLBC.Value} {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env}
    (hs : List.Forall₂ (ToLLBC D Δ) held ws)
    (hr : EnvToLLBC D Δ (Env.consAnonList held Ω'_r) Ω'_l)
    (he : EnvEvolution (Env.consAnonList held Ω_r) (LLBC.Env.consAnonList ws Ω_l)
      (Env.consAnonList held Ω'_r) Ω'_l) :
    ∃ Λ, Ω'_l = LLBC.Env.consAnonList ws Λ ∧ EnvToLLBC D Δ Ω'_r Λ ∧
      EnvEvolution Ω_r Ω_l Ω'_r Λ := by
  induction hs generalizing Ω'_l with
  | nil => exact ⟨Ω'_l, rfl, hr, he⟩
  | @cons v w held ws hv hs ih =>
      obtain ⟨w', Λ, hΛ, hval, htail⟩ := EnvToLLBC.cons_inv hr
      subst Ω'_l
      cases he with
      | cons hhead hrest =>
          have hw : w' = w := hhead.equal_nodes rfl
          subst w'
          obtain ⟨Λ', hΛ', hr', he'⟩ := ih htail hrest
          refine ⟨Λ', ?_, hr', he'⟩
          simp only [LLBC.Env.consAnonList, LLBC.Env.consAnon, hΛ']

theorem EnvEvolution.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    {i : Nat} {v v' : Value} {w w' : LLBC.Value}
    (h : EnvToLLBC D Δ Ω_r Ω_l) (hr : Ω_r.lookup i = some v)
    (hl : Ω_l.lookup (Ω_r.toLLBCPos i) = some w)
    (hle : v'.operandNodes ≤ v.operandNodes) (he : v'.operandNodes = v.operandNodes → w' = w) :
    EnvEvolution Ω_r Ω_l (Ω_r.update i v') (Ω_l.update (Ω_r.toLLBCPos i) w') := by
  induction h generalizing i v w with
  | empty hΩ hΛ =>
      subst hΩ
      simp [Env.lookup, Env.bindings] at hr
  | @frame Ω_r Ω_r' Ω_l Ω_l' hΩ hΛ h ih =>
      subst hΩ; subst hΛ
      have hr' : Ω_r'.lookup i = some v := by
        simpa [Env.lookup, Env.bindings, Env.pushFrame] using hr
      have hl' : Ω_l'.lookup (Ω_r'.toLLBCPos i) = some w := by
        simpa [Env.toLLBCPos, Env.bindingPos, Env.pushFrame, LLBC.Env.pushFrame, LLBC.Env.lookup] using hl
      simpa [Env.update, Env.updateElems, Env.pushFrame, Env.toLLBCPos, Env.bindingPos,
        LLBC.Env.pushFrame, LLBC.Env.update_cons_succ] using (ih hr' hl' hle he).frame
  | @binding Ω_r Ω_r' Ω_l Ω_l' b v₀ w₀ hΩ hΛ hv h ih =>
      subst hΩ; subst hΛ
      cases i with
      | zero =>
          simp [Env.lookup, Env.bindings] at hr
          subst v
          simp [Env.toLLBCPos, Env.bindingPos, LLBC.Env.lookup, LLBC.Env.cons] at hl
          subst w
          simpa [Env.update, Env.updateElems, Env.toLLBCPos, Env.bindingPos,
            LLBC.Env.cons, LLBC.Env.update] using (EnvEvolution.refl h).cons hle he
      | succ i =>
          have hr' : Ω_r'.lookup i = some v := by simpa [Env.lookup, Env.bindings] using hr
          have hl' : Ω_l'.lookup (Ω_r'.toLLBCPos i) = some w := by
            simpa [Env.toLLBCPos, Env.bindingPos, LLBC.Env.lookup, LLBC.Env.cons] using hl
          simpa [Env.update, Env.updateElems, Env.toLLBCPos, Env.bindingPos,
            LLBC.Env.cons, LLBC.Env.update_cons_succ] using
            (ih hr' hl' hle he).cons (bs := b) (bt := b) (v := v₀) (v' := v₀)
              (w := w₀) (w' := w₀) le_rfl (fun _ => rfl)

theorem target_write_same {v out new : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.Write v P new out) (hr : targetRead v P = some new) : out = v := by
  induction h with
  | base hp hout =>
      subst hp; subst hout
      simpa only [targetRead, Option.some.injEq] using hr.symm
  | derefBox hv hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead] using hr)
      exact congrArg (LLBC.Value.box _) he
  | mutBorrow hv hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead] using hr)
      exact congrArg (LLBC.Value.mutBorrow _) he
  | shrLoan hv hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead] using hr)
      exact congrArg (LLBC.Value.shrLoan _) he
  | cyclicMutBorrow hv hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead] using hr)
      exact congrArg (LLBC.Value.cyclicMutBorrow _ _) he
  | resLoan hv hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead] using hr)
      exact congrArg (fun u => LLBC.Value.resLoan _ u _) he
  | cyclicResLoan hv hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead] using hr)
      exact congrArg (LLBC.Value.cyclicResLoan _ _) he
  | fieldTuple hv hg hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead, hg, Option.bind_some] using hr)
      subst he
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
      rw [← he, List.set_getElem_self]
  | fieldAdt hv hg hp hout h ih =>
      subst hv; subst hp; subst hout
      have he := ih (by simpa only [targetRead, hg, Option.bind_some] using hr)
      subst he
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
      rw [← he, List.set_getElem_self]

theorem place_related {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {k : Capa} {v : Value} {π : Path}
    (hp : Place Γ Ω_r p k v π) (hEnv : EnvToLLBC D Δ Ω_r Ω_l) :
    ∃ π_l w, Ω_r.pathToLLBC π = some π_l ∧ LLBC.Place Ω_l p k.toLLBC w π_l ∧
      LLBC.EnvRead Ω_l π_l w ∧ ToLLBC D Δ v w := by
  cases hp with
  | @base i v₀ hf hl hp =>
      have hr : EnvRead Ω_r ⟨i, []⟩ v₀ := .base hl (.base rfl rfl)
      obtain ⟨w₀, hl', hrel⟩ := hEnv.lookup hl
      rw [Env.toLLBCPos_of_findVarPos hf] at hl'
      have hread_l : LLBC.EnvRead Ω_l ⟨i, []⟩ w₀ := .base hl' (.base rfl rfl)
      have hπ : Ω_r.pathToLLBC ⟨i, []⟩ = some (⟨i, []⟩ : LLBC.Path) := by
        simp [Env.pathToLLBC, hl, Value.pathToLLBC, Env.toLLBCPos_of_findVarPos hf]
      obtain ⟨π_l, w, hπ_l, hrel', ht, hout⟩ := hp.toLLBC hEnv hr hread_l hπ hrel
      refine ⟨π_l, w, hπ_l, .base ?_ hl' ht, hout, hrel'⟩
      simpa only [hEnv.findVarPos] using hf

theorem EnvEvolution.writes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r Ω'_r : Env} {Ω_l Ω'_l : LLBC.Env} {π : Path} {π_l : LLBC.Path}
    {v : Value} {w new : LLBC.Value} {τ : BC.Ty}
    (hEnv : EnvToLLBC D Δ Ω_r Ω_l) (hr : EnvRead Ω_r π v)
    (hw : EnvWrite Ω_r π (.bot none τ) Ω'_r)
    (hr_l : LLBC.EnvRead Ω_l π_l w) (hw_l : LLBC.EnvWrite Ω_l π_l new Ω'_l)
    (hπ : Ω_r.pathToLLBC π = some π_l) (hkeep : v.operandNodes = 0 → new = w) :
    EnvEvolution Ω_r Ω_l Ω'_r Ω'_l := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := π_l
  cases hr with
  | @base root hl hr =>
      have hpos : j = Ω_r.toLLBCPos i := by
        simp only [Env.pathToLLBC, hl, Option.bind_some] at hπ
        obtain ⟨R, hR, he⟩ := Option.map_eq_some_iff.mp hπ
        exact (congrArg LLBC.Path.pos he).symm
      subst j
      cases hw with
      | @base root' out hl' hw hΩ =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst root'
          subst Ω'_r
          cases hr_l with
          | @base root_l hl_l hr_l =>
              cases hw_l with
              | @base root'_l out_l hl'_l hw_l hΛ =>
                  have he := Option.some.inj (hl'_l.symm.trans hl_l)
                  subst root'_l
                  subst Ω'_l
                  have hcount := write_nodes hw hr
                  apply EnvEvolution.update hEnv hl hl_l
                  · omega
                  · intro heq
                    have hz : v.operandNodes = 0 := by omega
                    have he := hkeep hz
                    subst new
                    exact target_write_same hw_l (target_read_computed hr_l)

def OpTransfer (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω_r : Env) (Ω_l : LLBC.Env)
    (op : BC.Operand) (v : Value) (Ω'_r : Env) : Prop :=
  ∃ w Ω'_l, LLBC.EvalOp D Ω_l (op.subst Δ.layoutSubst) w Ω'_l ∧
    ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω'_l ∧ EnvEvolution Ω_r Ω_l Ω'_r Ω'_l

def CodeOpTransfer (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω_r : Env) (Ω_l : LLBC.Env)
    (op_l : BC.Operand) (v : Value) (Ω'_r : Env) : Prop :=
  ∃ w Ω'_l, LLBC.EvalOp D Ω_l op_l w Ω'_l ∧
    ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω'_l ∧ EnvEvolution Ω_r Ω_l Ω'_r Ω'_l

theorem copy_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path} {v v' : Value}
    (h : OperandPreservation.Context D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (hp : Place Γ Ω_r p .immut v π) (hc : Copy D Δ Γ' v v')
    (hw : v.WeakWellFormed D Δ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    OpTransfer D Δ Ω_r Ω_l (.copy p) v' Ω_r := by
  obtain ⟨π_l, w, hπ, hp_l, hr_l, hrel⟩ := place_related hp hEnv
  have ht : OperandPreservation.LayoutTree D Δ v :=
    OperandPreservation.EnvLayout.read h.layout hp.read_at_output
  obtain ⟨w', hc_l, he⟩ := (OperandPreservation.copy_preserves h.declsWf hc (by types_closed) ht hw).2.2 hrel
  refine ⟨w', Ω_l, .copy (p := p) (π := π_l) ?_ ?_ hc_l rfl, he, hEnv, EnvEvolution.refl hEnv⟩
  · simp [BC.Operand.subst]
  · simpa only [Capa.toLLBC] using hp_l

theorem move_transfer_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (hp : Place Γ Ω_r p .mut v π) (ht : OperandPreservation.LayoutTree D Δ v)
    (hsafe : ∀ {π_l w}, Ω_r.pathToLLBC π = some π_l →
      LLBC.EnvRead Ω_l π_l w → ToLLBC D Δ v w → LLBC.Moveable Ω_l w)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω_r π (.bot none τ) Ω'_r)
    (hΔc : Δ.TypesClosed := by types_closed) :
    OpTransfer D Δ Ω_r Ω_l (.move p) v Ω'_r := by
  obtain ⟨π_l, w, hπ, hp_l, hr_l, hrel⟩ := place_related hp hEnv
  have hr := hp.read_at_output
  have hm_l := hsafe hπ hr_l hrel
  have hc_l : w.Compatible D (τ.subst Δ.layoutSubst) := by
    obtain ⟨μ, hl, hc'⟩ := ht.compatible hD hrel
    have hs := Call.compat_layout (Δ := Δ) hD ht.root.bcWf.toL.arityOk hc
    exact ⟨μ, hl, hc'.trans hs⟩
  by_cases hz : v.operandNodes = 0
  · obtain ⟨τ₀, rfl⟩ := nodes_zero hz
    rw [ToLLBC.cases_iff] at hrel
    obtain ⟨τ_w, rfl, hAnn⟩ := hrel
    obtain ⟨μ, hl, hμ⟩ := hc_l
    simp only [LLBC.Value.HasLayout, LLBC.Value.layout, Option.some.injEq] at hl
    subst μ
    have hnew : ToLLBC D Δ (.bot none τ) (.bot τ_w) := .botNone rfl hμ.symm rfl
    obtain ⟨π'_l, Ω'_l, hπ', hw_l, hEnv'⟩ := hw.toLLBC hEnv hnew
    have heπ := Option.some.inj (hπ'.symm.trans hπ)
    subst π'_l
    have he := EnvEvolution.writes hEnv hr hw hr_l hw_l hπ (fun _ => rfl)
    refine ⟨.bot τ_w, Ω'_l, .move (p := p) (π := π_l) ?_ ?_ hm_l ?_ hw_l,
      .botNone rfl hAnn rfl, hEnv', he⟩
    · simp [BC.Operand.subst]
    · simpa only [Capa.toLLBC] using hp_l
    · exact ⟨τ_w, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], .refl⟩
  · have hnew : ToLLBC D Δ (.bot none τ) (.bot (τ.subst Δ.layoutSubst)) := .botNone rfl (.refl) rfl
    obtain ⟨π'_l, Ω'_l, hπ', hw_l, hEnv'⟩ := hw.toLLBC hEnv hnew
    have heπ := Option.some.inj (hπ'.symm.trans hπ)
    subst π'_l
    have he := EnvEvolution.writes hEnv hr hw hr_l hw_l hπ (fun he => (hz he).elim)
    refine ⟨w, Ω'_l, .move (p := p) (π := π_l) ?_ ?_ hm_l hc_l hw_l, hrel, hEnv', he⟩
    · simp [BC.Operand.subst]
    · simpa only [Capa.toLLBC] using hp_l

theorem move_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path} {v : Value} {τ : BC.Ty}
    (h : OperandPreservation.Context D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (hp : Place Γ Ω_r p .mut v π) (hm : Moveable D Δ Ω_r v)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω_r π (.bot none τ) Ω'_r)
    (hΔc : Δ.TypesClosed := by types_closed) :
    OpTransfer D Δ Ω_r Ω_l (.move p) v Ω'_r := by
  apply move_transfer_core h.declsWf hEnv hp
    (OperandPreservation.EnvLayout.read h.layout hp.read_at_output)
    (hc := hc) (hw := hw)
  intro π_l w hπ hr_l hrel
  exact OperandSafety.moveable hm h.runtime hEnv hp.read_at_output hr_l hπ hrel
    (h.mutable.place hp).wrapper

theorem weak_move_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path} {v : Value} {τ : BC.Ty}
    (h : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (hp : Place Γ Ω_r p .mut v π) (hm : Moveable D Δ Ω_r v)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω_r π (.bot none τ) Ω'_r)
    (hΔc : Δ.TypesClosed := by types_closed) :
    OpTransfer D Δ Ω_r Ω_l (.move p) v Ω'_r := by
  apply move_transfer_core h.1.declsWf hEnv hp
    (OperandPreservation.LayoutTree.of_weak h.1.declsWf h.1.tyVarsWf (h.1.read hp.read_at_output))
    (hc := hc) (hw := hw)
  intro π_l w hπ hr_l hrel
  exact hm.toLLBC_mutable h hEnv hp hrel

structure Trace (D : BC.DeclCtx) (ops : List BC.Operand)
    (n : Nat) (Ω₀ Ωₙ : LLBC.Env) where
  values : List LLBC.Value
  envs : List LLBC.Env
  valuesLength : values.length = n
  envsLength : envs.length = n + 1
  bound : n ≤ ops.length
  first : envs[0] = Ω₀
  last : envs[n] = Ωₙ
  steps : ∀ i (hi : i < n),
    LLBC.EvalOp D (LLBC.Env.consAnonList (values.take i).reverse envs[i])
      ops[i] values[i]
      (LLBC.Env.consAnonList (values.take i).reverse envs[i + 1])

def Trace.empty (D : BC.DeclCtx) (ops : List BC.Operand) (Ω : LLBC.Env) :
    Trace D ops 0 Ω Ω where
  values := []
  envs := [Ω]
  valuesLength := rfl
  envsLength := rfl
  bound := Nat.zero_le _
  first := rfl
  last := rfl
  steps := by intro i hi; omega

def Trace.snoc {D : BC.DeclCtx} {ops : List BC.Operand}
    {n : Nat} {Ω₀ Ωₙ Ω' : LLBC.Env} {w : LLBC.Value}
    (t : Trace D ops n Ω₀ Ωₙ) (hn : n < ops.length)
    (hstep : LLBC.EvalOp D (LLBC.Env.consAnonList t.values.reverse Ωₙ)
      ops[n] w (LLBC.Env.consAnonList t.values.reverse Ω')) :
    Trace D ops (n + 1) Ω₀ Ω' := by
  have hv := t.valuesLength
  have he := t.envsLength
  refine {
    values := t.values ++ [w]
    envs := t.envs ++ [Ω']
    valuesLength := by simp [hv]
    envsLength := by simp [he]
    bound := by omega
    first := ?_
    last := ?_
    steps := ?_
  }
  · rw [List.getElem_append_left (by omega)]
    exact t.first
  · rw [List.getElem_append_right (by omega)]
    simp [he]
  · intro i hi
    by_cases hin : i < n
    · rw [List.take_append_of_le_length (by omega)]
      rw [List.getElem_append_left (as := t.envs) (by omega)]
      rw [List.getElem_append_left (as := t.envs) (by omega)]
      rw [List.getElem_append_left (as := t.values) (by omega)]
      exact t.steps i hin
    · have hi_eq : i = n := by omega
      subst i
      rw [List.take_append_of_le_length (by omega), (List.take_eq_self_iff t.values).mpr (by omega)]
      rw [List.getElem_append_left (as := t.envs) (by omega), t.last]
      rw [List.getElem_append_right (as := t.envs) (by omega)]
      rw [List.getElem_append_right (as := t.values) (by omega)]
      simpa only [hv, he, Nat.sub_self, List.getElem_cons_zero] using hstep

theorem Trace.toEvalOps {D : BC.DeclCtx} {ops : List BC.Operand}
    {Ω₀ Ωₙ : LLBC.Env} (t : Trace D ops ops.length Ω₀ Ωₙ) :
    LLBC.EvalOps D Ω₀ ops t.values Ωₙ := by
  have hv := t.valuesLength
  have he := t.envsLength
  exact .eval (Ωs := t.envs) he t.first t.last hv t.steps

theorem sequence_transfer_code {D : BC.DeclCtx} {Δ : TyVarCtx}
    {S : Env → Prop}
    {ops : List BC.Operand} {vs : List Value} {Ωs : List Env} {Ω_l : LLBC.Env}
    (henvs : Ωs.length = ops.length + 1) (hvalues : vs.length = ops.length)
    (hpreserve : ∀ i (hi : i < ops.length),
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      S (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1])))
    (hsim : ∀ i (hi : i < ops.length) {Λ : LLBC.Env},
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      EnvToLLBC D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ →
      CodeOpTransfer D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ ops[i] vs[i]
        (Env.consAnonList (vs.take i).reverse Ωs[i + 1]))
    (hctx : S Ωs[0])
    (hEnv : EnvToLLBC D Δ Ωs[0] Ω_l) :
    ∃ ws Λ, LLBC.EvalOps D Ω_l ops ws Λ ∧
      List.Forall₂ (ToLLBC D Δ) vs ws ∧ EnvToLLBC D Δ Ωs[ops.length] Λ ∧
      EnvEvolution Ωs[0] Ω_l Ωs[ops.length] Λ ∧
      S (Env.consAnonList vs.reverse Ωs[ops.length]) := by
  have loop : ∀ i (hi : i ≤ ops.length),
      ∃ (Λ : LLBC.Env) (t : Trace D ops i Ω_l Λ),
        List.Forall₂ (ToLLBC D Δ) (vs.take i) t.values ∧ EnvToLLBC D Δ Ωs[i] Λ ∧
        EnvEvolution Ωs[0] Ω_l Ωs[i] Λ ∧
        S (Env.consAnonList (vs.take i).reverse Ωs[i]) := by
    intro i
    induction i with
    | zero =>
        intro hi
        refine ⟨Ω_l, Trace.empty D ops Ω_l, ?_, hEnv, EnvEvolution.refl hEnv, ?_⟩
        · simp [Trace.empty]
        · simpa only [List.take_zero, List.reverse_nil, Env.consAnonList] using hctx
    | succ i ih =>
        intro hi
        have hil : i < ops.length := by omega
        obtain ⟨Λ, t, hvals, hbase, hevol, hcur⟩ := ih (by omega)
        have hheld : List.Forall₂ (ToLLBC D Δ) (vs.take i).reverse t.values.reverse :=
          List.rel_reverse hvals
        have hinput := hbase.consAnonList hheld
        obtain ⟨w, Λout, heval, hval, houtput, hstep⟩ := hsim i hil hcur hinput
        obtain ⟨Λnext, hΛ, hnext, hbaseStep⟩ := EnvEvolution.held_inv hheld houtput hstep
        subst Λout
        let t' := t.snoc hil heval
        have hvals' : List.Forall₂ (ToLLBC D Δ) (vs.take (i + 1)) t'.values := by
          change List.Forall₂ (ToLLBC D Δ) (vs.take (i + 1)) (t.values ++ [w])
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          exact List.rel_append hvals (.cons hval .nil)
        have hcur' := hpreserve i hil hcur
        have htake : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        refine ⟨Λnext, t', hvals', hnext, hevol.trans hbaseStep, ?_⟩
        simpa only [htake, Env.consAnonList] using hcur'
  obtain ⟨Λ, t, hvals, hfinal, hevol, hcur⟩ := loop ops.length le_rfl
  refine ⟨t.values, Λ, t.toEvalOps, ?_, hfinal, hevol, ?_⟩
  · simpa only [← hvalues, List.take_length] using hvals
  · simpa only [← hvalues, List.take_length] using hcur

theorem sequence_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {S : Env → Prop}
    {ops : List BC.Operand} {vs : List Value} {Ωs : List Env} {Ω_l : LLBC.Env}
    (henvs : Ωs.length = ops.length + 1) (hvalues : vs.length = ops.length)
    (hpreserve : ∀ i (hi : i < ops.length),
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      S (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1])))
    (hsim : ∀ i (hi : i < ops.length) {Λ : LLBC.Env},
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      EnvToLLBC D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ →
      OpTransfer D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ ops[i] vs[i]
        (Env.consAnonList (vs.take i).reverse Ωs[i + 1]))
    (hctx : S Ωs[0]) (hEnv : EnvToLLBC D Δ Ωs[0] Ω_l) :
    ∃ ws Λ, LLBC.EvalOps D Ω_l (ops.map (BC.Operand.subst Δ.layoutSubst)) ws Λ ∧
      List.Forall₂ (ToLLBC D Δ) vs ws ∧ EnvToLLBC D Δ Ωs[ops.length] Λ ∧
      EnvEvolution Ωs[0] Ω_l Ωs[ops.length] Λ ∧
      S (Env.consAnonList vs.reverse Ωs[ops.length]) := by
  have he : Ωs.length = (ops.map (BC.Operand.subst Δ.layoutSubst)).length + 1 := by
    simpa only [List.length_map] using henvs
  have hv : vs.length = (ops.map (BC.Operand.subst Δ.layoutSubst)).length := by
    simpa only [List.length_map] using hvalues
  have hp := fun i (hi : i < (ops.map (BC.Operand.subst Δ.layoutSubst)).length) =>
    hpreserve i (by simpa only [List.length_map] using hi)
  have ht : ∀ i (hi : i < (ops.map (BC.Operand.subst Δ.layoutSubst)).length) {Λ : LLBC.Env},
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      EnvToLLBC D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ →
      CodeOpTransfer D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ
        (ops.map (BC.Operand.subst Δ.layoutSubst))[i] vs[i]
        (Env.consAnonList (vs.take i).reverse Ωs[i + 1]) := by
    intro i hi Λ hs hrel
    simpa only [CodeOpTransfer, OpTransfer, List.getElem_map] using
      hsim i (by simpa only [List.length_map] using hi) hs hrel
  simpa only [List.length_map] using sequence_transfer_code he hv hp ht hctx hEnv

theorem field_compatible {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} {w : LLBC.Value} {τ : BC.Ty} (hD : D.WellFormed)
    (ht : OperandPreservation.LayoutTree D Δ v) (hc : CompatType D v τ)
    (he : ToLLBC D Δ v w)
    (hΔc : Δ.TypesClosed := by types_closed) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨μ, hl, hview⟩ := ht.compatible hD he
  exact ⟨μ, hl, hview.trans (Call.compat_layout hD ht.root.bcWf.toL.arityOk hc)⟩

/-- Transfer the actual operand trace with its weak state threaded separately
    from the unchanged layout/runtime certificate. -/
theorem evalOp_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {op : BC.Operand} {v : Value} (he : EvalOp D Δ Γ Ω_r op v Ω'_r)
    (hΔc : Δ.TypesClosed) :
    ∀ {Ω_l}, OperandPreservation.Context D Δ Γ Ω_r → LLBC.SimInv D Δ Γ Ω_r →
      EnvToLLBC D Δ Ω_r Ω_l →
      OpTransfer D Δ Ω_r Ω_l op v Ω'_r := by
  induction he with
  | move hop hp hm hc hw =>
      intro Ω_l h hs hEnv
      subst hop
      exact move_transfer h hEnv hp hm hc hw
  | copy hop hp hc hΩ =>
      intro Ω_l h hs hEnv
      subst hop; subst hΩ
      exact copy_transfer h hEnv hp hc (hs.1.read hp.read_at_output)
  | lit hop hv hΩ =>
      intro Ω_l h hs hEnv
      subst hop; subst hv; subst hΩ
      exact ⟨_, Ω_l, .lit (by simp [BC.Operand.subst]) rfl rfl,
        .lit rfl rfl, hEnv, EnvEvolution.refl hEnv⟩
  | literalValue hop hv hΩ =>
      intro Ω_l h hs hEnv
      subst hop; subst hv; subst hΩ
      exact ⟨_, Ω_l, .lit (by simp [BC.Operand.subst]) rfl rfl,
        .lit rfl rfl, hEnv, EnvEvolution.refl hEnv⟩
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      intro Ω_l h hs hEnv
      subst hop; subst hv
      have h₀ : OperandPreservation.Context D Δ Γ Ωs[0] ∧ LLBC.SimInv D Δ Γ Ωs[0] :=
        ⟨hstart ▸ h, hstart ▸ hs⟩
      have hEnv₀ : EnvToLLBC D Δ Ωs[0] Ω_l := hstart ▸ hEnv
      obtain ⟨ws, Λ, heval, hvals, hfinal, hevol⟩ :=
        sequence_transfer
          (S := fun Ω => OperandPreservation.Context D Δ Γ Ω ∧ LLBC.SimInv D Δ Γ Ω)
          henvs hvalues
          (fun i hi hcur => ⟨OperandPreservation.evalOp_preserves (hsteps i hi) hcur.2.1.tyVarsWf.typesClosed hcur.1 hcur.2,
            ((hsteps i hi).weak_preserves hcur.2).1⟩)
          (fun i hi {Λ} hcur hrel => ih i hi (Ω_l := Λ) hcur.1 hcur.2 hrel) h₀ hEnv₀
      rw [hend] at hfinal
      rw [hstart, hend] at hevol
      refine ⟨.tuple ws, Λ, .tuple (by simp [BC.Operand.subst]) rfl heval, ?_, hfinal, hevol.1⟩
      rw [ToLLBC.cases_iff]
      exact ⟨ws, rfl, hvals⟩
  | @cons Ω op v Ω' T n τs ops vs Ωs T_d σ
      hop hv henvs hstart' hd hn hτ hargs' hσ hlenf hf' hvalues hsteps hend ih =>
      obtain ⟨hargs, τf, heq, hlen, hfields⟩ := EvalOp.consFields_legacy hargs' hσ hlenf hf'
      have hstart := hstart'.symm
      intro Ω_l h hs hEnv
      subst hop; subst hv
      have h₀ : OperandPreservation.Context D Δ Γ Ωs[0] ∧ LLBC.SimInv D Δ Γ Ωs[0] :=
        ⟨hstart ▸ h, hstart ▸ hs⟩
      have hEnv₀ : EnvToLLBC D Δ Ωs[0] Ω_l := hstart ▸ hEnv
      obtain ⟨ws, Λ, heval, hvals, hfinal, hevol⟩ :=
        sequence_transfer
          (S := fun Ω => OperandPreservation.Context D Δ Γ Ω ∧ LLBC.SimInv D Δ Γ Ω)
          henvs hvalues
          (fun i hi hcur => ⟨OperandPreservation.evalOp_preserves (hsteps i hi) hcur.2.1.tyVarsWf.typesClosed hcur.1 hcur.2,
            ((hsteps i hi).weak_preserves hcur.2).1⟩)
          (fun i hi {Λ} hcur hrel => ih i hi (Ω_l := Λ) hcur.1 hcur.2 hrel) h₀ hEnv₀
      have hstack := hevol.2.1
      have hfieldEq :
          T_d.fieldTypes n T_d.emptyLftArgs
            (τs.map (BC.Ty.subst Δ.layoutSubst)) =
          τf.map (BC.Ty.subst Δ.layoutSubst) := by
        rw [← fieldTypes_operand_subst h.declsWf hd (by omega), heq]
      have hwslen : ws.length = τf.length := hvals.length_eq.symm.trans hlen
      have hfieldlen : ws.length = (τf.map (BC.Ty.subst Δ.layoutSubst)).length := by
        simpa only [List.length_map] using hwslen
      have hcompat : ∀ k (hk : k < ws.length),
          ws[k].Compatible D (τf.map (BC.Ty.subst Δ.layoutSubst))[k] := by
        intro k hk
        have hkv : k < vs.length := by simpa only [hvals.length_eq] using hk
        have ht : OperandPreservation.LayoutTree D Δ vs[k] := (hstack.held _ (List.getElem_mem hkv)).1
        simpa only [List.get_eq_getElem, List.getElem_map] using
          field_compatible h.declsWf ht (hfields k hkv) (hvals.get hkv hk)
      have hAnn : List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ')
          τs (τs.map (BC.Ty.subst Δ.layoutSubst)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simp only [List.get_eq_getElem, List.getElem_map]
        exact .refl
      rw [hend] at hfinal
      rw [hstart, hend] at hevol
      refine ⟨.adt T n (τs.map (BC.Ty.subst Δ.layoutSubst)) ws, Λ, ?_, ?_, hfinal, hevol.1⟩
      · refine .cons (T_d := T_d)
          (τs := τs.map (BC.Ty.subst Δ.layoutSubst))
          (τ_f := τf.map (BC.Ty.subst Δ.layoutSubst))
          ?_ hd hn ?_ heval hfieldEq ?_ hcompat rfl
        · simp [BC.Operand.subst]
        · simpa only [List.length_map] using hτ
        · exact hfieldlen
      · rw [ToLLBC.cases_iff]
        exact ⟨τs.map (BC.Ty.subst Δ.layoutSubst), ws, rfl, hAnn, hvals⟩

theorem weak_evalOp_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {op : BC.Operand} {v : Value} (he : EvalOp D Δ Γ Ω_r op v Ω'_r) :
    ∀ {Ω_l}, LLBC.SimInv D Δ Γ Ω_r → EnvToLLBC D Δ Ω_r Ω_l →
      OpTransfer D Δ Ω_r Ω_l op v Ω'_r := by
  induction he with
  | move hop hp hm hc hw =>
      intro Ω_l h hEnv
      subst hop
      exact weak_move_transfer h hEnv hp hm hc hw
  | @copy _ _ _ _ _ p π hop hp hc hΩ _ =>
      intro Ω_l h hEnv
      subst hop; subst hΩ
      obtain ⟨π_l, w, hπ, hp_l, hr_l, hrel⟩ := place_related hp hEnv
      obtain ⟨w', hc_l, he'⟩ := hc.toLLBC h.1.tyVarsWf.typesClosed h.1.declsWf
        (h.1.read hp.read_at_output) hrel
      refine ⟨w', Ω_l, .copy (p := p) (π := π_l) ?_ ?_ hc_l rfl,
        he', hEnv, EnvEvolution.refl hEnv⟩
      · simp [BC.Operand.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | lit hop hv hΩ =>
      intro Ω_l h hEnv
      subst hop; subst hv; subst hΩ
      exact ⟨_, Ω_l, .lit (by simp [BC.Operand.subst]) rfl rfl,
        .lit rfl rfl, hEnv, EnvEvolution.refl hEnv⟩
  | literalValue hop hv hΩ =>
      intro Ω_l h hEnv
      subst hop; subst hv; subst hΩ
      exact ⟨_, Ω_l, .lit (by simp [BC.Operand.subst]) rfl rfl,
        .lit rfl rfl, hEnv, EnvEvolution.refl hEnv⟩
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      intro Ω_l h hEnv
      subst hop; subst hv
      have h₀ : LLBC.SimInv D Δ Γ Ωs[0] := hstart ▸ h
      have hEnv₀ : EnvToLLBC D Δ Ωs[0] Ω_l := hstart ▸ hEnv
      obtain ⟨ws, Λ, heval, hvals, hfinal, hevol, hstate⟩ :=
        sequence_transfer henvs hvalues
          (fun i hi hs => ((hsteps i hi).weak_preserves hs).1) ih h₀ hEnv₀
      rw [hend] at hfinal
      rw [hstart, hend] at hevol
      refine ⟨.tuple ws, Λ, .tuple (by simp [BC.Operand.subst]) rfl heval, ?_, hfinal, hevol⟩
      rw [ToLLBC.cases_iff]
      exact ⟨ws, rfl, hvals⟩
  | @cons Ω op v Ω' T n τs ops vs Ωs T_d σ
      hop hv henvs hstart' hd hn hτ hargs' hσ hlenf hf' hvalues hsteps hend ih =>
      obtain ⟨hargs, τf, heq, hlen, hfields⟩ := EvalOp.consFields_legacy hargs' hσ hlenf hf'
      have hstart := hstart'.symm
      intro Ω_l h hEnv
      subst hop; subst hv
      have h₀ : LLBC.SimInv D Δ Γ Ωs[0] := hstart ▸ h
      have hEnv₀ : EnvToLLBC D Δ Ωs[0] Ω_l := hstart ▸ hEnv
      obtain ⟨ws, Λ, heval, hvals, hfinal, hevol, hstate⟩ :=
        sequence_transfer henvs hvalues
          (fun i hi hs => ((hsteps i hi).weak_preserves hs).1) ih h₀ hEnv₀
      have hfieldEq :
          T_d.fieldTypes n T_d.emptyLftArgs
            (τs.map (BC.Ty.subst Δ.layoutSubst)) =
          τf.map (BC.Ty.subst Δ.layoutSubst) := by
        rw [← fieldTypes_operand_subst h.1.declsWf hd (by omega), heq]
      have hwslen : ws.length = τf.length := hvals.length_eq.symm.trans hlen
      have hfieldlen : ws.length = (τf.map (BC.Ty.subst Δ.layoutSubst)).length := by
        simpa only [List.length_map] using hwslen
      have hcompat : ∀ k (hk : k < ws.length),
          ws[k].Compatible D (τf.map (BC.Ty.subst Δ.layoutSubst))[k] := by
        intro k hk
        have hkv : k < vs.length := by simpa only [hvals.length_eq] using hk
        have hw := hstate.1.held (List.getElem_mem hkv)
        simpa only [List.get_eq_getElem, List.getElem_map] using
          CompatType.toLLBC_weak h.1.declsWf h.1.tyVarsWf hw
            (hfields k hkv) (hvals.get hkv hk)
      have hAnn : List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ')
          τs (τs.map (BC.Ty.subst Δ.layoutSubst)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simp only [List.get_eq_getElem, List.getElem_map]
        exact .refl
      rw [hend] at hfinal
      rw [hstart, hend] at hevol
      refine ⟨.adt T n (τs.map (BC.Ty.subst Δ.layoutSubst)) ws, Λ, ?_, ?_, hfinal, hevol⟩
      · refine .cons (T_d := T_d)
          (τs := τs.map (BC.Ty.subst Δ.layoutSubst))
          (τ_f := τf.map (BC.Ty.subst Δ.layoutSubst))
          ?_ hd hn ?_ heval hfieldEq ?_ hcompat rfl
        · simp [BC.Operand.subst]
        · simpa only [List.length_map] using hτ
        · exact hfieldlen
      · rw [ToLLBC.cases_iff]
        exact ⟨τs.map (BC.Ty.subst Δ.layoutSubst), ws, rfl, hAnn, hvals⟩

end OperandSimulation

/-- Every source operand transfers from any initially related target environment. -/
theorem EvalOp.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {op : BC.Operand} {v : Value}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalOp D Δ Γ Ω_r op v Ω'_r) :
    ∃ w Ω'_l, LLBC.EvalOp D Ω_l (op.subst Δ.layoutSubst) w Ω'_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  obtain ⟨w, Ω'_l, ht, hv, hfinal, hevol⟩ :=
    OperandSimulation.weak_evalOp_transfer he hinv hEnv
  exact ⟨w, Ω'_l, ht, hv, hfinal⟩

/-- Transfer the indexed source operand premises used by tuples, constructors,
    and calls; no additional source operand-list judgement is assumed. -/
theorem evalOps_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {ops : List BC.Operand}
    {vs : List Value} {Ωs : List Env}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (henvs : Ωs.length = ops.length + 1)
    (hstart : Ωs[0] = Ω_r) (hend : Ωs[ops.length] = Ω'_r)
    (hvalues : vs.length = ops.length)
    (hsteps : ∀ i (hi : i < ops.length),
      EvalOp D Δ Γ (Env.consAnonList (vs.take i).reverse Ωs[i]) ops[i] vs[i]
        (Env.consAnonList (vs.take i).reverse Ωs[i + 1])) :
    ∃ ws Ω'_l, LLBC.EvalOps D Ω_l (ops.map (BC.Operand.subst Δ.layoutSubst)) ws Ω'_l ∧
      List.Forall₂ (ToLLBC D Δ) vs ws ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  have hctx : LLBC.SimInv D Δ Γ Ωs[0] := hstart ▸ hinv
  have hEnv₀ : EnvToLLBC D Δ Ωs[0] Ω_l := hstart ▸ hEnv
  obtain ⟨ws, Ω'_l, ht, hv, hfinal, hevol⟩ :=
    OperandSimulation.sequence_transfer henvs hvalues
      (fun i hi hs => ((hsteps i hi).weak_preserves hs).1)
      (fun i hi => OperandSimulation.weak_evalOp_transfer (hsteps i hi)) hctx hEnv₀
  rw [hend] at hfinal
  exact ⟨ws, Ω'_l, ht, hv, hfinal⟩

end BorrowCheck.LLBCA

end
