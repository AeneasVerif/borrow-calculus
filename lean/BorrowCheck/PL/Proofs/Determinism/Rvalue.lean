module

public import BorrowCheck.PL.Proofs.Determinism.Comparison
public import BorrowCheck.BC.Proofs.Declarations

@[expose] public section

namespace BorrowCheck.PL

private def Defined {α : Type} (P : α → Prop) : Prop := ∃ a, P a

private noncomputable def pick {α : Type} [Nonempty α] (P : α → Prop) : α := Classical.epsilon P

private theorem unique_iff {α : Type} [Nonempty α] {P : α → Prop}
    (hP : ∀ a b, P a → P b → a = b) {a : α} : P a ↔ Defined P ∧ pick P = a :=
  ⟨fun h => ⟨⟨a, h⟩, hP _ _ (Classical.epsilon_spec ⟨a, h⟩) h⟩,
    fun ⟨⟨_, hb⟩, he⟩ => he ▸ Classical.epsilon_spec ⟨_, hb⟩⟩

private theorem evalOp_iff {D : BC.DeclCtx} {S : State} {op : BC.Operand} {v : Value} :
    EvalOp D S op v ↔ Defined (EvalOp D S op) ∧ pick (EvalOp D S op) = v :=
  unique_iff fun _ _ h h' => h.deterministic _ h'

private theorem place_iff {D : BC.DeclCtx} {S : State} {p : BC.Place} {w : Value} {π : Path} :
    Place D S p w π ↔ Defined (Function.uncurry (Place D S p)) ∧
      pick (Function.uncurry (Place D S p)) = (w, π) :=
  unique_iff (P := Function.uncurry (Place D S p)) (a := (w, π)) fun _ _ h h' =>
    Prod.ext (Place.deterministic h h').1 (Place.deterministic h h').2

private theorem hasLayout_iff {D : BC.DeclCtx} {v : Value} {τ : BC.Ty} :
    v.HasLayout D τ ↔ Defined (v.HasLayout D) ∧ pick (v.HasLayout D) = τ :=
  unique_iff fun _ _ h h' => Value.HasLayout.deterministic h h'

/-- Every rvalue but `new` evaluates in one way: only `Rv-New` chooses a block. -/
theorem EvalRv.deterministic {D : BC.DeclCtx} {S : State} {rv : BC.Rvalue} {v v' : Value}
    {S₁ S₁' : State} (hn : ∀ op, rv ≠ .new op) (h : EvalRv D S rv v S₁)
    (h' : EvalRv D S rv v' S₁') : v' = v ∧ S₁' = S₁ := by
  cases h <;> cases h' <;> subst_vars <;> (try exact absurd rfl (hn _)) <;>
    (try injections) <;> subst_vars <;> simp_all [evalOp_iff, place_iff, hasLayout_iff] <;>
    casesm* _ ∧ _ <;> subst_vars <;> simp_all

/-- `Rv-New`, inverted: the block is the only choice. -/
theorem EvalRv.new_inv {D : BC.DeclCtx} {S S' : State} {op : BC.Operand} {v : Value}
    (h : EvalRv D S (.new op) v S') :
    ∃ v_op id_block τ_op, EvalOp D S op v_op ∧ id_block ∉ S.heap.dom ∧
      v_op.HasLayout D τ_op ∧ S' = ⟨S.heap.update id_block (.value v_op), S.env⟩ ∧
      v = .ptr ⟨id_block, []⟩ (.box τ_op) := by
  generalize hrv : BC.Rvalue.new op = rv at h
  cases h with
  | new hrv' hop hb hπ hl hτ hS' hv =>
    subst hrv'
    cases hrv
    subst hπ hτ hS' hv
    exact ⟨_, _, _, hop, hb, hl, rfl, rfl⟩
  | _ => subst hrv; contradiction

/-- The frame of a call whose arguments are known: `CallInit` chooses only its blocks. -/
theorem CallInit.frame {D : BC.DeclCtx} {S S_e : State} {f : String} {f_d : BC.FunDecl}
    {αs : List BC.Lifetime} {τs : List BC.Ty} {ops : List BC.Operand} {vs : List Value}
    {b : BC.Block} (h : CallInit D S f αs τs ops S_e b) (hf : D.HasFunDecl f f_d)
    (hlen : ops.length = vs.length) (hops : ∀ k (hk : k < ops.length), EvalOp D S ops[k] vs[k]) :
    AllocFrame S (((BC.outVar, Value.bot (f_d.output.subst (f_d.substParams (αs.map some) τs))) ::
        (f_d.inputs.zip vs).map (fun p => (p.1.1, p.2)) ++
        f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst (f_d.substParams (αs.map some) τs)))) :
          List (String × Value)).reverse) S_e ∧
    b = BC.Block.subst (f_d.substParams (αs.map some) τs) f_d.body := by
  cases h with
  | @init f_d' inputs locals m vs' σ vars hdecl hinputs hlocals hαs hτs hm hlen' hlen'' hall hσ
      hcompat hvars halloc hb =>
    cases BC.DeclCtx.HasFunDecl.unique hdecl hf
    have hvs : vs' = vs := by
      refine List.ext_getElem (hlen'.symm.trans hlen) fun k h₁ h₂ => ?_
      have hk : k < ops.length := hlen' ▸ h₁
      exact (hall k (hm ▸ hk)).deterministic _ (hops k hk)
    subst hvs hinputs hlocals hσ hvars hb
    exact ⟨halloc, rfl⟩

end BorrowCheck.PL

end
