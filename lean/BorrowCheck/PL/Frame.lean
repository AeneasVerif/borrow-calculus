module

public import BorrowCheck.PL.EvalRvalue

@[expose] public section

namespace BorrowCheck.PL

@[rules "PL frame allocation", "AllocFrame",
  typst "plAllocFrame" [true, true, true] false]
inductive AllocFrame : State → List (String × Value) → State → Prop where
  /-- AllocFrame-Empty -/
  | empty : ∀ {S S' : State} {vars : List (String × Value)} {H : Heap} {Ω : Env},
      S = ⟨H, Ω⟩ → vars = [] → S' = ⟨H, .frame :: Ω⟩ →
      AllocFrame S vars S'
  /-- AllocFrame-Cons -/
  | cons : ∀ {S S'' : State} {vars vars' : List (String × Value)}
      {H H' H'' : Heap} {Ω Ω' Ω'' : Env} {x : String} {v : Value}
      {id_block : BlockId},
      S = ⟨H, Ω⟩ → vars = (x, v) :: vars' →
      AllocFrame ⟨H, Ω⟩ vars' ⟨H', Ω'⟩ →
      id_block ∉ H'.dom →
      H'' = H'.update id_block (.value v) →
      Ω'' = .binding x id_block :: Ω' → S'' = ⟨H'', Ω''⟩ →
      AllocFrame S vars S''

@[rules "PL frame deallocation", "PopFrame",
  typst "plPopFrame" [true, true] false]
inductive PopFrame : State → State → Prop where
  /-- PopFrame-Frame -/
  | frame : ∀ {S S' : State} {H : Heap} {Ω : Env},
      S = ⟨H, .frame :: Ω⟩ → S' = ⟨H, Ω⟩ → PopFrame S S'
  /-- PopFrame-Binding -/
  | binding : ∀ {S S' : State} {H H' H'' : Heap} {Ω Ω' : Env}
      {x : String} {id_block : BlockId},
      S = ⟨H, .binding x id_block :: Ω⟩ →
      PopFrame ⟨H, Ω⟩ ⟨H', Ω'⟩ →
      H'' = H'.update id_block .freed → S' = ⟨H'', Ω'⟩ → PopFrame S S'

@[rules "PL call initialization", "Call",
  typst "plCallInit" [true, true, true, true, true, true, true, true] false]
inductive CallInit (D : BC.DeclCtx) (S : State) (f : String) (αs : List BC.Lifetime)
    (τs : List BC.Ty) (ops : List BC.Operand) (S_e : State) (b : BC.Block) : Prop where
  /-- Call-Init -/
  | init : ∀ {f_d : BC.FunDecl} {inputs locals : List (String × BC.Ty)} {m : Nat}
      {vs : List Value} {σ : BC.Subst} {vars : List (String × Value)},
      D.HasFunDecl f f_d →
      f_d.inputs = inputs → f_d.locals = locals →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      (hm : m = ops.length) →
      (hops : ops.length = vs.length) →
      (hinputs : vs.length = inputs.length) →
      (∀ k (hk : k < m), EvalOp D S ops[k] vs[k]) →
      σ = f_d.substParams (αs.map some) τs →
      (∀ k (hk : k < m), vs[k].Compatible D (inputs[k].2.subst σ)) →
      vars = (BC.outVar, .bot (f_d.output.subst σ)) ::
        (inputs.zip vs).map (fun p => (p.1.1, p.2)) ++
        locals.map (fun p => (p.1, .bot (p.2.subst σ))) →
      AllocFrame S vars.reverse S_e →
      b = BC.Block.subst σ f_d.body →
      CallInit D S f αs τs ops S_e b

attribute [docRule "Empty"] AllocFrame.empty
attribute [docRule "Cons"] AllocFrame.cons
attribute [docRule "Frame"] PopFrame.frame
attribute [docRule "Binding"] PopFrame.binding
attribute [docRule "Init", docKeepEqualities] CallInit.init

end BorrowCheck.PL

end
