module

public import BorrowCheck.LLBCA.Proofs.RawRepresentation

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Runtime inversion preserves concrete literals, but not transparency.
    ADT exposure/refolding may change optional-list presence, so the target
    list is existential rather than fixed to the source list. -/
theorem EqModComp.invert {D : BC.DeclCtx} {v w : Value}
    (h : EqModComp D v w) :
    match v with
    | .lit q l => ∃ transparent', w = .lit q ⟨transparent', l.lit⟩
    | .ifThenElse s b u τ_i_0 τ =>
        ∃ u' τ', w = .ifThenElse s b u' τ_i_0 τ' ∧ EqModComp D u u' ∧ BC.Compat D τ τ'
    | .var a u => ∃ u', w = .var a u' ∧ EqModComp D u u'
    | .tuple vs => ∃ ws, w = .tuple ws ∧ EqModCompList D vs ws
    | .box u => ∃ u', w = .box u' ∧ EqModComp D u u'
    | .mutLoan vis ℓ α₀ α τ _ =>
        ∃ τ' ts', w = .mutLoan vis ℓ α₀ α τ' ts' ∧ BC.Compat D τ τ' ∧
          ∀ t ∈ ts', BC.Compat D τ' t
    | .mutBorrow ℓ α₀ α τ₀ τ u =>
        ∃ τ' u', w = .mutBorrow ℓ α₀ α τ₀ τ' u' ∧
          BC.Compat D τ τ' ∧ EqModComp D u u'
    | .deadMutBorrow α tp₀ tp tc₀ tc u =>
        ∃ tp' tc' u', w = .deadMutBorrow α tp₀ tp' tc₀ tc' u' ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ EqModCompOpt D u u'
    | .cyclicMutLoan vis ℓ _ α τ _ =>
        ∃ Α'_c τ' ts', w = .cyclicMutLoan vis ℓ Α'_c α τ' ts' ∧ BC.Compat D τ τ' ∧
          ∀ t ∈ ts', BC.Compat D τ' t
    | .cyclicMutBorrow ℓ _ α tp₀ tp tc₀ tc u =>
        ∃ Α'_c tp' tc' u', w = .cyclicMutBorrow ℓ Α'_c α tp₀ tp' tc₀ tc' u' ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ EqModComp D u u'
    | .pinnedMutBorrow ℓ α₀ β_c tp₀ tp tc u =>
        ∃ tp' tc' u', w = .pinnedMutBorrow ℓ α₀ β_c tp₀ tp' tc' u' ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ EqModComp D u u'
    | .virtualMutLoan α₀ α u τ _ =>
        ∃ u' τ' ts', w = .virtualMutLoan α₀ α u' τ' ts' ∧
          EqModComp D u u' ∧ BC.Compat D τ τ' ∧
          ∀ t ∈ ts', BC.Compat D τ' t
    | .fakeMutLoan α u => ∃ u', w = .fakeMutLoan α u' ∧ EqModComp D u u'
    | .shrLoan _ ℓ α u => ∃ vis' u', w = .shrLoan vis' ℓ α u' ∧ EqModComp D u u'
    | .shrBorrow ℓ α₀ τ₀ α τ =>
        ∃ τ'₀ τ', w = .shrBorrow ℓ α₀ τ'₀ α τ' ∧
          BC.Compat D τ₀ τ'₀ ∧ BC.Compat D τ τ'
    | .deadShrBorrow α τ₀ τ u =>
        ∃ τ' u', w = .deadShrBorrow α τ₀ τ' u' ∧ BC.Compat D τ τ' ∧ EqModCompOpt D u u'
    | .resLoan res ℓ α₀ α p c vis β₀ β f _ =>
        ∃ p' c' f' ts', w = .resLoan res ℓ α₀ α p' c' vis β₀ β f' ts' ∧
          BC.Compat D p p' ∧ BC.Compat D f f' ∧
          (∀ t ∈ ts', BC.Compat D f' t) ∧ EqModComp D c c'
    | .resBorrow res_b ℓ α₀ α p _ β₀ β f₀ f =>
        ∃ p' ts' f', w = .resBorrow res_b ℓ α₀ α p' ts' β₀ β f₀ f' ∧
          BC.Compat D p p' ∧ BC.Compat D f f' ∧ ∀ t ∈ ts', BC.Compat D p' t
    | .activatedResLoan α p c β f l =>
        ∃ p' c' f' l', w = .activatedResLoan α p' c' β f' l' ∧
          BC.Compat D p p' ∧ BC.Compat D c c' ∧ BC.Compat D f f' ∧ EqModComp D l l'
    | .activatedResBorrow α p β f b =>
        ∃ p' f' b', w = .activatedResBorrow α p' β f' b' ∧
          BC.Compat D p p' ∧ BC.Compat D f f' ∧ EqModComp D b b'
    | .cyclicResLoan vis ℓ _ β₀ β f _ c =>
        ∃ Α'_c f' ts' c', w = .cyclicResLoan vis ℓ Α'_c β₀ β f' ts' c' ∧
          BC.Compat D f f' ∧ (∀ t ∈ ts', BC.Compat D f' t) ∧ EqModComp D c c'
    | .cyclicResBorrow ℓ _ β₀ β f₀ f p _ =>
        ∃ Α'_c f' p' ts', w = .cyclicResBorrow ℓ Α'_c β₀ β f₀ f' p' ts' ∧
          BC.Compat D p p' ∧ BC.Compat D f f' ∧ ∀ t ∈ ts', BC.Compat D p' t
    | .adt T n _ _ ts vs _ _ _ =>
        ∃ cons' αs'? ts' ws ηs ζ φ, w = .adt T n cons' αs'? ts' ws ηs ζ φ ∧
          (∃ hlen : ts.length = ts'.length,
            ∀ i (hi : i < ts.length), BC.Compat D ts[i] ts'[i]) ∧ EqModCompList D vs ws
    | .variants T n _ vs _ =>
        (∃ ts' ws V', w = .variants T n ts' ws V' ∧ EqModCompList D vs ws) ∨
          ∃ ts' ws, w = .adt T n true none ts' ws [] none false ∧ EqModCompList D vs ws
    | .fnPtr f τs τ_fn τ_fn_0 =>
        ∃ τ'_fn, w = .fnPtr f τs τ'_fn τ_fn_0 ∧ BC.Compat D τ_fn τ'_fn
    | .bot u τ =>
        ∃ u' τ', w = .bot u' τ' ∧ BC.Compat D τ τ' ∧ EqModCompOpt D u u' := by
  cases h with
  | lit hv hw =>
      subst v
      exact ⟨_, hw⟩
  | ifThenElse hv hw hr hc => subst v; exact ⟨_, _, hw, hr, hc⟩
  | var hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | tuple hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | box hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | mutLoan hv hc ht hw => subst v; exact ⟨_, _, hw, hc, ht⟩
  | mutBorrow hv hc hr hw => subst v; exact ⟨_, _, hw, hc, hr⟩
  | deadMutBorrow hv hp hc hr hw => subst v; exact ⟨_, _, _, hw, hp, hc, hr⟩
  | cyclicMutLoan hv hc ht hw => subst v; exact ⟨_, _, _, hw, hc, ht⟩
  | cyclicMutBorrow hv hp hc hr hw => subst v; exact ⟨_, _, _, _, hw, hp, hc, hr⟩
  | pinnedMutBorrow hv hp hc hr hw => subst v; exact ⟨_, _, _, hw, hp, hc, hr⟩
  | virtualMutLoan hv hr hc ht hw => subst v; exact ⟨_, _, _, hw, hr, hc, ht⟩
  | fakeMutLoan hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | shrLoan hv hr hw => subst v; exact ⟨_, _, hw, hr⟩
  | shrBorrow hv h₀ hc hw => subst v; exact ⟨_, _, hw, h₀, hc⟩
  | deadShrBorrow hv hc hr hw => subst v; exact ⟨_, _, hw, hc, hr⟩
  | resLoan hv hw hp hf hs hr => subst v; exact ⟨_, _, _, _, hw, hp, hf, hs, hr⟩
  | resBorrow hv hw hp hf hs => subst v; exact ⟨_, _, _, hw, hp, hf, hs⟩
  | activatedResLoan hv hw hp hc hf hr => subst v; exact ⟨_, _, _, _, hw, hp, hc, hf, hr⟩
  | activatedResBorrow hv hw hp hf hr => subst v; exact ⟨_, _, _, hw, hp, hf, hr⟩
  | cyclicResLoan hv hw hf hs hr => subst v; exact ⟨_, _, _, _, hw, hf, hs, hr⟩
  | cyclicResBorrow hv hw hp hf hs => subst v; exact ⟨_, _, _, _, hw, hp, hf, hs⟩
  | adt hv hshape hshape' harities hboth hl ht hr hτ hex hη hφ hζ hw =>
      subst v; exact ⟨_, _, _, _, _, _, _, hw, ⟨hl, ht⟩, hr⟩
  | variants hv hw _ _ _ _ _ _ _ _ _ _ _ _ _ hr => subst v; exact .inl ⟨_, _, _, hw, hr⟩
  | variantsCons hv hw _ _ hr => subst v; exact .inr ⟨_, _, hw, hr⟩
  | bot hv hc hr hw => subst v; exact ⟨_, _, hw, hc, hr⟩
  | fnPtr hv hfn hw =>
      subst v; exact ⟨_, hw, hfn⟩

/-- Backward runtime inversion, likewise retaining a separate source ADT list. -/
theorem EqModComp.invert_back {D : BC.DeclCtx} {v w : Value}
    (h : EqModComp D v w) :
    match w with
    | .lit q l => ∃ transparent, v = .lit q ⟨transparent, l.lit⟩
    | .ifThenElse s b u' τ_i_0 τ' =>
        ∃ u τ, v = .ifThenElse s b u τ_i_0 τ ∧ EqModComp D u u' ∧ BC.Compat D τ τ'
    | .var a u' => ∃ u, v = .var a u ∧ EqModComp D u u'
    | .tuple ws => ∃ vs, v = .tuple vs ∧ EqModCompList D vs ws
    | .box u' => ∃ u, v = .box u ∧ EqModComp D u u'
    | .mutLoan vis ℓ α₀ α τ' _ =>
        ∃ τ ts, v = .mutLoan vis ℓ α₀ α τ ts ∧ BC.Compat D τ τ'
    | .mutBorrow ℓ α₀ α τ₀ τ' u' =>
        ∃ τ u, v = .mutBorrow ℓ α₀ α τ₀ τ u ∧ BC.Compat D τ τ' ∧ EqModComp D u u'
    | .deadMutBorrow α tp₀ tp' tc₀ tc' u' =>
        ∃ tp tc u, v = .deadMutBorrow α tp₀ tp tc₀ tc u ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ EqModCompOpt D u u'
    | .cyclicMutLoan vis ℓ _ α τ' _ =>
        ∃ Α_c τ ts, v = .cyclicMutLoan vis ℓ Α_c α τ ts ∧ BC.Compat D τ τ'
    | .cyclicMutBorrow ℓ _ α tp₀ tp' tc₀ tc' u' =>
        ∃ Α_c tp tc u, v = .cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc u ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ EqModComp D u u'
    | .pinnedMutBorrow ℓ α₀ β_c tp₀ tp' tc' u' =>
        ∃ tp tc u, v = .pinnedMutBorrow ℓ α₀ β_c tp₀ tp tc u ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ EqModComp D u u'
    | .virtualMutLoan α₀ α u' τ' _ =>
        ∃ u τ ts, v = .virtualMutLoan α₀ α u τ ts ∧
          EqModComp D u u' ∧ BC.Compat D τ τ'
    | .fakeMutLoan α u' => ∃ u, v = .fakeMutLoan α u ∧ EqModComp D u u'
    | .shrLoan _ ℓ α u' => ∃ vis u, v = .shrLoan vis ℓ α u ∧ EqModComp D u u'
    | .shrBorrow ℓ α₀ τ'₀ α τ' =>
        ∃ τ₀ τ, v = .shrBorrow ℓ α₀ τ₀ α τ ∧
          BC.Compat D τ₀ τ'₀ ∧ BC.Compat D τ τ'
    | .deadShrBorrow α τ₀ τ' u' =>
        ∃ τ u, v = .deadShrBorrow α τ₀ τ u ∧ BC.Compat D τ τ' ∧ EqModCompOpt D u u'
    | .resLoan res ℓ α₀ α p' c' vis β₀ β f' _ =>
        ∃ p c f ts, v = .resLoan res ℓ α₀ α p c vis β₀ β f ts ∧
          BC.Compat D p p' ∧ BC.Compat D f f' ∧ EqModComp D c c'
    | .resBorrow res_b ℓ α₀ α p' _ β₀ β f₀ f' =>
        ∃ p ts f, v = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f ∧
          BC.Compat D p p' ∧ BC.Compat D f f'
    | .activatedResLoan α p' c' β f' l' =>
        ∃ p c f l, v = .activatedResLoan α p c β f l ∧
          BC.Compat D p p' ∧ BC.Compat D c c' ∧ BC.Compat D f f' ∧ EqModComp D l l'
    | .activatedResBorrow α p' β f' b' =>
        ∃ p f b, v = .activatedResBorrow α p β f b ∧
          BC.Compat D p p' ∧ BC.Compat D f f' ∧ EqModComp D b b'
    | .cyclicResLoan vis ℓ _ β₀ β f' _ c' =>
        ∃ Α_c f ts c, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts c ∧
          BC.Compat D f f' ∧ EqModComp D c c'
    | .cyclicResBorrow ℓ _ β₀ β f₀ f' p' _ =>
        ∃ Α_c f p ts, v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts ∧
          BC.Compat D p p' ∧ BC.Compat D f f'
    | .adt T n _ _ ts' ws _ _ _ =>
        (∃ cons αs? ts vs ηs ζ φ, v = .adt T n cons αs? ts vs ηs ζ φ ∧
          (∃ hlen : ts.length = ts'.length,
            ∀ i (hi : i < ts.length), BC.Compat D ts[i] ts'[i]) ∧ EqModCompList D vs ws) ∨
          ∃ ts vs V, v = .variants T n ts vs V ∧ EqModCompList D vs ws
    | .variants T n _ ws _ =>
        ∃ ts vs V, v = .variants T n ts vs V ∧ EqModCompList D vs ws
    | .fnPtr f τs τ'_fn τ_fn_0 =>
        ∃ τ_fn, v = .fnPtr f τs τ_fn τ_fn_0 ∧ BC.Compat D τ_fn τ'_fn
    | .bot u' τ' =>
        ∃ u τ, v = .bot u τ ∧ BC.Compat D τ τ' ∧ EqModCompOpt D u u' := by
  cases h with
  | lit hv hw =>
      subst w
      exact ⟨_, hv⟩
  | ifThenElse hv hw hr hc => subst w; exact ⟨_, _, hv, hr, hc⟩
  | var hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | tuple hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | box hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | mutLoan hv hc ht hw => subst w; exact ⟨_, _, hv, hc⟩
  | mutBorrow hv hc hr hw => subst w; exact ⟨_, _, hv, hc, hr⟩
  | deadMutBorrow hv hp hc hr hw => subst w; exact ⟨_, _, _, hv, hp, hc, hr⟩
  | cyclicMutLoan hv hc ht hw => subst w; exact ⟨_, _, _, hv, hc⟩
  | cyclicMutBorrow hv hp hc hr hw => subst w; exact ⟨_, _, _, _, hv, hp, hc, hr⟩
  | pinnedMutBorrow hv hp hc hr hw => subst w; exact ⟨_, _, _, hv, hp, hc, hr⟩
  | virtualMutLoan hv hr hc ht hw => subst w; exact ⟨_, _, _, hv, hr, hc⟩
  | fakeMutLoan hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | shrLoan hv hr hw => subst w; exact ⟨_, _, hv, hr⟩
  | shrBorrow hv h₀ hc hw => subst w; exact ⟨_, _, hv, h₀, hc⟩
  | deadShrBorrow hv hc hr hw => subst w; exact ⟨_, _, hv, hc, hr⟩
  | resLoan hv hw hp hf hs hr => subst w; exact ⟨_, _, _, _, hv, hp, hf, hr⟩
  | resBorrow hv hw hp hf hs => subst w; exact ⟨_, _, _, hv, hp, hf⟩
  | activatedResLoan hv hw hp hc hf hr => subst w; exact ⟨_, _, _, _, hv, hp, hc, hf, hr⟩
  | activatedResBorrow hv hw hp hf hr => subst w; exact ⟨_, _, _, hv, hp, hf, hr⟩
  | cyclicResLoan hv hw hf hs hr => subst w; exact ⟨_, _, _, _, hv, hf, hr⟩
  | cyclicResBorrow hv hw hp hf hs => subst w; exact ⟨_, _, _, _, hv, hp, hf⟩
  | adt hv hshape hshape' harities hboth hl ht hr hτ hex hη hφ hζ hw =>
      subst w; exact .inl ⟨_, _, _, _, _, _, _, hv, ⟨hl, ht⟩, hr⟩
  | variants hv hw _ _ _ _ _ _ _ _ _ _ _ _ _ hr => subst w; exact ⟨_, _, _, hv, hr⟩
  | variantsCons hv hw _ _ hr => subst w; exact .inr ⟨_, _, _, hv, hr⟩
  | bot hv hc hr hw => subst w; exact ⟨_, _, hv, hc, hr⟩
  | fnPtr hv hfn hw =>
      subst w; exact ⟨_, hv, hfn⟩

theorem EqModCompList.getElem? {D : BC.DeclCtx} {vs ws : List Value}
    (h : EqModCompList D vs ws) (i : Nat) :
    Option.Rel (EqModComp D) vs[i]? ws[i]? := by
  have hr := h.forall₂
  clear h
  induction hr generalizing i with
  | nil => exact .none
  | cons hh ht ih =>
      cases i with
      | zero => exact .some hh
      | succ i => exact ih i

theorem EqModComp.ids {D : BC.DeclCtx} {v w : Value}
    (h : EqModComp D v w) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  cases h with
  | ifThenElse hv hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | lit hv hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | var hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | tuple hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | box hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | mutLoan hv hc ht hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | mutBorrow hv hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | deadMutBorrow hv hp hc hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | cyclicMutLoan hv hc ht hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | cyclicMutBorrow hv hp hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | pinnedMutBorrow hv hp hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | virtualMutLoan hv hr hc ht hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | fakeMutLoan hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | shrLoan hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | shrBorrow hv h₀ hc hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | deadShrBorrow hv hc hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | adt hv hshape hshape' harities hboth hl ht hr hτ hex hη hφ hζ hw =>
      subst v; subst w; exact ⟨rfl, rfl⟩
  | variants hv hw _ _ _ _ _ _ _ _ _ _ _ _ _ hr | variantsCons hv hw _ _ hr =>
      subst v; subst w; exact ⟨rfl, rfl⟩
  | bot hv hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | fnPtr hv hfn hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | resLoan hv hw | resBorrow hv hw | activatedResLoan hv hw
  | activatedResBorrow hv hw | cyclicResLoan hv hw | cyclicResBorrow hv hw =>
      subst v; subst w; exact ⟨rfl, rfl⟩

theorem EqModComp.childAt {D : BC.DeclCtx} {v w : Value}
    (h : EqModComp D v w) (e : PathElem) :
    Option.Rel (EqModComp D) (v.childAt e) (w.childAt e) := by
  cases h with
  | ifThenElse hv hw hr hc =>
      subst v; subst w
      cases e with
      | ifThenElse => exact .some hr
      | var | deref | loan | cycle | bot | field i => exact .none
  | resLoan hv hw hp hf hs hr | activatedResLoan hv hw hp hc hf hr
  | activatedResBorrow hv hw hp hf hr | cyclicResLoan hv hw hf hs hr =>
      subst v; subst w
      cases e with
      | loan => exact .some hr
      | var | deref | cycle | bot | field i | ifThenElse => exact .none
  | resBorrow hv hw | cyclicResBorrow hv hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
  | lit hv hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
  | fnPtr hv hfn hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
  | var hv hr hw =>
      subst v; subst w
      cases e with
      | var => exact .some hr
      | deref | loan | cycle | bot | field i | ifThenElse => exact .none
  | tuple hv hr hw =>
      subst v; subst w
      cases e with
      | field i => exact hr.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  | box hv hr hw =>
      subst v; subst w
      cases e with
      | deref => exact .some hr
      | var | loan | cycle | bot | field i | ifThenElse => exact .none
  | mutLoan hv hc ht hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
  | mutBorrow hv hc hr hw =>
      subst v; subst w
      cases e with
      | deref => exact .some hr
      | var | loan | cycle | bot | field i | ifThenElse => exact .none
  | deadMutBorrow hv hp hc hr hw =>
      subst v; subst w
      cases hr with
      | none hv hw =>
          subst_vars
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
      | some hv hr hw =>
          subst_vars
          cases e with
          | bot => exact .some hr
          | var | deref | loan | cycle | field i | ifThenElse => exact .none
  | cyclicMutLoan hv hc ht hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
  | cyclicMutBorrow hv hp hc hr hw =>
      subst v; subst w
      cases e with
      | cycle => exact .some hr
      | var | deref | loan | bot | field i | ifThenElse => exact .none
  | pinnedMutBorrow hv hp hc hr hw =>
      subst v; subst w
      cases e with
      | deref => exact .some hr
      | var | loan | cycle | bot | field i | ifThenElse => exact .none
  | virtualMutLoan hv hr hc ht hw =>
      subst v; subst w
      cases e with
      | loan => exact .some hr
      | var | deref | cycle | bot | field i | ifThenElse => exact .none
  | fakeMutLoan hv hr hw =>
      subst v; subst w
      cases e with
      | loan => exact .some hr
      | var | deref | cycle | bot | field i | ifThenElse => exact .none
  | shrLoan hv hr hw =>
      subst v; subst w
      cases e with
      | loan => exact .some hr
      | var | deref | cycle | bot | field i | ifThenElse => exact .none
  | shrBorrow hv h₀ hc hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
  | deadShrBorrow hv hc hr hw =>
      subst v; subst w
      cases hr with
      | none hv hw =>
          subst_vars
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
      | some hv hr hw =>
          subst_vars
          cases e with
          | bot => exact .some hr
          | var | deref | loan | cycle | field i | ifThenElse => exact .none
  | adt hv hshape hshape' harities hboth hl ht hr hτ hex hη hφ hζ hw | variants hv hw _ _ _ _ _ _ _ _ _ _ _ _ _ hr
  | variantsCons hv hw _ _ hr =>
      subst v; subst w
      cases e with
      | field i => exact hr.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  | bot hv hc hr hw =>
      subst v; subst w
      cases hr with
      | none hv hw =>
          subst_vars
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => exact .none
      | some hv hr hw =>
          subst_vars
          cases e with
          | bot => exact .some hr
          | var | deref | loan | cycle | field i | ifThenElse => exact .none

theorem EqModComp.read {D : BC.DeclCtx} {v w u : Value} {P : PathElems}
    (h : EqModComp D v w) (hr : Read v P u) :
    ∃ u', Read w P u' ∧ EqModComp D u u' := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨v₁, hv, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hv] at hc
      cases hw : w.childAt e with
      | none => rw [hw] at hc; cases hc
      | some w₁ =>
          rw [hw] at hc
          cases hc with
          | some hs =>
              obtain ⟨u', hr', hs'⟩ := ih hs hr
              exact ⟨u', Read.cons_iff.mpr ⟨w₁, hw, hr'⟩, hs'⟩

theorem EqModComp.read_back {D : BC.DeclCtx} {v w u : Value} {P : PathElems}
    (h : EqModComp D v w) (hr : Read w P u) :
    ∃ u₀, Read v P u₀ ∧ EqModComp D u₀ u := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨v, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨w₁, hw, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hw] at hc
      cases hv : v.childAt e with
      | none => rw [hv] at hc; cases hc
      | some v₁ =>
          rw [hv] at hc
          cases hc with
          | some hs =>
              obtain ⟨u₀, hr₀, hs₀⟩ := ih hs hr
              exact ⟨u₀, Read.cons_iff.mpr ⟨v₁, hv, hr₀⟩, hs₀⟩

end BorrowCheck.LLBCA

end
