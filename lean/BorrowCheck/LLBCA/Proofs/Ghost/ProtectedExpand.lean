module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol
public import BorrowCheck.BC.Proofs.Expand

@[expose] public section

/-!
# `protected` under simplification (RC-5-expand)

The output occurrences of `expand(s, b, τ)` are output occurrences of `τ`
(`PosOccurrence-IfThenElse` reads both branches), up to the re-choice of the opened binders:
`expand` may drop lifetimes from the `Fresh` sets of `PosOccurrence-FnPtr-*`, so the binders of
the target are re-chosen (`rechoose_open`) also fresh for the source.
-/

namespace BorrowCheck.LLBCA

/-- A chain of conditionals on `s` resolved by `b` (proof-only). -/
inductive ExpandItePath (s : BC.SymbolId) (b : Bool) : BC.Value → BC.Value → Prop where
  | refl (v : BC.Value) : ExpandItePath s b v v
  | step {τ₀ τ₁ v' : BC.Value} : ExpandItePath s b (if b then τ₀ else τ₁) v' →
      ExpandItePath s b (.ifThenElse s τ₀ τ₁) v'

/-- One step of `expand(s, b, ·)` at a node that is not a conditional on `s` (proof-only). -/
inductive ExpandHead (s : BC.SymbolId) (b : Bool) : BC.Value → BC.Value → Prop where
  | lit (l : BC.Literal.Ty) : ExpandHead s b (.lit l) (.lit l)
  | var (a : String) : ExpandHead s b (.var a) (.var a)
  | tuple (σs : List BC.Value) :
      ExpandHead s b (.tuple σs) (.tuple (σs.map (BC.Value.expandFn s b)))
  | mutBorrow (κ : Option BC.LftVar) (σp σc : BC.Value) :
      ExpandHead s b (.mutBorrow κ σp σc) (.mutBorrow κ (σp.expandFn s b) (σc.expandFn s b))
  | shrBorrow (κ : Option BC.LftVar) (σ : BC.Value) :
      ExpandHead s b (.shrBorrow κ σ) (.shrBorrow κ (σ.expandFn s b))
  | mutLoan (κ : Option BC.LftVar) (σ : BC.Value) :
      ExpandHead s b (.mutLoan κ σ) (.mutLoan κ (σ.expandFn s b))
  | shrLoan (κ : Option BC.LftVar) (σ : BC.Value) :
      ExpandHead s b (.shrLoan κ σ) (.shrLoan κ (σ.expandFn s b))
  | resBorrow (α : Option BC.LftVar) (σp : BC.Value) (β : Option BC.LftVar) (σf : BC.Value) :
      ExpandHead s b (.resBorrow α σp β σf) (.resBorrow α (σp.expandFn s b) β (σf.expandFn s b))
  | resLoan (α : Option BC.LftVar) (σp σc : BC.Value) (β : Option BC.LftVar) (σf : BC.Value) :
      ExpandHead s b (.resLoan α σp σc β σf)
        (.resLoan α (σp.expandFn s b) (σc.expandFn s b) β (σf.expandFn s b))
  | box (σ : BC.Value) : ExpandHead s b (.box σ) (.box (σ.expandFn s b))
  | adt (T : String) (κs : List (Option BC.LftVar)) (σs : List BC.Value) :
      ExpandHead s b (.adt T κs σs) (.adt T κs (σs.map (BC.Value.expandFn s b)))
  | cons (T : String) (n : Nat) (σs υs : List BC.Value) :
      ExpandHead s b (.cons T n σs υs) (.cons T n σs (υs.map (BC.Value.expandFn s b)))
  | bot (σ : BC.Value) : ExpandHead s b (.bot σ) (.bot σ)
  | fnPtr (n : Nat) (C : List BC.LftVarConstraint) (σs : List BC.Value) (σo : BC.Value) :
      ExpandHead s b (.fnPtr n C σs σo)
        (.fnPtr n C (σs.map (BC.Value.expandFn s b)) (σo.expandFn s b))
  | symbolic (s' : BC.SymbolId) (l : BC.Literal.Ty) :
      ExpandHead s b (.symbolic s' l) (.symbolic s' l)
  | ite {s' : BC.SymbolId} (σ₀ σ₁ : BC.Value) : s ≠ s' →
      ExpandHead s b (.ifThenElse s' σ₀ σ₁)
        (.ifThenElse s' (σ₀.expandFn s b) (σ₁.expandFn s b))

/-- `expand(s, b, v)` is one step of `expand` at the node reached from `v` through the resolved
    conditionals on `s`. -/
theorem expand_peel (s : BC.SymbolId) (b : Bool) :
    ∀ v : BC.Value, ∃ v', ExpandItePath s b v v' ∧ ExpandHead s b v' (v.expandFn s b)
  | .lit l => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .lit l⟩
  | .var a => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .var a⟩
  | .tuple σs => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .tuple σs⟩
  | .mutBorrow κ σp σc => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .mutBorrow κ σp σc⟩
  | .shrBorrow κ σ => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .shrBorrow κ σ⟩
  | .mutLoan κ σ => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .mutLoan κ σ⟩
  | .shrLoan κ σ => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .shrLoan κ σ⟩
  | .resBorrow α σp β σf => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .resBorrow α σp β σf⟩
  | .resLoan α σp σc β σf => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .resLoan α σp σc β σf⟩
  | .box σ => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .box σ⟩
  | .adt T κs σs => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .adt T κs σs⟩
  | .cons T n σs υs => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .cons T n σs υs⟩
  | .bot σ => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .bot σ⟩
  | .fnPtr n C σs σo => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .fnPtr n C σs σo⟩
  | .symbolic s' l => ⟨_, .refl _, by simp only [BC.Value.expandFn]; exact .symbolic s' l⟩
  | .ifThenElse s' σ₀ σ₁ => by
      by_cases hs : s = s'
      · subst hs
        cases b with
        | true =>
            obtain ⟨v', hp, hh⟩ := expand_peel s true σ₀
            refine ⟨v', .step hp, ?_⟩
            simpa only [BC.Value.expandFn, if_true] using hh
        | false =>
            obtain ⟨v', hp, hh⟩ := expand_peel s false σ₁
            refine ⟨v', .step hp, ?_⟩
            simpa only [BC.Value.expandFn, if_true, Bool.false_eq_true, if_false] using hh
      · refine ⟨_, .refl _, ?_⟩
        simp only [BC.Value.expandFn, if_neg hs]
        exact .ite σ₀ σ₁ hs

theorem ExpandHead.shrBorrow_inv {s : BC.SymbolId} {b : Bool} {v' w : BC.Value}
    {κ : Option BC.LftVar} (h : ExpandHead s b v' (.shrBorrow κ w)) :
    ∃ σ, v' = .shrBorrow κ σ ∧ σ.expandFn s b = w := by
  cases h with
  | shrBorrow _ σ => exact ⟨σ, rfl, rfl⟩

theorem ExpandHead.mutBorrow_inv {s : BC.SymbolId} {b : Bool} {v' wp wc : BC.Value}
    {κ : Option BC.LftVar} (h : ExpandHead s b v' (.mutBorrow κ wp wc)) :
    ∃ σp σc, v' = .mutBorrow κ σp σc ∧ σp.expandFn s b = wp ∧ σc.expandFn s b = wc := by
  cases h with
  | mutBorrow _ σp σc => exact ⟨σp, σc, rfl, rfl, rfl⟩

theorem ExpandHead.box_inv {s : BC.SymbolId} {b : Bool} {v' w : BC.Value}
    (h : ExpandHead s b v' (.box w)) : ∃ σ, v' = .box σ ∧ σ.expandFn s b = w := by
  cases h with
  | box σ => exact ⟨σ, rfl, rfl⟩

theorem ExpandHead.tuple_inv {s : BC.SymbolId} {b : Bool} {v' : BC.Value} {ws : List BC.Value}
    (h : ExpandHead s b v' (.tuple ws)) :
    ∃ σs, v' = .tuple σs ∧ σs.map (BC.Value.expandFn s b) = ws := by
  cases h with
  | tuple σs => exact ⟨σs, rfl, rfl⟩

theorem ExpandHead.adt_inv {s : BC.SymbolId} {b : Bool} {v' : BC.Value} {T : String}
    {κs : List (Option BC.LftVar)} {ws : List BC.Value}
    (h : ExpandHead s b v' (.adt T κs ws)) :
    ∃ σs, v' = .adt T κs σs ∧ σs.map (BC.Value.expandFn s b) = ws := by
  cases h with
  | adt _ _ σs => exact ⟨σs, rfl, rfl⟩

theorem ExpandHead.cons_inv {s : BC.SymbolId} {b : Bool} {v' : BC.Value} {T : String} {n : Nat}
    {τs ws : List BC.Value} (h : ExpandHead s b v' (.cons T n τs ws)) :
    ∃ σs, v' = .cons T n τs σs ∧ σs.map (BC.Value.expandFn s b) = ws := by
  cases h with
  | cons _ _ _ σs => exact ⟨σs, rfl, rfl⟩

theorem ExpandHead.fnPtr_inv {s : BC.SymbolId} {b : Bool} {v' : BC.Value} {n : Nat}
    {C : List BC.LftVarConstraint} {ws : List BC.Value} {wo : BC.Value}
    (h : ExpandHead s b v' (.fnPtr n C ws wo)) :
    ∃ σs σo, v' = .fnPtr n C σs σo ∧ σs.map (BC.Value.expandFn s b) = ws ∧
      σo.expandFn s b = wo := by
  cases h with
  | fnPtr _ _ σs σo => exact ⟨σs, σo, rfl, rfl, rfl⟩

theorem ExpandHead.ite_inv {s : BC.SymbolId} {b : Bool} {v' w₀ w₁ : BC.Value}
    {s' : BC.SymbolId} (h : ExpandHead s b v' (.ifThenElse s' w₀ w₁)) :
    ∃ σ₀ σ₁, v' = .ifThenElse s' σ₀ σ₁ ∧ σ₀.expandFn s b = w₀ ∧ σ₁.expandFn s b = w₁ := by
  cases h with
  | ite σ₀ σ₁ _ => exact ⟨σ₀, σ₁, rfl, rfl, rfl⟩

/-- An output occurrence of the node reached through resolved conditionals is one of `v`. -/
theorem ExpandItePath.posOccurrence {s : BC.SymbolId} {b : Bool} {Γ_b : LftCtx}
    {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx} {K K' : Finset BC.LftConstraint}
    {B B' : List BC.Lifetime} {variance : BC.Variance} {o : BC.Lifetime} {v v' : BC.Value}
    (hp : ExpandItePath s b v v')
    (h : PosOccurrence Γ_b G D Γ K B variance v' Γ' K' B' o) :
    PosOccurrence Γ_b G D Γ K B variance v Γ' K' B' o := by
  induction hp with
  | refl => exact h
  | step _ ih =>
      refine .ifThenElse rfl ?_ (ih h)
      cases b with
      | true => exact .inl rfl
      | false => exact .inr rfl

/-- Components of the `expand`ed lists, index by index. -/
theorem expand_getElem {s : BC.SymbolId} {b : Bool} {ρ : BC.Lifetime → BC.Lifetime}
    {σs τs : List BC.Value} (h : σs.map (BC.Value.expandFn s b) = τs.map (BC.Value.substLifetimes ρ))
    (i : Nat) (hi : i < τs.length) :
    ∃ hi' : i < σs.length, σs[i].expandFn s b = τs[i].substLifetimes ρ := by
  have hlen : σs.length = τs.length := by
    simpa only [List.length_map] using congrArg List.length h
  refine ⟨hlen ▸ hi, ?_⟩
  have := List.getElem_of_eq h (by simpa only [List.length_map, hlen] using hi)
  simpa only [List.getElem_map] using this

/-- **Back-translation of an output occurrence of `expand(s, b, v)`** (the `expand` variant of
    `PosOccurrence.rechoose`): the source value `v` is related to the renamed target by
    `expand(v) = ρ(v_t)`, and the opened binders are re-chosen also fresh for the lifetimes of
    the source function-pointer node (which `expand` may drop). -/
theorem PosOccurrence.expandBack (s : BC.SymbolId) (b : Bool) {Γ_b Γ_b' : LftCtx}
    {G G' : Finset BC.Lifetime}
    {D : BC.DeclCtx} {Γt : LftCtx} {Kt : Finset BC.LftConstraint} {Bt : List BC.Lifetime}
    {variance : BC.Variance} {vt : BC.Value} {Γt' : LftCtx} {Kt' : Finset BC.LftConstraint}
    {Bt' : List BC.Lifetime} {ot : BC.Lifetime}
    (h : PosOccurrence Γ_b' G' D Γt Kt Bt variance vt Γt' Kt' Bt' ot) :
    ∀ (ρ : Equiv.Perm BC.Lifetime) (Γs Γn : LftCtx)
      (K₀ K₀' W : Finset BC.LftConstraint) (Bs : List BC.Lifetime) (Dd : Finset BC.Lifetime)
      (v : BC.Value),
      v.expandFn s b = vt.substLifetimes ρ →
      Γn.toLftCtx = Γt.toLftCtx.substLifetimes ρ →
      BC.Ctx.Le Γs.toLftCtx Γn.toLftCtx →
      Kt.image (BC.LftConstraint.substLifetimes ρ) = K₀' ∪ W →
      (∀ u ∈ Dd, BC.LftDead Γn.toLftCtx (some u)) →
      (∀ b ∈ Bs, b ∉ BC.LftConstraint.lifetimes K₀ ∧ b ∉ BC.LftConstraint.lifetimes K₀') →
      (∀ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt ∪ vt.allLifetimes, ρ x ∈ Bs → x ∈ Bt) →
      ∃ (π : Equiv.Perm BC.Lifetime) (Γs' Γn' : LftCtx) (W' : Finset BC.LftConstraint)
        (Bs' : List BC.Lifetime),
        (∀ x ∈ Γ_b'.lifetimes ∪ G', π x = ρ x) ∧
        Γn'.toLftCtx = Γt'.toLftCtx.substLifetimes π ∧
        Kt'.image (BC.LftConstraint.substLifetimes π) = K₀' ∪ W' ∧
        PosOccurrence Γ_b G D Γs (K₀ ∪ W) Bs variance v Γs' (K₀ ∪ W') Bs' (π ot) ∧
        BC.Ctx.Le Γs'.toLftCtx Γn'.toLftCtx ∧
        (∀ u ∈ Dd, BC.LftDead Γn'.toLftCtx (some u)) ∧
        (∀ b ∈ Bs', b ∉ BC.LftConstraint.lifetimes K₀ ∧ b ∉ BC.LftConstraint.lifetimes K₀') ∧
        (∀ x ∈ Γt'.live ∪ BC.LftConstraint.lifetimes Kt', π x ∈ Bs' → x ∈ Bt') := by
  induction h with
  | shrBorrowLft he hΓ' hK' hB hv =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he hΓ' hK' hB
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
        at hhead
      obtain ⟨σ, rfl, -⟩ := hhead.shrBorrow_inv
      refine ⟨ρ, Γs, Γn, W, Bs, fun _ _ => rfl, hΓn, hK, ?_, hle, hDd, hBK,
        fun x hx hρx => hBr x (Finset.mem_union_left _ hx) hρx⟩
      exact hpath.posOccurrence (.shrBorrowLft rfl rfl rfl rfl hv)
  | shrBorrow he _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σ, rfl, hσ⟩ := hhead.shrBorrow_inv
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ Γs Γn K₀ K₀' W Bs Dd σ hσ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hpath.posOccurrence (.shrBorrow rfl hocc), hle',
        hDd', hBK', hBr'⟩
  | mutBorrowLft he hΓ' hK' hB hv =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he hΓ' hK' hB
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Option.map_some]
        at hhead
      obtain ⟨σp, σc, rfl, -, -⟩ := hhead.mutBorrow_inv
      refine ⟨ρ, Γs, Γn, W, Bs, fun _ _ => rfl, hΓn, hK, ?_, hle, hDd, hBK,
        fun x hx hρx => hBr x (Finset.mem_union_left _ hx) hρx⟩
      exact hpath.posOccurrence (.mutBorrowLft rfl rfl rfl rfl hv)
  | mutBorrowPromise he _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σp, σc, rfl, hσ, -⟩ := hhead.mutBorrow_inv
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ Γs Γn K₀ K₀' W Bs Dd σp hσ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK',
        hpath.posOccurrence (.mutBorrowPromise rfl hocc), hle', hDd', hBK', hBr'⟩
  | mutBorrowCurrent he _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σp, σc, rfl, -, hσ⟩ := hhead.mutBorrow_inv
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ Γs Γn K₀ K₀' W Bs Dd σc hσ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK',
        hpath.posOccurrence (.mutBorrowCurrent rfl hocc), hle', hDd', hBK', hBr'⟩
  | box he _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σ, rfl, hσ⟩ := hhead.box_inv
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ Γs Γn K₀ K₀' W Bs Dd σ hσ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
      exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hpath.posOccurrence (.box rfl hocc), hle',
        hDd', hBK', hBr'⟩
  | tuple he i hi _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σs, rfl, hσs⟩ := hhead.tuple_inv
      obtain ⟨hi', hσ⟩ := expand_getElem hσs i hi
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ Γs Γn K₀ K₀' W Bs Dd σs[i] hσ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact BC.Values.mem_foldl_allLifetimes (List.getElem_mem hi) hy) hx) hρx)
      exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hpath.posOccurrence (.tuple rfl i hi' hocc),
        hle', hDd', hBK', hBr'⟩
  | adtLft he hΓ' hK' hB i hi hd hκ hv =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he hΓ' hK' hB
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σs, rfl, -⟩ := hhead.adt_inv
      refine ⟨ρ, Γs, Γn, W, Bs, fun _ _ => rfl, hΓn, hK, ?_, hle, hDd, hBK,
        fun x hx hρx => hBr x (Finset.mem_union_left _ hx) hρx⟩
      refine hpath.posOccurrence (.adtLft rfl rfl rfl rfl i (by simpa only [List.length_map] using hi)
        hd ?_ hv)
      simp only [List.getElem_map, hκ, BC.LftVar.map_rename_ofOpt, Option.map_some]
  | adtArg he j hj hd _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σs, rfl, hσs⟩ := hhead.adt_inv
      obtain ⟨hj', hσ⟩ := expand_getElem hσs j hj
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ Γs Γn K₀ K₀' W Bs Dd σs[j] hσ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact Finset.mem_union_right _
              (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hj) hy)) hx) hρx)
      exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hpath.posOccurrence (.adtArg rfl j hj' hd hocc),
        hle', hDd', hBK', hBr'⟩
  | cons he k hk _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σs, rfl, hσs⟩ := hhead.cons_inv
      obtain ⟨hk', hσ⟩ := expand_getElem hσs k hk
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ Γs Γn K₀ K₀' W Bs Dd σs[k] hσ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
          (read_mono (fun y hy => by
            simp only [BC.Value.allLifetimes]
            exact Finset.mem_union_right _
              (BC.Values.mem_foldl_allLifetimes (List.getElem_mem hk) hy)) hx) hρx)
      exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hpath.posOccurrence (.cons rfl k hk' hocc),
        hle', hDd', hBK', hBr'⟩
  | fnPtrParam he k hk hfr hB₁ _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he hB₁
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      rw [hexp, BC.Value.substLifetimes_fnPtr] at hhead
      obtain ⟨σs, σo, hv', hσs, -⟩ := hhead.fnPtr_inv
      obtain ⟨hk', hσ⟩ := expand_getElem hσs k hk
      obtain ⟨ηs, ρ', hηfr, hagb, hbody, hΓi, hlei, hKi, hDdi, hBKi, hBri⟩ :=
        rechoose_open (Γ_b := Γ_b) (G := G)
          (U := v'.allLifetimes)
          ρ hfr
          (fun x hx => BC.Value.allLifetimes_fnPtr_components.2.1 _ (List.getElem_mem hk) x hx)
          hΓn hle hK hDd hBK hBr
      subst hv'
      have hσ' : (σs[k].openBody (ηs.map some)).expandFn s b =
          (σs[k].expandFn s b).openBody (ηs.map some) := by
        rw [BC.Value.openBody, BC.Value.openLft_expand, ← BC.Value.openBody]
      rw [hσ, ← hbody] at hσ'
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ' _ _ K₀ K₀' _ _ Dd _ hσ' hΓi hlei hKi hDdi hBKi hBri
      refine ⟨π, Γs', Γn', W', Bs', fun x hx => (hπ x hx).trans (hagb x hx), hΓn', hK', ?_,
        hle', hDd', hBK', hBr'⟩
      rw [← Finset.union_assoc K₀ W] at hocc
      exact hpath.posOccurrence (.fnPtrParam rfl k hk' (hηfr.mono fun x hx => by
        simp only [Finset.mem_union] at hx ⊢
        tauto) rfl hocc)
  | fnPtrOut he hfr hB₁ _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he hB₁
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      rw [hexp, BC.Value.substLifetimes_fnPtr] at hhead
      obtain ⟨σs, σo, hv', -, hσ⟩ := hhead.fnPtr_inv
      obtain ⟨ηs, ρ', hηfr, hagb, hbody, hΓi, hlei, hKi, hDdi, hBKi, hBri⟩ :=
        rechoose_open (Γ_b := Γ_b) (G := G)
          (U := v'.allLifetimes)
          ρ hfr BC.Value.allLifetimes_fnPtr_components.2.2 hΓn hle hK hDd hBK hBr
      subst hv'
      have hσ' : (σo.openBody (ηs.map some)).expandFn s b =
          (σo.expandFn s b).openBody (ηs.map some) := by
        rw [BC.Value.openBody, BC.Value.openLft_expand, ← BC.Value.openBody]
      rw [hσ, ← hbody] at hσ'
      obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
        ih ρ' _ _ K₀ K₀' _ _ Dd _ hσ' hΓi hlei hKi hDdi hBKi hBri
      refine ⟨π, Γs', Γn', W', Bs', fun x hx => (hπ x hx).trans (hagb x hx), hΓn', hK', ?_,
        hle', hDd', hBK', hBr'⟩
      rw [← Finset.union_assoc K₀ W] at hocc
      exact hpath.posOccurrence (.fnPtrOut rfl (hηfr.mono fun x hx => by
        simp only [Finset.mem_union] at hx ⊢
        tauto) rfl hocc)
  | ifThenElse he hτ _ ih =>
      intro ρ Γs Γn K₀ K₀' W Bs Dd v hexp hΓn hle hK hDd hBK hBr
      subst he
      obtain ⟨v', hpath, hhead⟩ := expand_peel s b v
      simp only [hexp, BC.Value.substLifetimes] at hhead
      obtain ⟨σ₀, σ₁, rfl, hσ₀, hσ₁⟩ := hhead.ite_inv
      rcases hτ with rfl | rfl
      · obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
          ih ρ Γs Γn K₀ K₀' W Bs Dd σ₀ hσ₀ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
            (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
        exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK',
          hpath.posOccurrence (.ifThenElse rfl (.inl rfl) hocc), hle', hDd', hBK', hBr'⟩
      · obtain ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK', hocc, hle', hDd', hBK', hBr'⟩ :=
          ih ρ Γs Γn K₀ K₀' W Bs Dd σ₁ hσ₁ hΓn hle hK hDd hBK (fun x hx hρx => hBr x
            (read_mono (fun y hy => by simp [BC.Value.allLifetimes, hy]) hx) hρx)
        exact ⟨π, Γs', Γn', W', Bs', hπ, hΓn', hK',
          hpath.posOccurrence (.ifThenElse rfl (.inr rfl) hocc), hle', hDd', hBK', hBr'⟩

/-- **`protected` is preserved by `expand`** (RC-5): every live output occurrence of
    `expand(s, b, τ)` is, up to the re-choice of its opened binders, a live output occurrence of
    `τ` (`PosOccurrence.expandBack`), whose `safe` is renamed back (as in
    `Protected.transport`, here with `Γ′ = Γ`). -/
theorem Protected.expandFn {Γ_b Γ : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx}
    (s : BC.SymbolId) (b : Bool) (τ : BC.Value) (h : Protected Γ_b G D Γ τ) :
    Protected Γ_b G D Γ (τ.expandFn s b) := by
  rintro Γt Kt Bt o ⟨hocc, hlive⟩
  obtain ⟨π, Γs, Γtn, W, Bs, hπ, hΓtn, hKt, hsrc, hle, -, hBK, hBr⟩ :=
    hocc.expandBack (Γ_b := Γ_b) (G := G) s b (Equiv.refl _) Γ Γ Γ.constraints Γ.constraints ∅
      [] ∅ τ (by rw [Equiv.coe_refl, BC.Value.substLifetimes_id])
      (BC.LftCtx.substLifetimes_eq_self (Equiv.refl _) fun _ _ => rfl).symm (BC.Ctx.Le.refl _)
      (by
        rw [Finset.union_empty]
        conv_rhs => rw [← Finset.image_id (s := Γ.constraints)]
        exact Finset.image_congr fun c _ => by cases c; rfl)
      (fun _ h => absurd h (Finset.notMem_empty _)) (by simp) (fun _ _ h => absurd h (by simp))
  rw [Finset.union_empty] at hsrc
  have hπ' : ∀ x ∈ Γ_b.lifetimes ∪ G, π x = x := hπ
  have hst : ∀ x, ¬ BC.LftLive Γs.toLftCtx x → BC.LftDead Γtn.toLftCtx (some x) := hle.2
  have hlive_n : BC.LftLive Γtn.toLftCtx (π o) := by
    rw [hΓtn]
    exact (BC.LftLive.substLifetimes_iff π).mpr hlive
  have hlive_s : BC.LftLive Γs.toLftCtx (π o) := by
    by_contra hn
    exact (hst _ hn).not_live hlive_n
  have hB : ∀ b ∈ Bs, (b ∈ BC.LftConstraint.lifetimes (Γ.constraints ∪ W) ∨
      BC.LftLive Γtn.toLftCtx b) → b ∈ Bt.map π ∧ b ∉ BC.LftConstraint.lifetimes Γ.constraints := by
    intro b hb hrel
    refine ⟨?_, (hBK b hb).2⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Γt.live ∪ BC.LftConstraint.lifetimes Kt, π x = b := by
      rcases hrel with hk | hl
      · rcases mem_lifetimes_union hk with hk | hk
        · exact absurd hk (hBK b hb).1
        · have hk' : b ∈ (BC.LftConstraint.lifetimes Kt).image π := by
            rw [← lftConstraint_lifetimes_image, hKt]
            exact lifetimes_mono Finset.subset_union_right hk
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk'
          exact ⟨x, Finset.mem_union_right _ hx, rfl⟩
      · have hl' : b ∈ Γt.live.image π := by
          have : b ∈ Γtn.toLftCtx.live := hl
          rw [hΓtn] at this
          exact this
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl'
        exact ⟨x, Finset.mem_union_left _ hx, rfl⟩
    exact List.mem_map_of_mem (hBr x hx hb)
  have hp : ProtT Γ_b.toLftCtx Γ_b.toLftCtx G G :=
    ⟨fun r hl => ⟨hl, fun hf => ⟨id, hf⟩⟩, fun r _ hk => BC.LftLive.of_killSet hk⟩
  have hs := Safe.transport (Γ := Γ.toLftCtx) (Γ' := Γ.toLftCtx) (h _ _ _ _ ⟨hsrc, hlive_s⟩)
    (BC.Ctx.Le.refl _) hst (fun _ _ hu' => absurd ‹_› hu') hp (AnchorT.refl _) hB (.inr hlive_n)
  have hb : Γ_b.toLftCtx = Γ_b.toLftCtx.substLifetimes π.symm :=
    (BC.LftCtx.substLifetimes_eq_self π.symm fun x hx =>
      (Equiv.symm_apply_eq π).mpr (hπ' x (Finset.mem_union_left _ hx)).symm).symm
  have hΓt : Γt.toLftCtx = Γtn.toLftCtx.substLifetimes π.symm := by
    rw [hΓtn, BC.LftCtx.substLifetimes_symm]
  have hr := hs.rename π.symm Γ_b Γt hb (fun r hr ha => by
    rwa [(Equiv.symm_apply_eq π).mpr (hπ' r (Finset.mem_union_left _
      (by unfold BC.LftCtx.lifetimes; simp [hr]))).symm]) hΓt
  have hG : G.image π.symm = G := by
    rw [Finset.image_congr (g := id) (fun x hx =>
      (Equiv.symm_apply_eq π).mpr (hπ' x (Finset.mem_union_right _ hx)).symm), Finset.image_id]
  have hK : (Γ.constraints ∪ W).image (BC.LftConstraint.substLifetimes π.symm) = Kt := by
    rw [← hKt, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Kt)]
    refine Finset.image_congr (fun c _ => ?_)
    simp [BC.LftConstraint.substLifetimes]
  rw [hG, hK, List.map_map, Equiv.symm_apply_apply] at hr
  simpa [Function.comp_def] using hr

end BorrowCheck.LLBCA

end
