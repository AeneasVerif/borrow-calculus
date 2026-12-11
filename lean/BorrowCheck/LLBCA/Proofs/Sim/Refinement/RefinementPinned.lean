/-
  The self-referential invariants (`hidden_pinned`, `pinned_links`, `frozen_kill_steps`) across
  the checked view refinements of one binding (`doc/Proofs/llbca.typ`, § Environment refinement,
  § Self-referential values).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PathElemCases
public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViews
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Generic transport across the replacement of one binding -/

/-- **The self-referential invariants across the replacement of one binding.** The new value
    `v'` of binding `i` keeps the hidden lists and does not add initial lifetimes; it keeps the
    visible paths, the mutable loans and the folded values (with their hidden lists) of the old
    value `v`; its pinned mutable borrows are those of `v` up to the BC views of their contents;
    and its mutable borrows that are not visible are those of `v`, whose contents keep the
    kill-step typings. -/
theorem Env.selfrefInvariants_update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {v v' : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (hhid : v'.hidden = v.hidden)
    (hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hinit : v'.initLfts ⊆ v.initLfts)
    (hvis : ∀ {P : PathElems}, v.VisibleAlong P → v'.VisibleAlong P)
    (hpmb : ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {c' : Value}, Read v' P (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c') →
      ∃ c, Read v P (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c) ∧
        ∀ τ, HasType D Δ (Env.hctx Γ Ω) ∅ c τ →
          HasType D Δ (Env.hctx Γ Ω) ∅ c' τ)
    (hml : ∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty}, Read v P (.mutLoan vis ℓ α₀ α τ_f τs) →
      ∃ τs', Read v' P (.mutLoan vis ℓ α₀ α τ_f τs'))
    (hmb : ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {c' : Value},
      Read v' P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') →
      (∀ x, b = .named x → ¬ v'.VisibleAlong P) →
      ∃ c, Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) ∧
        ((α = none ∨ ∃ (Q : PathElems) (k : Nat) (S : PathElems) (T : String) (n : Nat)
            (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
            (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
            P = Q ++ .field k :: S ∧ Read v' Q (.adt T n false αs τs υs ηs ζ φ)) →
          HasType D Δ (Env.hctx Γ Ω) ∅ c τ_p →
          HasType D Δ (Env.hctx Γ Ω) ∅ c' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ c τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ c' τ_p))
    (hadt : ∀ {P : PathElems} {T : String} {n : Nat} {αs : Option AdtHeader}
      {τs : List BC.Ty} {cs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool}, Read v P (.adt T n false αs τs cs ηs ζ φ) → ηs ≠ [] →
      ∃ (T' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (cs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        Read v' P (.adt T' n' false αs' τs' cs' ηs ζ' φ'))
    (hadtb : ∀ {Q : PathElems} {k : Nat} {S : PathElems} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {υ : Value} {α₀ : Lifetime},
      Read v' Q (.adt T n false αs τs υs ηs ζ φ) → v'.VisibleAlongUpToFolded Q → α₀ ∉ ηs →
      υs[k]? = some υ → υ.VisibleAlong S →
      ∃ (Q' : PathElems) (k' : Nat) (S' : PathElems) (T' : String) (n' : Nat)
        (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (υs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime) (φ' : Bool)
        (υ' : Value),
        Q ++ .field k :: S = Q' ++ .field k' :: S' ∧
        Read v Q' (.adt T' n' false αs' τs' υs' ηs' ζ' φ') ∧ v.VisibleAlongUpToFolded Q' ∧
          α₀ ∉ ηs' ∧ υs'[k']? = some υ' ∧ υ'.VisibleAlong S')
    (h : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsV1 D Δ Γ Ω) :
    (Ω.update i v').HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Ω.update i v') ∧
      Env.FrozenKillStepsV1 D Δ Γ (Ω.update i v') := by
  obtain ⟨hp, hl, hf⟩ := h
  have hH : (Ω.update i v').hidden = Ω.hidden := Env.hidden_update_eq hget hhid
  have hlook : Ω.lookup i = some v := by
    simp only [Env.lookup, hget, Option.map_some]
  have hlook' : (Ω.update i v').lookup i = some v' := Env.lookup_update_self hlook
  have hbind := Env.bindings_update Ω i v' hget
  have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hget' : (Ω.update i v').bindings[i]? = some (b, v') := by
    rw [hbind]
    simp [hi]
  have hgetne : ∀ {k : Nat}, k ≠ i → (Ω.update i v').bindings[k]? = Ω.bindings[k]? := by
    intro k hk
    rw [hbind, List.getElem?_set_ne (Ne.symm hk)]
  -- reads of the new environment
  have hback : ∀ {π : Path} {s : Value}, EnvRead (Ω.update i v') π s →
      (π.pos = i ∧ Read v' π.projs s) ∨ (π.pos ≠ i ∧ EnvRead Ω π s) := by
    intro π s hr
    cases hr with
    | base hl hrd =>
        by_cases hpos : π.pos = i
        · rw [hpos, hlook'] at hl
          cases hl
          exact .inl ⟨hpos, hrd⟩
        · rw [Env.lookup_update_ne (Ne.symm hpos)] at hl
          exact .inr ⟨hpos, .base hl hrd⟩
  have hfwd : ∀ {π : Path} {r : Value}, EnvRead Ω π r → π.pos ≠ i →
      EnvRead (Ω.update i v') π r := by
    intro π r hr hpos
    cases hr with
    | base hl hrd => exact .base (by rw [Env.lookup_update_ne (Ne.symm hpos)]; exact hl) hrd
  have hold : ∀ {π : Path} {r : Value}, π.pos = i → Read v π.projs r → EnvRead Ω π r := by
    intro π r hpos hrd
    exact .base (by rw [hpos]; exact hlook) hrd
  have hnew : ∀ {π : Path} {r : Value}, π.pos = i → Read v' π.projs r →
      EnvRead (Ω.update i v') π r := by
    intro π r hpos hrd
    exact .base (by rw [hpos]; exact hlook') hrd
  have hvisP : ∀ {π : Path}, Ω.VisiblePath π → (Ω.update i v').VisiblePath π := by
    rintro π ⟨x, u, hu, hvu⟩
    by_cases hpos : π.pos = i
    · rw [hpos, hget] at hu
      cases hu
      exact ⟨x, v', by rw [hpos]; exact hget', hvis hvu⟩
    · exact ⟨x, u, by rw [hgetne hpos]; exact hu, hvu⟩
  have hout : ∀ (π : Path), (Ω.update i v').OutsideCurFrame π ↔ Ω.OutsideCurFrame π := by
    intro π
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
  have hifh : ∀ {π : Path} {α₀ : Lifetime}, Ω.InsideFoldedHidingChain π α₀ →
      (Ω.update i v').InsideFoldedHidingChain π α₀ := by
    rintro π α₀ ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hα⟩
    have hα' : α₀ ∈ ηs ∨ ∃ η ∈ ηs, η ∈ Env.chain (Ω.update i v') α₀ := by
      rwa [Env.chain_congr_perm (fun a => by rw [hH]) hanc]
    rcases Classical.em (π_f.pos = i) with hfi | hfi
    · cases hr with
      | base hl hrd =>
          rw [hfi, hlook] at hl
          cases hl
          have hne : ηs ≠ [] := by
            rcases hα with h | ⟨η, h, -⟩
            · exact List.ne_nil_of_mem h
            · exact List.ne_nil_of_mem h
          obtain ⟨T', n', αs', τs', cs', ζ', φ', hrd'⟩ := hadt hrd hne
          exact ⟨π_f, e, S, T', n', αs', τs', cs', ηs, ζ', φ', hpos, hprojs, hnew hfi hrd', hα'⟩
    · exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hfwd hr hfi, hα'⟩
  have hinfB : ∀ {π : Path} {α₀ : Lifetime}, (Ω.update i v').InsideFoldedNotHiding π α₀ →
      Ω.InsideFoldedNotHiding π α₀ := by
    rintro π α₀ ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, ⟨x, u, hu, hvu⟩, hr, hη,
      hυ, hvυ⟩
    rcases hback hr with ⟨hfi, hrd⟩ | ⟨hne, hr₀⟩
    · rw [hfi, hget'] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨Q', k', S', T', n', αs', τs', υs', ηs', ζ', φ', υ', heq, hrd', hvQ', hη', hυ',
        hvυ'⟩ := hadtb hrd hvu hη hυ hvυ
      exact ⟨⟨π_f.pos, Q'⟩, k', S', T', n', αs', τs', υs', ηs', ζ', φ', υ', hpos,
        hprojs.trans heq, ⟨x, v, by rw [hfi]; exact hget, hvQ'⟩, hold hfi hrd', hη', hυ', hvυ'⟩
    · rw [hgetne hne] at hu
      exact ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, ⟨x, u, hu, hvu⟩, hr₀, hη, hυ,
        hvυ⟩
  have hmlT : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty}, EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs) →
      ∃ τs', EnvRead (Ω.update i v') π (.mutLoan vis ℓ α₀ α τ_f τs') := by
    intro π vis ℓ α₀ α τ_f τs hr
    rcases Classical.em (π.pos = i) with hpi | hpi
    · cases hr with
      | base hl hrd =>
          rw [hpi, hlook] at hl
          cases hl
          obtain ⟨τs', hrd'⟩ := hml hrd
          exact ⟨τs', hnew hpi hrd'⟩
    · exact ⟨τs, hfwd hr hpi⟩
  refine ⟨Env.HiddenPinned.transportProt hp (fun a => by rw [hH])
    (fun p hp => (hanc p).mpr hp) ?_, ?_, ?_⟩
  · intro x u hm
    rw [hbind] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm | he
    · exact ⟨u, hm, fun a ha => .inl ha⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨hb, rfl⟩ := he
      subst hb
      exact ⟨v, List.mem_of_getElem? hget, fun a ha => .inl (hinit ha)⟩
  · intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    simp only [hW]
    have hcases : ∃ c, EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c) ∧
        ∀ τ, HasType D Δ (Env.hctx Γ Ω) ∅ c τ →
          HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ := by
      rcases hback hr with ⟨hpi, hrd⟩ | ⟨-, hr₀⟩
      · obtain ⟨c, hrc, he⟩ := hpmb hrd
        exact ⟨c, hold hpi hrc, he⟩
      · exact ⟨v_c, hr₀, fun _ ht => ht⟩
    obtain ⟨c, hr₀, he⟩ := hcases
    obtain ⟨π_l, vis, α_l, τ_f, τs, hl₀, hs, ht⟩ := hl π_b ℓ α₀ _ τ_p_0 τ_p τ_c c hr₀
    obtain ⟨τs', hl'⟩ := hmlT hl₀
    exact ⟨π_l, vis, α_l, τ_f, τs', hl', hs, he _ ht⟩
  · rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
    simp only [hW]
    have hP : Env.prot Γ (Ω.update i v') = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv (hvisP hv)
    have hcond₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
        (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) := by
      simp only [hH, hP] at hcond
      rcases hcond with hα | ⟨ho, hfr⟩
      · exact .inl hα
      · exact .inr ⟨(hout π_b).mp ho, hfr⟩
    have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀ := fun hi => hfold (hifh hi)
    rcases hback hr with ⟨hpi, hrd⟩ | ⟨-, hr₀⟩
    · have hnvis : ∀ x, b = .named x → ¬ v'.VisibleAlong π_b.projs := by
        intro x hx hv
        subst hx
        exact hnv ⟨x, v', by rw [hpi]; exact hget', hv⟩
      obtain ⟨c, hrc, ht₁, ht₂⟩ := hmb hrd hnvis
      obtain ⟨hn, hs⟩ := hf π_b ℓ α₀ α τ_p_0 τ_p c ⟨hold hpi hrc, hnv₀, hcond₀, hfold₀⟩
      refine ⟨fun hα => ht₁ ?_ (hn (hα.imp_right hinfB)), fun hα => ht₂ hα (hs hα)⟩
      rcases hα with hα | ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, -, hrf, -⟩
      · exact .inl hα
      · rcases hback hrf with ⟨-, hrd'⟩ | ⟨hne, -⟩
        · exact .inr ⟨π_f.projs, k, S, T, n, αs, τs, υs, ηs, ζ, φ, hprojs, hrd'⟩
        · exact absurd (hpos.trans hpi) hne
    · obtain ⟨hn, hs⟩ := hf π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr₀, hnv₀, hcond₀, hfold₀⟩
      exact ⟨fun hα => hn (hα.imp_right hinfB), hs⟩

/-! ### Initial views -/

private theorem Option.Rel.exists_of_some {α β : Type} {R : α → β → Prop} {a : α}
    {b : Option β} (h : Option.Rel R (some a) b) : ∃ y, b = some y ∧ R a y := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem InitialViews.pinnedMutBorrow_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {r c' : Value} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
    (h : InitialViews D Δ Γ r (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c')) :
    ∃ c, r = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c ∧ InitialViews D Δ Γ c c' := by
  unfold InitialViews at h
  split at h
  case h_6 =>
      rename_i heq
      obtain ⟨he, hc⟩ := h
      cases heq
      cases he
      exact ⟨_, rfl, hc⟩
  case h_21 => exact ⟨c', h, InitialViews.refl c'⟩
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14
    | h_15 | h_16 | h_17 | h_18 | h_19 | h_20 => simp_all

theorem InitialViews.mutBorrow_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {r c' : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (h : InitialViews D Δ Γ r (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')) :
    ∃ c, r = .mutBorrow ℓ α₀ α τ_p_0 τ_p c ∧ InitialViews D Δ Γ c c' := by
  unfold InitialViews at h
  split at h
  case h_4 =>
      rename_i heq
      obtain ⟨he, hc⟩ := h
      cases heq
      cases he
      exact ⟨_, rfl, hc⟩
  case h_21 => exact ⟨c', h, InitialViews.refl c'⟩
  case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_14
    | h_15 | h_16 | h_17 | h_18 | h_19 | h_20 => simp_all

theorem InitialViews.mutLoan_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} (h : InitialViews D Δ Γ (.mutLoan vis ℓ α₀ α τ_f τs) s) :
    s = .mutLoan vis ℓ α₀ α τ_f τs := by
  unfold InitialViews at h
  exact h.symm

theorem InitialViews.adt_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : Value} {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {cs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : InitialViews D Δ Γ (.adt T n cons αs τs cs ηs ζ φ) s) :
    ∃ ds, s = .adt T n cons αs τs ds ηs ζ φ ∧ InitialViewsList D Δ Γ cs ds := by
  unfold InitialViews at h
  split at h
  case h_11 =>
      rename_i heq
      obtain ⟨he, hc⟩ := h
      cases heq
      cases he
      exact ⟨_, rfl, hc⟩
  case h_21 => exact ⟨cs, h.symm, InitialViewsList.refl cs⟩
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_12 | h_13 | h_14
    | h_15 | h_16 | h_17 | h_18 | h_19 | h_20 => simp_all

/-- The visible children of related values are related. -/
theorem InitialViews.visibleChildAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w c : Value} {e : PathElem} (h : InitialViews D Δ Γ v w)
    (hc : v.visibleChildAt e = some c) :
    ∃ d, w.visibleChildAt e = some d ∧ InitialViews D Δ Γ c d := by
  unfold InitialViews at h
  split at h
  case h_21 =>
      cases h
      exact ⟨c, hc, InitialViews.refl c⟩
  case h_2 =>
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hc ⊢
          have hr := h.getElem? k
          rw [hc] at hr
          exact Option.Rel.exists_of_some hr
      | _ => simp [Value.visibleChildAt] at hc
  case h_3 =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, h⟩
      | _ => simp [Value.visibleChildAt] at hc
  case h_4 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  case h_8 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  case h_9 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  case h_17 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  case h_11 =>
      obtain ⟨he, hr⟩ := h
      cases he
      rename_i cons _ _ _ _ _ _ _
      cases cons with
      | false => simp [Value.visibleChildAt] at hc
      | true =>
          cases e with
          | field k =>
              simp only [Value.visibleChildAt] at hc ⊢
              have hr' := hr.getElem? k
              rw [hc] at hr'
              exact Option.Rel.exists_of_some hr'
          | _ => simp [Value.visibleChildAt] at hc
  case h_13 =>
      obtain ⟨he, hr⟩ := h
      cases he
      rename_i res _ _ _ _ _ _ _ _ _ _ _
      cases res with
      | false => simp [Value.visibleChildAt] at hc
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
              subst hc
              exact ⟨_, rfl, hr⟩
          | _ => simp [Value.visibleChildAt] at hc
  case h_20 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hc ⊢
          split at hc
          · rename_i hnV
            rw [if_pos hnV]
            have hr' := hr.getElem? k
            rw [hc] at hr'
            exact Option.Rel.exists_of_some hr'
          · cases hc
      | _ => simp [Value.visibleChildAt] at hc
  case h_1 | h_5 | h_6 | h_7 | h_10 | h_12 | h_14 | h_15 | h_16 | h_18 | h_19 =>
      simp [Value.visibleChildAt] at hc

theorem InitialViews.visibleChildAt_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w d : Value} {e : PathElem} (h : InitialViews D Δ Γ v w)
    (hd : w.visibleChildAt e = some d) :
    ∃ c, v.visibleChildAt e = some c ∧ InitialViews D Δ Γ c d := by
  unfold InitialViews at h
  split at h
  case h_21 =>
      cases h
      exact ⟨d, hd, InitialViews.refl d⟩
  case h_2 =>
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hd ⊢
          have hr := h.getElem? k
          rw [hd] at hr
          exact Option.Rel.some_right_tu hr
      | _ => simp [Value.visibleChildAt] at hd
  case h_3 =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd ⊢
          subst hd
          exact ⟨_, rfl, h⟩
      | _ => simp [Value.visibleChildAt] at hd
  case h_4 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd ⊢
          subst hd
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  case h_8 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd ⊢
          subst hd
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  case h_9 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd ⊢
          subst hd
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  case h_17 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd ⊢
          subst hd
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  case h_11 =>
      obtain ⟨he, hr⟩ := h
      cases he
      rename_i cons _ _ _ _ _ _ _
      cases cons with
      | false => simp [Value.visibleChildAt] at hd
      | true =>
          cases e with
          | field k =>
              simp only [Value.visibleChildAt] at hd ⊢
              have hr' := hr.getElem? k
              rw [hd] at hr'
              exact Option.Rel.some_right_tu hr'
          | _ => simp [Value.visibleChildAt] at hd
  case h_13 =>
      obtain ⟨he, hr⟩ := h
      cases he
      rename_i res _ _ _ _ _ _ _ _ _ _ _
      cases res with
      | false => simp [Value.visibleChildAt] at hd
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hd ⊢
              subst hd
              exact ⟨_, rfl, hr⟩
          | _ => simp [Value.visibleChildAt] at hd
  case h_20 =>
      obtain ⟨he, hr⟩ := h
      cases he
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hd ⊢
          split at hd
          · rename_i hnV
            rw [if_pos hnV]
            have hr' := hr.getElem? k
            rw [hd] at hr'
            exact Option.Rel.some_right_tu hr'
          · cases hd
      | _ => simp [Value.visibleChildAt] at hd
  case h_1 | h_5 | h_6 | h_7 | h_10 | h_12 | h_14 | h_15 | h_16 | h_18 | h_19 =>
      simp [Value.visibleChildAt] at hd

/-- The children entered by paths visible up to folded values have the same domain, and are
    related, after an initial-view refinement. -/
theorem InitialViews.upToFoldedChildAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) (e : PathElem) :
    Option.Rel (InitialViews D Δ Γ) (v.upToFoldedChildAt e) (w.upToFoldedChildAt e) := by
  unfold InitialViews at h
  split at h
  case h_2 =>
      cases e with
      | field i => exact h.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_3 =>
      cases e with
      | deref => exact .some h
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_4 =>
      cases e with
      | deref => exact .some h.2
      | var | loan | cycle | bot | field | ifThenElse => exact .none
  case h_8 | h_9 =>
      cases e with
      | loan => exact .some h.2
      | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_11 =>
      cases e with
      | field i => exact h.2.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_13 =>
      obtain ⟨he, hr⟩ := h
      cases he
      rename_i res _ _ _ _ _ _ _ _ _ _ _
      cases res with
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact .none
      | true =>
          cases e with
          | loan => exact .some hr
          | var | deref | cycle | bot | field | ifThenElse => exact .none
  case h_17 =>
      cases e with
      | ifThenElse => exact .some h.2
      | var | deref | loan | cycle | bot | field => exact .none
  case h_20 =>
      cases e with
      | field i => exact h.2.getElem? i
      | var | deref | loan | cycle | bot | ifThenElse => exact .none
  case h_21 =>
      cases h
      cases v.upToFoldedChildAt e with
      | none => exact .none
      | some child => exact .some (InitialViews.refl child)
  all_goals
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => exact .none

theorem InitialViews.visibleAlongUpToFolded_back {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v w : Value} {P : PathElems} (h : InitialViews D Δ Γ v w)
    (hw : w.VisibleAlongUpToFolded P) : v.VisibleAlongUpToFolded P := by
  induction P generalizing v w with
  | nil => exact Value.visibleAlongUpToFolded_nil v
  | cons e P ih =>
      obtain ⟨d, hd, hdP⟩ := Value.visibleAlongUpToFolded_cons.mp hw
      have hr := h.upToFoldedChildAt e
      rw [hd] at hr
      obtain ⟨c, hc, hcd⟩ := Option.Rel.some_right_tu hr
      exact Value.visibleAlongUpToFolded_cons.mpr ⟨c, hc, ih hcd hdP⟩

theorem InitialViews.visibleAlong {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {P : PathElems} (h : InitialViews D Δ Γ v w) (hv : v.VisibleAlong P) :
    w.VisibleAlong P := by
  induction P generalizing v w with
  | nil => exact Value.visibleAlong_nil w
  | cons e P ih =>
      obtain ⟨c, hc, hcP⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨d, hd, hcd⟩ := h.visibleChildAt hc
      exact Value.visibleAlong_cons.mpr ⟨d, hd, ih hcd hcP⟩

theorem InitialViews.visibleAlong_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {P : PathElems} (h : InitialViews D Δ Γ v w) (hw : w.VisibleAlong P) :
    v.VisibleAlong P := by
  induction P generalizing v w with
  | nil => exact Value.visibleAlong_nil v
  | cons e P ih =>
      obtain ⟨d, hd, hdP⟩ := Value.visibleAlong_cons.mp hw
      obtain ⟨c, hc, hcd⟩ := h.visibleChildAt_back hd
      exact Value.visibleAlong_cons.mpr ⟨c, hc, ih hcd hdP⟩

theorem InitialViews.adt_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {r : Value} {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {ds : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : InitialViews D Δ Γ r (.adt T n cons αs τs ds ηs ζ φ)) :
    ∃ cs, r = .adt T n cons αs τs cs ηs ζ φ ∧ InitialViewsList D Δ Γ cs ds := by
  unfold InitialViews at h
  split at h
  case h_11 =>
      rename_i heq
      obtain ⟨he, hc⟩ := h
      cases heq
      cases he
      exact ⟨_, rfl, hc⟩
  case h_21 => exact ⟨ds, h, InitialViewsList.refl ds⟩
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_12 | h_13 | h_14
    | h_15 | h_16 | h_17 | h_18 | h_19 | h_20 => simp_all

/-! ### Current views -/

/-- A step of the current-view spine goes to a visible child. -/
theorem CurrentViewSpine.cons_child {Γ : BC.LftCtx} {v w : Value} {e : PathElem}
    {P : PathElems} (h : CurrentViewSpine Γ v (e :: P) w) :
    ∃ c, v.visibleChildAt e = some c ∧ CurrentViewSpine Γ c P w := by
  cases v with
  | box c =>
      cases e with
      | deref => exact ⟨c, rfl, h⟩
      | _ => cases h
  | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
      cases e with
      | deref => exact ⟨c, rfl, h⟩
      | _ => cases h
  | shrLoan vis ℓ α c =>
      cases e with
      | loan => exact ⟨c, rfl, h⟩
      | _ => cases h
  | fakeMutLoan α c =>
      cases e with
      | loan => exact ⟨c, rfl, h.2⟩
      | _ => cases h
  | tuple vs =>
      cases e with
      | field f =>
          obtain ⟨hf, hs⟩ := h
          exact ⟨vs[f], List.getElem?_eq_getElem hf, hs⟩
      | _ => cases h
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | false => simp [CurrentViewSpine] at h
      | true =>
          cases e with
          | field f =>
              obtain ⟨hf, hs⟩ := h
              exact ⟨vs[f], List.getElem?_eq_getElem hf, hs⟩
          | _ => cases h
  | _ => simp [CurrentViewSpine] at h

/-- A current-view spine is visible. -/
theorem CurrentViewSpine.visibleAlong {Γ : BC.LftCtx} {w : Value} :
    ∀ {P : PathElems} {v : Value}, CurrentViewSpine Γ v P w → v.VisibleAlong P
  | [], v, _ => Value.visibleAlong_nil v
  | _ :: _, _, h => by
      obtain ⟨c, hc, hs⟩ := CurrentViewSpine.cons_child h
      exact Value.visibleAlong_cons.mpr ⟨c, hc, CurrentViewSpine.visibleAlong hs⟩

/-- A current-view spine splits at every prefix. -/
theorem CurrentViewSpine.split {Γ : BC.LftCtx} {w : Value} {S : PathElems} :
    ∀ {R : PathElems} {v : Value}, CurrentViewSpine Γ v (R ++ S) w →
      ∃ x, Read v R x ∧ CurrentViewSpine Γ x S w
  | [], v, h => ⟨v, .base rfl rfl, h⟩
  | _ :: _, _, h => by
      obtain ⟨c, hc, hs⟩ := CurrentViewSpine.cons_child h
      obtain ⟨x, hx, hxs⟩ := CurrentViewSpine.split hs
      exact ⟨x, Read.cons_iff.mpr ⟨c, Value.childAt_of_visibleChildAt hc, hx⟩, hxs⟩

/-- A current-view spine reads its target. -/
theorem CurrentViewSpine.read_target {Γ : BC.LftCtx} {v w : Value} {Pi : PathElems}
    (h : CurrentViewSpine Γ v Pi w) : Read v Pi w := by
  obtain ⟨x, hx, hxs⟩ := CurrentViewSpine.split (S := []) (R := Pi) (by simpa using h)
  have hxw : x = w := hxs
  subst hxw
  exact hx

/-- A write along a current-view spine leaves a spine to the written value. -/
theorem CurrentViewSpine.of_write {Γ : BC.LftCtx} {v v' new w : Value} {Pi : PathElems}
    (hspine : CurrentViewSpine Γ v Pi w) (hwrite : Write v Pi new v') :
    CurrentViewSpine Γ v' Pi new := by
  induction hwrite generalizing w with
  | base hPi hout =>
      subst_vars
      rfl
  | derefBox hv hPi hout hw ih =>
      subst_vars
      exact ih hspine
  | derefMutBorrow hv hPi hout hw ih =>
      subst_vars
      exact ih hspine
  | shrLoan hv hPi hout hw ih =>
      subst_vars
      exact ih hspine
  | fakeMutLoan hv hPi hout hw ih =>
      subst_vars
      exact ⟨hspine.1, ih hspine.2⟩
  | @fieldTuple v₀ new out inner inner' vs i projs Q hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, hs⟩ := hspine
      have heq : vs[i] = inner :=
        Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
      rw [heq] at hs
      refine ⟨by simpa using hi, ?_⟩
      simpa using ih hs
  | @fieldAdt v₀ new out inner inner' T n cons αs τs vs ηs ζ φ i projs Q
      hv hget hPi hout hw ih =>
      subst_vars
      cases cons with
      | false => cases hspine
      | true =>
          obtain ⟨hi, hs⟩ := hspine
          have heq : vs[i] = inner :=
            Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
          rw [heq] at hs
          refine ⟨by simpa using hi, ?_⟩
          simpa using ih hs
  | var hv hPi hout hw ih | cyclicMutBorrow hv hPi hout hw ih
  | pinnedMutBorrow hv hPi hout hw ih | virtualMutLoan hv hPi hout hw ih
  | bot hv hPi hout hw ih | activatedResBorrow hv hPi hout hw ih
  | deadMutBorrow hv hPi hout hw ih | deadShrBorrow hv hPi hout hw ih
  | resLoan hv hPi hout hw ih | activatedResLoan hv hPi hout hw ih
  | cyclicResLoan hv hPi hout hw ih | ifThenElse hv hPi hout hw ih =>
      subst_vars
      cases hspine
  | fieldVariants hv hget hPi hout hw ih =>
      subst_vars
      cases hspine

/-- A shared borrow has no children. -/
theorem Read.shrBorrow_inv {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty}
    {α : Option Lifetime} {S : PathElems} {r : Value}
    (h : Read (.shrBorrow ℓ α₀ τ₀ α τ) S r) : S = [] ∧ r = .shrBorrow ℓ α₀ τ₀ α τ := by
  cases S with
  | nil => exact ⟨rfl, (Read.det h (.base rfl rfl))⟩
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      simp [Value.childAt] at hc

/-- Along a current-view write, a source value read off the spine and without visible
    children, other than the shared borrow, is kept. -/
theorem CurrentViewSpine.read_kept {Γ : BC.LftCtx} {v v' x : Value} {Pi P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hspine : CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v')
    (hr : Read v P x) (hxw : x ≠ .shrBorrow ℓ α₀ τ₀ α τ)
    (hleaf : ∀ e, x.visibleChildAt e = none) : Read v' P x := by
  rcases Classical.em (Pi <+: P) with ⟨S, rfl⟩ | h1
  · obtain ⟨mid, hmid, hrest⟩ := hr.split
    have hm := Read.det hmid hspine.read_target
    subst hm
    exact absurd (Read.shrBorrow_inv hrest).2 hxw
  · rcases Classical.em (P <+: Pi) with ⟨S, rfl⟩ | h2
    · obtain ⟨y, hy, hys⟩ := CurrentViewSpine.split hspine
      have hyx := Read.det hy hr
      subst hyx
      cases S with
      | nil => exact absurd ⟨[], by simp⟩ h1
      | cons e S =>
          obtain ⟨c, hc, -⟩ := CurrentViewSpine.cons_child hys
          rw [hleaf e] at hc
          cases hc
    · exact (Write.read_disjoint_value hwrite ⟨h1, h2⟩).mpr hr

/-- Along a current-view write, a target value without visible children, other than the
    written shared borrow, was already in the source. -/
theorem CurrentViewSpine.read_back_kept {Γ : BC.LftCtx} {v v' x : Value} {Pi P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hspine : CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v')
    (hr : Read v' P x) (hxw : x ≠ .shrBorrow ℓ α₀ τ₀ α τ')
    (hleaf : ∀ e, x.visibleChildAt e = none) : Read v P x := by
  rcases Write.read_cases hwrite hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hPi, hne, old, hold, hw⟩
  · exact hr₀
  · exact absurd (Read.shrBorrow_inv hS).2 hxw
  · subst hPi
    obtain ⟨y, hy, hys⟩ := CurrentViewSpine.split hspine
    have hyo := Read.det hy hold
    subst hyo
    have hxs := CurrentViewSpine.of_write hys hw
    cases S with
    | nil => exact absurd rfl hne
    | cons e S =>
        obtain ⟨c, hc, -⟩ := CurrentViewSpine.cons_child hxs
        rw [hleaf e] at hc
        cases hc

/-! ### Forgettable values along a spine -/

/-- The visible children of a forgettable well-formed value are forgettable in the same
    context: a visible ADT value is a constructor application, with no hidden lifetimes. -/
theorem Forgettable.visibleChild {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v c : Value} {e : PathElem}
    (hf : Forgettable D Δ Γ Α inside v) (hc : v.visibleChildAt e = some c)
    (hwf : ∃ Α' a, v.WellFormed D Δ Γ Α' a) :
    ∃ Α' inside', Forgettable D Δ Γ Α' inside' c := by
  cases v with
  | box d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | box hv hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | mutBorrow hv hsub hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | shrLoan vis ℓ α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | shrLoan hv hallow hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | fakeMutLoan α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | fakeMutLoan hv hallow hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | resLoan res ℓ α₀ α τ_p d vis β₀ β τ_f τs =>
      cases res with
      | false => simp [Value.visibleChildAt] at hc
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              cases hf with
              | resLoan hv hsub hi hbc =>
                  cases hv
                  exact ⟨_, _, hi⟩
              | _ => simp_all
          | _ => simp [Value.visibleChildAt] at hc
  | ifThenElse sym b d τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | ifThenElse hv hi hbc =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | tuple vs =>
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hc
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          cases hf with
          | tuple hv hall =>
              cases hv
              exact ⟨_, _, hall k hk⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | false => simp [Value.visibleChildAt] at hc
      | true =>
          cases e with
          | field k =>
              simp only [Value.visibleChildAt] at hc
              obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              obtain ⟨Α', a, hw⟩ := hwf
              obtain ⟨T_d, -, -, -, -, -, hcons, -⟩ := hw
              obtain ⟨rfl, rfl, -⟩ := hcons rfl
              cases hf with
              | adt hv hd hc' hlenτ hn hlenvs hclause hΓh hfields =>
                  cases hv
                  subst hΓh
                  have hΓ : Γ.extend [] [] = Γ := BC.LftCtx.extend_nil_of_live (by simp)
                  have h := hfields k hk
                  simp only [Option.toList_none, List.flatMap_nil, hΓ] at h
                  exact ⟨_, _, h⟩
              | _ => simp_all
          | _ => simp [Value.visibleChildAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hc
          split at hc
          · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
            cases hf with
            | variants hv hfields _ =>
                cases hv
                exact ⟨_, _, hfields k hk⟩
            | _ => simp_all
          · cases hc
      | _ => simp [Value.visibleChildAt] at hc
  | _ => simp [Value.visibleChildAt] at hc

/-- A mutable borrow on a current-view spine of a forgettable well-formed value has its
    content typed at its promise once its current lifetime is killed
    (Forgettable-MutableBorrow). -/
theorem Forgettable.spine_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γs Γ : BC.LftCtx}
    {w c : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} :
    ∀ {R : PathElems} {v : Value} {Α : BC.LftSet} {inside : Bool},
    Forgettable D Δ Γ Α inside v →
    (∀ {Q : PathElems} {x : Value}, Read v Q x → ∃ Α' a, x.WellFormed D Δ Γ Α' a) →
    CurrentViewSpine Γs v (R ++ S) w → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) →
    BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ c.toBC τ_p
  | [], v, Α, inside, hf, _, _, hr => by
      have hv := Read.det hr (.base rfl rfl)
      subst hv
      cases hf with
      | mutBorrow hv hsub hi =>
          cases hv
          exact hsub
      | _ => simp_all
  | e :: R, v, Α, inside, hf, hwf, hs, hr => by
      obtain ⟨c0, hc0, hs0⟩ := CurrentViewSpine.cons_child hs
      have hch := Value.childAt_of_visibleChildAt hc0
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd
      cases hd
      obtain ⟨Α', inside', hf0⟩ := hf.visibleChild hc0 (hwf (.base rfl rfl))
      exact Forgettable.spine_mutBorrow hf0
        (fun hQ => hwf (Read.cons_iff.mpr ⟨_, hch, hQ⟩)) hs0 hrd

/-! ### The checked view refinements -/

/-- **Initial-view refinement keeps the self-referential invariants**: it changes no path, no
    header and no BC view. -/
theorem Env.selfrefInvariants_initialViews {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γs : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder} {v v' : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (hrel : LLBCA.InitialViews D Δ Γs v v')
    (hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (h : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsV1 D Δ Γ Ω) :
    (Ω.update i v').HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Ω.update i v') ∧
      Env.FrozenKillStepsV1 D Δ Γ (Ω.update i v') := by
  have hty : ∀ {Γ' : BC.LftCtx} {c c' : Value} {τ : BC.Ty}, LLBCA.InitialViews D Δ Γs c c' →
      HasType D Δ Γ' ∅ c τ → HasType D Δ Γ' ∅ c' τ := by
    intro Γ' c c' τ hcc ht
    unfold HasType at ht ⊢
    rw [hcc.toBC_eq]
    exact ht
  refine Env.selfrefInvariants_update hget (LLBCA.InitialViews.hidden_eq hrel) hW hanc
    (fun a ha => by rwa [LLBCA.InitialViews.initLfts_eq hrel] at ha)
    (fun hv => hrel.visibleAlong hv) ?_ ?_ ?_ ?_ ?_ h
  · intro P ℓ α₀ β_c τ_p_0 τ_p τ_c c' hr
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.pinnedMutBorrow_back
    exact ⟨c, hr₀, fun _ => hty hcc⟩
  · intro P vis ℓ α₀ α τ_f τs hr
    obtain ⟨s, hs, hrs⟩ := hrel.read hr
    rw [hrs.mutLoan_fwd] at hs
    exact ⟨τs, hs⟩
  · intro P ℓ α₀ α τ_p_0 τ_p c' hr _
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
    exact ⟨c, hr₀, fun _ => hty hcc, fun _ => hty hcc⟩
  · intro P T n αs τs cs ηs ζ φ hr _
    obtain ⟨s, hs, hrs⟩ := hrel.read hr
    obtain ⟨ds, rfl, -⟩ := hrs.adt_fwd
    exact ⟨T, n, αs, τs, ds, ζ, φ, hs⟩
  · intro Q k S T n αs τs υs ηs ζ φ υ α₀ hr hvQ hη hυ hvυ
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain ⟨cs, rfl, hcs⟩ := hrr.adt_back
    have hk := hcs.getElem? k
    rw [hυ] at hk
    obtain ⟨υ', hυ', hυυ⟩ := Option.Rel.some_right_tu hk
    exact ⟨Q, k, S, T, n, αs, τs, cs, ηs, ζ, φ, υ', rfl, hr₀,
      hrel.visibleAlongUpToFolded_back hvQ, hη, hυ', hυυ.visibleAlong_back hvυ⟩

/-- **Current-view refinement keeps the self-referential invariants.** The write changes the
    current view of one shared borrow along a visible spine: the mutable borrows whose contents
    change are on the spine, hence visible in a named binding, and typed by the forgettability
    of an anonymous one (Forgettable-MutableBorrow). -/
theorem Env.selfrefInvariants_currentViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hD : D.WellFormed) (hget : Ω.bindings[i]? = some (b, v))
    (hspine : CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v')
    (hhid : v'.hidden = v.hidden) (hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hwf' : v'.WellFormed D Δ (Env.hctx Γ Ω) ∅ false)
    (hforget : b = .anon → Forgettable D Δ (Env.hctx Γ Ω) ∅ false v')
    (h : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsV1 D Δ Γ Ω) :
    (Ω.update i v').HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Ω.update i v') ∧
      Env.FrozenKillStepsV1 D Δ Γ (Ω.update i v') := by
  have hspine' := CurrentViewSpine.of_write hspine hwrite
  have hsb := hspine.read_target
  refine Env.selfrefInvariants_update hget hhid hW hanc ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro a ha
    rcases Finset.mem_union.mp (hwrite.initLfts_subset_new ha) with ha | ha
    · exact ha
    · exact Read.initLfts_subset hsb (CurrentViewSpine.visibleAlong hspine) ha
  · intro P hv
    by_cases hext : ∃ e S, P = Pi ++ e :: S
    · obtain ⟨e, S, rfl⟩ := hext
      obtain ⟨-, hvS⟩ := (Read.visibleAlong_append hsb (e :: S)).mp hv
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvS
      simp [Value.visibleChildAt] at hc
    · exact (Write.visibleAlong_iff hwrite P (fun e S he => hext ⟨e, S, he⟩)).mpr hv
  · intro P ℓ' α₀' β_c τ_p_0 τ_p τ_c c' hr
    exact ⟨c', CurrentViewSpine.read_back_kept hspine hwrite hr (fun he => by cases he)
      (fun e => by simp [Value.visibleChildAt]), fun _ ht => ht⟩
  · intro P vis ℓ' α₀' α' τ_f τs hr
    exact ⟨τs, CurrentViewSpine.read_kept hspine hwrite hr (fun he => by cases he)
      (fun e => by simp [Value.visibleChildAt])⟩
  · intro P ℓ' α₀' α' τ_p_0 τ_p c' hr hnvis
    rcases Write.read_cases hwrite hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ |
      ⟨S, hPi, hne, old, hold, hw⟩
    · exact ⟨c', hr₀, fun _ ht => ht, fun _ ht => ht⟩
    · exact absurd (Read.shrBorrow_inv hS).2 (fun he => by cases he)
    · subst hPi
      cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          obtain ⟨c, rfl, -, -⟩ := Write.cons_inv_mutBorrow hw
          refine ⟨c, hold, ?_⟩
          have hvis' : v'.VisibleAlong P :=
            ((Read.visibleAlong_append hr (e :: S)).mp
              (CurrentViewSpine.visibleAlong hspine')).1
          cases b with
          | named x => exact absurd hvis' (hnvis x rfl)
          | anon =>
              have hsub := Forgettable.spine_mutBorrow (hforget rfl)
                (fun hQ => ⟨_, _, hwf'.read_at hQ hD⟩) hspine' hr
              have hle : BC.LftLe (Env.hctx Γ Ω) α' (some α₀') :=
                (hwf'.read_at hr hD).1
              refine ⟨fun hα _ => ?_, fun _ _ => ?_⟩
              · rcases hα with hα | ⟨Q, k, S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrQ⟩
                · subst hα
                  exact hsub
                · exfalso
                  rw [hQ, List.append_assoc] at hspine'
                  obtain ⟨y, hy, hys⟩ := CurrentViewSpine.split hspine'
                  have hyQ := Read.det hy hrQ
                  subst hyQ
                  obtain ⟨c₁, hc₁, -⟩ := CurrentViewSpine.cons_child hys
                  simp [Value.visibleChildAt] at hc₁
              · exact BC.Subtype.mono (BC.Ctx.Le.kill_le hle) hsub
  · intro P T n αs τs cs ηs ζ φ hr _
    exact ⟨T, n, αs, τs, cs, ζ, φ, CurrentViewSpine.read_kept hspine hwrite hr
      (fun he => by cases he) (fun e => by simp [Value.visibleChildAt])⟩
  · intro Q k S T n αs τs υs ηs ζ φ υ α₀ hr hvQ hη hυ hvυ
    have hQ : ∀ e S', Q ≠ Pi ++ e :: S' := by
      rintro e S' rfl
      obtain ⟨m, hm, hmr⟩ := hr.split
      have := Read.det hm hspine'.read_target
      subst this
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmr
      simp [Value.childAt] at hc
    exact ⟨Q, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, CurrentViewSpine.read_back_kept hspine
      hwrite hr (fun he => by cases he) (fun e => by simp [Value.visibleChildAt]),
      (Write.visibleAlongUpToFolded_iff hwrite Q hQ).mp hvQ, hη, hυ, hvυ⟩

/-! ### Cyclic representation -/

/-- A folded value without existential lifetimes hides no lifetime. -/
theorem Value.WellFormed.adt_hidden_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n false αs τs vs ηs ζ φ).WellFormed D Δ Γ Α allowDead)
    (hd : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) : ηs = [] := by
  obtain ⟨T_d', hd', _, _, _, _, _, hnc, _⟩ := h
  obtain rfl := hd.unique hd'
  have hl := (hnc rfl).1
  rw [hex] at hl
  exact List.length_eq_zero_iff.mp hl

/-- The children entered by paths visible up to folded values have the same domain, and are
    related, across a cyclic representation. -/
theorem CyclicRepr.upToFoldedChildAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) (e : PathElem) :
    Option.Rel (CyclicRepr D Δ Γ) (v.upToFoldedChildAt e) (w.upToFoldedChildAt e) := by
  have hc := h.childAt e
  unfold CyclicRepr at h
  split at h
  case h_17 =>
    rename_i res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨⟨rfl, -⟩, -, hcc⟩ := h
    cases res <;> cases e <;> simp [Value.upToFoldedChildAt, hcc]
  all_goals cases e <;> simp_all [Value.upToFoldedChildAt, Value.childAt]

theorem CyclicRepr.visibleAlongUpToFolded_back {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v w : Value} {P : PathElems} (h : CyclicRepr D Δ Γ v w)
    (hw : w.VisibleAlongUpToFolded P) : v.VisibleAlongUpToFolded P := by
  induction P generalizing v w with
  | nil => exact Value.visibleAlongUpToFolded_nil v
  | cons e P ih =>
      obtain ⟨d, hd, hdP⟩ := Value.visibleAlongUpToFolded_cons.mp hw
      have hr := h.upToFoldedChildAt e
      rw [hd] at hr
      obtain ⟨c, hc, hcd⟩ := Option.Rel.some_right_tu hr
      exact Value.visibleAlongUpToFolded_cons.mpr ⟨c, hc, ih hcd hdP⟩

/-- The visible children of related values are related. -/
theorem CyclicRepr.visibleChildAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w c : Value} {e : PathElem} (h : CyclicRepr D Δ Γ v w)
    (hc : v.visibleChildAt e = some c) :
    ∃ d, w.visibleChildAt e = some d ∧ CyclicRepr D Δ Γ c d := by
  cases v with
  | tuple cs =>
      obtain ⟨ds, rfl, hl⟩ := h.invert
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hc ⊢
          exact hl.lookup hc
      | _ => simp [Value.visibleChildAt] at hc
  | mutBorrow ℓ α₀ α τ₀ τ c₀ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  | fakeMutLoan α c₀ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  | shrLoan vis ℓ α c₀ =>
      obtain ⟨vis', d, rfl, -, hr⟩ := h.invert
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  | box c₀ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  | ifThenElse sym b c₀ τ_i_0 τ =>
      obtain ⟨d, τ', rfl, -, hr⟩ := h.invert
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
          subst hc
          exact ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hc
  | resLoan res ℓ a₀ α p c₀ vis b₀ β f ts =>
      obtain ⟨d, ts', rfl, -, hr⟩ := h.invert
      cases res with
      | false => simp [Value.visibleChildAt] at hc
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc ⊢
              subst hc
              exact ⟨_, rfl, hr⟩
          | _ => simp [Value.visibleChildAt] at hc
  | adt T n q αs τs cs ηs ζ φ =>
      obtain ⟨q', αs', ds, ζ', φ', rfl, hq, hl, -⟩ := h.invert
      cases q with
      | false => simp [Value.visibleChildAt] at hc
      | true =>
          have hq' : q' = true := by
            rcases hq with ⟨rfl, -⟩ | ⟨h1, -⟩
            · rfl
            · cases h1
          subst hq'
          cases e with
          | field k =>
              simp only [Value.visibleChildAt] at hc ⊢
              exact hl.lookup hc
          | _ => simp [Value.visibleChildAt] at hc
  | variants T n τs cs V =>
      rcases h.invert with ⟨ds, V', rfl, ⟨F, hF⟩, hl⟩ | ⟨ds, rfl, hl⟩
      · cases e with
        | field k =>
            simp only [Value.visibleChildAt] at hc ⊢
            split at hc
            · rename_i hnV
              obtain ⟨W, hW, hlenW, -⟩ := hF.inv_variants
              obtain ⟨-, -, rfl⟩ := BC.Ty.variants.inj hW
              rw [if_pos (by omega)]
              exact hl.lookup hc
            · cases hc
        | _ => simp [Value.visibleChildAt] at hc
      · cases e with
        | field k =>
            simp only [Value.visibleChildAt] at hc ⊢
            split at hc
            · exact hl.lookup hc
            · cases hc
        | _ => simp [Value.visibleChildAt] at hc
  | _ => simp [Value.visibleChildAt] at hc

theorem CyclicRepr.visibleAlong {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {P : PathElems} (h : CyclicRepr D Δ Γ v w) (hv : v.VisibleAlong P) :
    w.VisibleAlong P := by
  induction P generalizing v w with
  | nil => exact Value.visibleAlong_nil w
  | cons e P ih =>
      obtain ⟨c, hc, hcP⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨d, hd, hcd⟩ := h.visibleChildAt hc
      exact Value.visibleAlong_cons.mpr ⟨d, hd, ih hcd hcP⟩

/-- The actual constructor of a well-formed set of variants has an entry in the set. -/
theorem Value.WellFormed.variants_lt_length {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Bool} {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))}
    (hw : (Value.variants T n τs vs V).WellFormed D Δ Γ Α a) : n < V.length := by
  obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hw
  obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hlenV
  omega

/-- Every set of variants read in a well-formed value has an entry for its actual
    constructor. -/
theorem Value.WellFormed.variants_reads_lt_length {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {a : Bool} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α a) :
    ∀ P T n τs vs V, Read v P (.variants T n τs vs V) → n < V.length := by
  intro P T n τs vs V hr
  exact (hw.read_at hr hD).variants_lt_length

/-- Backwards, a visible child of the target comes from a visible child of the source, or from a
    field of a folded source value. A set of variants of the source whose actual constructor has
    no entry (`hV` excludes it) shows no field, while the constructor application it may become
    does. -/
theorem CyclicRepr.visibleChildAt_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w d : Value} {e : PathElem} (h : CyclicRepr D Δ Γ v w)
    (hV : ∀ T n τs vs V, v = .variants T n τs vs V → n < V.length)
    (hd : w.visibleChildAt e = some d) :
    (∃ c, v.visibleChildAt e = some c ∧ CyclicRepr D Δ Γ c d) ∨
      ∃ (T : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
        (cs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (c : Value) (T_d : BC.TypeDecl),
        v = .adt T n false αs τs cs ηs ζ φ ∧ e = .field k ∧ cs[k]? = some c ∧
          CyclicRepr D Δ Γ c d ∧ D.HasTypeDecl T T_d ∧ T_d.ctorExists n = [] := by
  cases w with
  | tuple ds =>
      obtain ⟨cs, rfl, hl⟩ := h.invert_back
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hd
          obtain ⟨c, hc, hcd⟩ := hl.lookup_back hd
          exact .inl ⟨c, hc, hcd⟩
      | _ => simp [Value.visibleChildAt] at hd
  | mutBorrow ℓ α₀ α τ₀ τ d₀ =>
      obtain ⟨c, rfl, hr⟩ := h.invert_back
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd
          subst hd
          exact .inl ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  | fakeMutLoan α d₀ =>
      obtain ⟨c, rfl, hr⟩ := h.invert_back
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd
          subst hd
          exact .inl ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  | shrLoan vis ℓ α d₀ =>
      obtain ⟨vis₀, c, rfl, -, hr⟩ := h.invert_back
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd
          subst hd
          exact .inl ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  | box d₀ =>
      obtain ⟨c, rfl, hr⟩ := h.invert_back
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd
          subst hd
          exact .inl ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  | ifThenElse sym b d₀ τ_i_0 τ =>
      obtain ⟨c, τ₀, rfl, -, hr⟩ := h.invert_back
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hd
          subst hd
          exact .inl ⟨_, rfl, hr⟩
      | _ => simp [Value.visibleChildAt] at hd
  | resLoan res ℓ a₀ α p d₀ vis b₀ β f ts =>
      obtain ⟨c, ts₀, rfl, -, hr⟩ := h.invert_back
      cases res with
      | false => simp [Value.visibleChildAt] at hd
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hd
              subst hd
              exact .inl ⟨_, rfl, hr⟩
          | _ => simp [Value.visibleChildAt] at hd
  | variants T n τs ds V' =>
      obtain ⟨cs, V, rfl, ⟨F, hF⟩, hl⟩ := h.invert_back
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hd
          split at hd
          · rename_i hnV
            obtain ⟨W, hW, hlenW, -⟩ := hF.inv_variants
            obtain ⟨-, -, rfl⟩ := BC.Ty.variants.inj hW
            obtain ⟨c, hc, hcd⟩ := hl.lookup_back hd
            refine .inl ⟨c, ?_, hcd⟩
            simp only [Value.visibleChildAt]
            rw [if_pos (by omega)]
            exact hc
          · cases hd
      | _ => simp [Value.visibleChildAt] at hd
  | adt T n q' αs τs ds ηs ζ' φ' =>
      rcases h.invert_back with ⟨q, αs₀, cs, ζ, φ, rfl, hq, hl, -⟩ |
        ⟨cs, V, rfl, rfl, rfl, hl, -⟩
      case inr =>
        cases e with
        | field k =>
            simp only [Value.visibleChildAt] at hd
            obtain ⟨c, hc, hcd⟩ := hl.lookup_back hd
            refine .inl ⟨c, ?_, hcd⟩
            simp only [Value.visibleChildAt]
            rw [if_pos (hV _ _ _ _ _ rfl)]
            exact hc
        | _ => simp [Value.visibleChildAt] at hd
      cases q' with
      | false => simp [Value.visibleChildAt] at hd
      | true =>
          cases e with
          | field k =>
              simp only [Value.visibleChildAt] at hd
              obtain ⟨c, hc, hcd⟩ := hl.lookup_back hd
              rcases hq with ⟨rfl, -⟩ | ⟨rfl, -, -, T_d, hT, hex⟩
              · exact .inl ⟨c, by simpa only [Value.visibleChildAt] using hc, hcd⟩
              · exact .inr ⟨T, n, αs₀, τs, cs, ηs, ζ, φ, k, c, T_d, rfl, rfl, hc, hcd, hT, hex⟩
          | _ => simp [Value.visibleChildAt] at hd
  | _ => simp [Value.visibleChildAt] at hd

/-- Backwards, a visible path of the target is visible in the source, or ends below the
    deepest folded source value the target exposes (which hides no lifetime). -/
theorem CyclicRepr.visibleAlong_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    (hD : D.WellFormed) {S : PathElems} :
    ∀ {v w : Value}, CyclicRepr D Δ Γ v w → (∃ Α a, v.WellFormed D Δ Γw Α a) →
      w.VisibleAlong S →
      v.VisibleAlong S ∨
        ∃ (S₁ : PathElems) (k : Nat) (S₂ : PathElems) (T : String) (n : Nat)
          (αs : Option AdtHeader) (τs : List BC.Ty) (cs : List Value)
          (ζ : Option Lifetime) (φ : Bool) (c : Value),
          S = S₁ ++ .field k :: S₂ ∧ Read v S₁ (.adt T n false αs τs cs [] ζ φ) ∧
            cs[k]? = some c ∧ c.VisibleAlong S₂ := by
  induction S with
  | nil => exact fun _ _ _ => .inl (Value.visibleAlong_nil _)
  | cons e S ih =>
      intro v w h hwf hw
      obtain ⟨d, hd, hdS⟩ := Value.visibleAlong_cons.mp hw
      obtain ⟨Α, a, hwv⟩ := hwf
      rcases h.visibleChildAt_back
          (fun _ _ _ _ _ he => (he ▸ hwv).variants_lt_length) hd with ⟨c, hc, hcd⟩ |
        ⟨T, n, αs, τs, cs, ηs, ζ, φ, k, c, T_d, rfl, rfl, hc, hcd, hT, hex⟩
      · have hch := Value.childAt_of_visibleChildAt hc
        have hrc : Read v [e] c := Read.cons_iff.mpr ⟨c, hch, .base rfl rfl⟩
        rcases ih hcd ⟨_, _, hwv.read_at hrc hD⟩ hdS with hv |
          ⟨S₁, k, S₂, T, n, αs, τs, cs, ζ, φ, c₁, rfl, hr₁, hc₁, hv₁⟩
        · exact .inl (Value.visibleAlong_cons.mpr ⟨c, hc, hv⟩)
        · exact .inr ⟨e :: S₁, k, S₂, T, n, αs, τs, cs, ζ, φ, c₁, rfl,
            Read.cons_iff.mpr ⟨c, hch, hr₁⟩, hc₁, hv₁⟩
      · have hηs := hwv.adt_hidden_nil hT hex
        subst hηs
        have hrc : Read (Value.adt T n false αs τs cs [] ζ φ) [.field k] c :=
          Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
        rcases ih hcd ⟨_, _, hwv.read_at hrc hD⟩ hdS with hv |
          ⟨S₁, k₁, S₂, T₁, n₁, αs₁, τs₁, cs₁, ζ₁, φ₁, c₁, rfl, hr₁, hc₁, hv₁⟩
        · exact .inr ⟨[], k, S, T, n, αs, τs, cs, ζ, φ, c, rfl, .base rfl rfl, hc, hv⟩
        · exact .inr ⟨.field k :: S₁, k₁, S₂, T₁, n₁, αs₁, τs₁, cs₁, ζ₁, φ₁, c₁, rfl,
            Read.cons_iff.mpr ⟨c, hc, hr₁⟩, hc₁, hv₁⟩

/-- **Cyclic representation keeps the self-referential invariants**, given the ordinary
    decrease of the BC views (`CyclicRepr.OrdinaryBases`) and the initial lifetimes. -/
theorem Env.selfrefInvariants_cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γs Γw : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {v v' : Value} {allowDead : Bool}
    (hD : D.WellFormed) (hget : Ω.bindings[i]? = some (b, v))
    (hle : BC.Ctx.Le Γs (Env.hctx Γ Ω))
    (hrel : LLBCA.CyclicRepr D Δ Γs v v')
    (hob : CyclicRepr.OrdinaryBases D Δ Γs v v')
    (hwfv : v.WellFormed D Δ Γw ∅ allowDead)
    (hhid : v'.hidden = v.hidden) (hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hinit : v'.initLfts ⊆ v.initLfts)
    (h : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsV1 D Δ Γ Ω) :
    (Ω.update i v').HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Ω.update i v') ∧
      Env.FrozenKillStepsV1 D Δ Γ (Ω.update i v') := by
  have hdec : ∀ {P : PathElems} {c c' : Value}, Read v P c → Read v' P c' →
      LLBCA.CyclicRepr D Δ Γs c c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ c'.toBC c.toBC := by
    intro P c c' hr hr' hcc
    exact (hcc.toBC_subtype (hob.subread hr hr') ((hwfv.read_at hr hD).weak hD)).mono hle
  have hderef : ∀ {x c : Value}, x.childAt .deref = some c → Read x [.deref] c :=
    fun hc => Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩
  refine Env.selfrefInvariants_update hget hhid hW hanc hinit (fun hv => hrel.visibleAlong hv)
    ?_ ?_ ?_ ?_ ?_ h
  · intro P ℓ α₀ β_c τ_p_0 τ_p τ_c c' hr
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.invert_back
    have hsub := hdec (hr₀.append (hderef rfl)) (hr.append (hderef rfl)) hcc
    exact ⟨c, hr₀, fun τ ht => BC.Subtype.trans hsub ht⟩
  · intro P vis ℓ α₀ α τ_f τs hr
    obtain ⟨s, hs, hrs⟩ := hrel.read hr
    obtain ⟨τs', rfl, -⟩ := hrs.invert
    exact ⟨τs', hs⟩
  · intro P ℓ α₀ α τ_p_0 τ_p c' hr _
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.invert_back
    have hsub := hdec (hr₀.append (hderef rfl)) (hr.append (hderef rfl)) hcc
    exact ⟨c, hr₀, fun _ ht => BC.Subtype.trans hsub ht,
      fun _ ht => BC.Subtype.trans (BC.Subtype.mono (BC.Ctx.Le.kill_self _ _) hsub) ht⟩
  · intro P T n αs τs cs ηs ζ φ hr hne
    obtain ⟨s, hs, hrs⟩ := hrel.read hr
    obtain ⟨q', αs', ds, ζ', φ', rfl, hq, -, -⟩ := hrs.invert
    rcases hq with ⟨rfl, rfl⟩ | ⟨-, -, -, T_d, hT, hex⟩
    · exact ⟨T, n, _, τs, ds, ζ', φ', hs⟩
    · exact absurd ((hwfv.read_at hr hD).adt_hidden_nil hT hex) hne
  · intro Q k S T n αs τs υs ηs ζ φ υ α₀ hr hvQ hη hυ hvυ
    have hvQ₀ := hrel.visibleAlongUpToFolded_back hvQ
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain ⟨q, αs₀, cs, ζ₀, φ₀, rfl, hq, hl, -⟩ | ⟨-, -, -, hq', -⟩ := hrr.invert_back
    case inr => cases hq'
    have hq0 : q = false := by
      rcases hq with ⟨hq, -⟩ | ⟨hq, -⟩
      · exact hq.symm
      · exact hq
    subst hq0
    obtain ⟨c, hc, hcυ⟩ := hl.lookup_back hυ
    have hrc : Read (Value.adt T n false αs₀ τs cs ηs ζ₀ φ₀) [.field k] c :=
      Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
    rcases hcυ.visibleAlong_back hD ⟨_, _, hwfv.read_at (hr₀.append hrc) hD⟩ hvυ with hv |
      ⟨S₁, k₁, S₂, T₁, n₁, αs₁, τs₁, cs₁, ζ₁, φ₁, c₁, rfl, hr₁, hc₁, hv₁⟩
    · exact ⟨Q, k, S, T, n, αs₀, τs, cs, ηs, ζ₀, φ₀, c, rfl, hr₀, hvQ₀, hη, hc, hv⟩
    · have h₁ : Read (Value.adt T n false αs₀ τs cs ηs ζ₀ φ₀) (.field k :: S₁)
          (.adt T₁ n₁ false αs₁ τs₁ cs₁ [] ζ₁ φ₁) :=
        Read.cons_iff.mpr ⟨c, hc, hr₁⟩
      have hvc : c.VisibleAlongUpToFolded S₁ :=
        ((hr₁.visibleAlongUpToFolded_append _).mp
          (hcυ.visibleAlongUpToFolded_back hvυ.upToFolded)).1
      refine ⟨Q ++ .field k :: S₁, k₁, S₂, T₁, n₁, αs₁, τs₁, cs₁, [], ζ₁, φ₁, c₁,
        by simp, hr₀.append h₁, ?_, List.not_mem_nil, hc₁, hv₁⟩
      exact (hr₀.visibleAlongUpToFolded_append _).mpr
        ⟨hvQ₀, Value.visibleAlongUpToFolded_cons.mpr ⟨c, by simpa [Value.upToFoldedChildAt] using hc,
          hvc⟩⟩

end BorrowCheck.LLBCA

end
