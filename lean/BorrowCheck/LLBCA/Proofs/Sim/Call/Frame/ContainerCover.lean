module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndOrc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCover
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicAnchors
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# The moved content below a typed container, from the cover of the receiving loan

A moving step of the cleanup run (a give-back) writes the content of a dying borrow at the place
of its loan. When the loan lies, in a frame below the current one, below a typed container whose
stored view BC sees, the kill-steps of the mutable borrows of the moved content cannot be read
off the container: a stored BC borrow type `&σ mut (π_p | π_c)` need not satisfy `π_c ≤ π_p`
(`reports/bc3-assess-container-fks.md`, CE-CF1). They come instead from the cover of the loan
that `outer_revealed_covered` gives (`Env.OuterRevealedCoveredAt`): its BC view is forgettable,
hence so is the BC view of the written cover, which is below it (Forgettable-Subtype); the
forgettability is transported back to the value (`transportForgettableBackward`), and
Forgettable-MutableBorrow gives the kill-step of each mutable borrow below it
(`Forgettable.killStep_or_blocked`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

theorem _root_.BorrowCheck.LLBCA.Path.append_empty (π : Path) : π ++ ([] : PathElems) = π := by
  cases π with
  | mk pos projs =>
      change (⟨pos, projs ++ []⟩ : Path) = ⟨pos, projs⟩
      rw [List.append_nil]

/-- `EnvWrite.iterate_outFrames_offset` at a given position of the frames at depth `k`. -/
theorem EnvWrite.iterate_outFrames_at {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (k : Nat) {π' : Path}
    (hp : π'.pos + Env.outOffset k Ω = π.pos) (hq : π'.projs = π.projs) :
    EnvRead (Env.outFrames^[k] Ω) π' old ∧
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' π with
  | zero =>
      obtain ⟨p, P⟩ := π'
      obtain ⟨q, Q⟩ := π
      simp only [Env.outOffset, Nat.add_zero] at hp hq
      subst hp hq
      exact ⟨hr, hw⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      simp only [Env.outOffset] at hp
      have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
      exact ih (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle)
        (show π'.pos + Env.outOffset k Ω.outFrames = π.pos - Ω.curFrame.bindings.length by omega)
        hq

/-- A read crosses no forgettability source, or enters the content of a first one. -/
theorem _root_.BorrowCheck.LLBCA.Read.forgetFree_cover : ∀ {P : PathElems} {v x : Value},
    Read v P x → v.ForgetFreeAlong P ∨ ∃ Q e R z s, P = Q ++ e :: R ∧ Read v Q z ∧
      z.forgetSourceAt e = some s ∧ Read s R x
  | [], _, _, _ => .inl trivial
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.forgetSourceAt e with
      | some s =>
          obtain rfl : s = c :=
            Option.some.inj ((Value.childAt_of_forgetSourceAt hf).symm.trans hc)
          exact .inr ⟨[], e, P, v, s, rfl, .base rfl rfl, hf, hcx⟩
      | none =>
          rcases Read.forgetFree_cover hcx with h' | ⟨Q, e', R, z, s, hP, hQ, hz, hR⟩
          · refine .inl ⟨hf, fun c' hc' => ?_⟩
            obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
            exact h'
          · exact .inr ⟨e :: Q, e', R, z, s, by simp [hP], Read.cons_iff.mpr ⟨c, hc, hQ⟩, hz, hR⟩

/-- A write below a forgettability source keeps the source and writes its content. -/
theorem _root_.BorrowCheck.LLBCA.Write.forgetSourceAt_cons {z z' new s : Value} {e : PathElem}
    {R : PathElems} (h : Write z (e :: R) new z') (hs : z.forgetSourceAt e = some s) :
    ∃ s', z'.forgetSourceAt e = some s' ∧ Write s R new s' := by
  cases h with
  | base hP _ => cases hP
  | virtualMutLoan hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | bot hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      cases res
      · simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
        subst hs
        exact ⟨_, rfl, hinner⟩
      · simp [Value.forgetSourceAt] at hs
  | cyclicResLoan hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | _ => subst_vars; simp_all [Value.forgetSourceAt]

/-- Dead fold anchors pass to the children other than a bottom's content. -/
theorem _root_.BorrowCheck.LLBCA.Value.AnchorsDead.child {Γ : BC.LftCtx} {v c : Value}
    {e : PathElem} (h : v.AnchorsDead Γ) (he : e ≠ .bot) (hc : v.childAt e = some c) :
    c.AnchorsDead Γ := by
  cases v <;> cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc <;>
    first
    | exact absurd rfl he
    | (subst hc; exact h)
    | (simp only [Value.AnchorsDead] at h
       first
       | (obtain ⟨-, h⟩ := h
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsDead.get h _ hk)
       | (obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsDead.get h _ hk))

/-- Dead fold anchors pass along a read entering no bottom. -/
theorem _root_.BorrowCheck.LLBCA.Value.AnchorsDead.read {Γ : BC.LftCtx} :
    ∀ {P : PathElems} {v u : Value}, v.AnchorsDead Γ → PathElem.bot ∉ P → Read v P u →
      u.AnchorsDead Γ
  | [], v, u, h, _, hr => by
      obtain rfl : u = v := Read.det hr (.base rfl rfl)
      exact h
  | e :: P, _, _, h, hP, hr => by
      obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp hr
      simp only [List.mem_cons, not_or] at hP
      exact Value.AnchorsDead.read (h.child (Ne.symm hP.1) hc) hP.2 hcu

/-- A visible path enters no bottom. -/
theorem _root_.BorrowCheck.LLBCA.Value.VisibleAlong.bot_not_mem :
    ∀ {Q : PathElems} {v : Value}, v.VisibleAlong Q → PathElem.bot ∉ Q
  | [], _, _ => List.not_mem_nil
  | e :: Q, v, h => by
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp h
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, Value.VisibleAlong.bot_not_mem hcQ⟩
      subst he
      cases v <;> simp [Value.visibleChildAt] at hc

/-- A read crossing no forgettability source enters no bottom. -/
theorem _root_.BorrowCheck.LLBCA.Value.ForgetFreeAlong.bot_not_mem :
    ∀ {R : PathElems} {v x : Value}, v.ForgetFreeAlong R → Read v R x → PathElem.bot ∉ R
  | [], _, _, _, _ => List.not_mem_nil
  | e :: R, v, x, h, hr => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp hr
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, Value.ForgetFreeAlong.bot_not_mem (h.2 c hc) hcx⟩
      subst he
      have h₁ := h.1
      cases v with
      | bot o τ =>
          cases o <;> simp_all [Value.childAt, Value.forgetSourceAt]
      | _ => simp [Value.childAt] at hc

/-- The first invisible step of a read crossing no forgettability source enters a var payload
    or a typed container. -/
theorem _root_.BorrowCheck.LLBCA.Value.forgetFree_visibleBlocked {y c : Value} {e : PathElem}
    (hc : y.childAt e = some c) (hv : y.visibleChildAt e = none)
    (hf : y.forgetSourceAt e = none) : (∃ name, y = .var name c) ∨ y.IsContentContainer := by
  rcases Value.visibleBlocked_cases hc hv with h | h | ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact .inl h
  · refine .inr ?_
    cases y with
    | adt T n cons =>
        cases cons with
        | false => trivial
        | true => cases e <;> simp_all [Value.childAt, Value.visibleChildAt]
    | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
    | _ => simp [Value.IsTypedContainer] at h
  all_goals cases e <;> simp_all [Value.childAt, Value.forgetSourceAt]

/-- The content of a PMB, a CMB or a folded value is not a bottom's. -/
theorem _root_.BorrowCheck.LLBCA.Value.IsContentContainer.childAt_ne_bot {y c : Value}
    {e : PathElem} (hcc : y.IsContentContainer) (hc : y.childAt e = some c) : e ≠ .bot := by
  rintro rfl
  cases y <;> simp_all [Value.IsContentContainer, Value.childAt]

/-- Proof-only: the facts of a give-back at `π_w` (the loan `v_w` of `Ω₁` it writes into) from
    which `outer_revealed_covered` covers the loan: it is not a mutable borrow, the run's
    `outer_revealed_covered` holds in `Ω₁`, and at an outer named binding the loan is invisible,
    with a hard initial lifetime neither frozen nor hidden, or an escaped cycle entry. -/
def Env.GiveBackCover (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (X : List Lifetime)
    (Ω₁ : Env) (π_w : Path) (v_w : Value) : Prop :=
  (∀ ℓ α₀ α τ_p_0 τ_p w, v_w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Env.OuterRevealedCoveredAt D Δ Ξ X (Ξ.extend X []) Ω₁ ∧
    ∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings → Read root π_w.projs v_w →
      ¬ root.VisibleAlong π_w.projs ∧
        ((∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ X) ∨ v_w.EscapedAt root π_w.projs)

/-- **The clauses below the moving site of a give-back, from the cover of its receiving loan**
    (`reports/bc3-assess-container-fks.md` §Q5). The moving step writes `new` (below `v_w` in
    BC) at the place `π_w` of the loan `v_w` of `Ω₁`, reaching `Ω'`. A tracked mutable borrow of
    the written content, in the frames at depth `k`, has its kill-step at its current lifetime:
    - in an anonymous binding, from its droppability;
    - below a forgettability source above the loan, from the source's local WF;
    - otherwise the loan lies below a typed container at a visible path. For a PMB/CMB/folded
      container, `outer_revealed_covered` (`horc`) gives a cover of the loan with a forgettable
      BC view; the written cover is below it (`Write.subtype_back_le`), hence forgettable
      (Forgettable-Subtype), and so is the cover itself (`transportForgettableBackward`).
    From a forgettable context, `Forgettable.killStep_or_blocked` gives the kill-step, through the
    PMB/CMB contents and the unanchored folds on the way; the killed form follows by
    `HasType.kill_le`, and the live form when the current lifetime is `∅`. -/
private theorem Env.CallerContainerBelow.of_write_core {Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω₁ Ω' : Env} {π_w : Path} {v_w new : Value} (k : Nat) {π' : Path}
    (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ X) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.extend X []) Α new.toBC v_w.toBC)
    (hp : π'.pos + Env.outOffset k Ω₁ = π_w.pos) (hq : π'.projs = π_w.projs) :
    Env.CallerContainerBelow D Δ Ξ.thaw F X (Env.outFrames^[k] Ω') π' := by
  obtain ⟨hwfb, hanon, hancb, Γv, hval⟩ := hf
  have hle : BC.Ctx.Le (Ξ.extend X []) (Ξ.thaw.extend X []) := BC.Ctx.Le.extend_thaw Ξ X
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  intro S ℓ α₀ α τ_p_0 τ_p w _ _ _ _ _ hx _ hout _ _ _ _ _ _ _ _ hfold
  obtain ⟨root, hl, hrd⟩ : ∃ root, (Env.outFrames^[k] Ω₁).lookup π'.pos = some root ∧
      Read root π'.projs v_w := by
    cases hr' with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨root₀, root', hl₀, hwr, hE⟩ : ∃ root₀ root',
      (Env.outFrames^[k] Ω₁).lookup π'.pos = some root₀ ∧ Write root₀ π'.projs new root' ∧
      Env.outFrames^[k] Ω' = (Env.outFrames^[k] Ω₁).update π'.pos root' := by
    cases hw' with
    | base hl₀ hwr hE => exact ⟨_, _, hl₀, hwr, hE⟩
  have h₀ : root₀ = root := Option.some.inj (hl₀.symm.trans hl)
  subst root₀
  obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hl
  change r = root at hrb
  rw [hrb] at hget
  have hget' : (Env.outFrames^[k] Ω').bindings[π'.pos]? = some (b, root') := by
    rw [hE, Env.bindings_update _ _ _ hget, List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp hget).1]
  have hmem' : (b, root') ∈ Ω'.bindings :=
    Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hget')
  have hrr : Read root' (π'.projs ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hx with
    | base hl' hrd' =>
        have h' : (Env.outFrames^[k] Ω').lookup π'.pos = some root' := by
          simp [Env.lookup, hget']
        obtain rfl := Option.some.inj (hl'.symm.trans h')
        exact hrd'
  have hwf' := hwfb _ hmem'
  have hval' := hval _ hmem'
  have hanc' := hancb _ hmem'
  have hlive' : ∀ η ∈ root'.hidden, η ∈ (Ξ.extend X []).live := fun η hη =>
    (BC.LftCtx.extend_nil_live _ _ η).2 (Or.inr (hX η (List.mem_flatMap.mpr ⟨_, hmem', hη⟩)))
  have hvMB := hwf'.read_at hrr hD
  /- From a forgettable node on the path, the kill-step at the current lifetime, or the borrow
     lies below a var payload or an anchored ADT value. -/
  have hfrom : ∀ {A B : PathElems} {t : Value} {Α : BC.LftSet} {inside : Bool},
      A ++ B = π'.projs ++ S → Read root' A t → Forgettable D Δ (Ξ.extend X []) Α inside t →
      Read t B (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      HasType D Δ ((Ξ.extend X []).kill α) ∅ w τ_p ∨
        ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
          π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
          Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          ((∃ name, y = .var name d) ∨
            ∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ) := by
    intro A B t Α inside hAB hA hft hB
    rcases Forgettable.killStep_or_blocked hD hft (hwf'.read_at hA hD)
        (fun η hη => hlive' η (hA.hidden_subset η hη)) (hval'.read hA) hB with
      hk | ⟨Q, e, R', y, d, rfl, hQ, hyd, hdR, hb⟩
    · exact .inl hk
    · exact .inr ⟨A ++ Q, e, R', y, d, by rw [← hAB]; simp, hA.append hQ, hyd, hdR, hb⟩
  have hcore : HasType D Δ ((Ξ.extend X []).kill α) ∅ w τ_p ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
        Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          ∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ)) ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y c : Value),
        π'.projs = Q ++ e :: R ∧ Read root Q y ∧ y.childAt e = some c ∧
        ∃ name, y = .var name c) ∨
      ¬ Env.GiveBackCover D Δ Ξ X Ω₁ π_w v_w := by
    cases b with
    | anon =>
        have h₀ := hfrom (A := []) rfl (.base rfl rfl) (hanon hmem' rfl) hrr
        exact h₀.imp_right Or.inl
    | named x => ?_
    have hcur : (Env.outFrames^[k] Ω₁).curFrame.bindings.length ≤ π'.pos := by
      have h₁ : (Env.outFrames^[k] Ω').curFrame.bindings.length ≤ π'.pos := hout
      rw [hE, Env.curFrame_bindings_length_update] at h₁
      exact h₁
    have hm₁ : (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings :=
      Env.mem_outFrames_of_iterate k (Env.mem_outFrames_of_ge hcur hget)
    rcases Read.forgetFree_cover hrd with hff | ⟨Q₁, e₁, R₁, z, s, hP, hz, hzs, -⟩
    swap
    · -- a forgettability source above the loan
      rw [hP] at hwr
      obtain ⟨z₀, z', hz₀, hwz, hwroot⟩ := Write.split hwr
      obtain rfl : z₀ = z := Read.det hz₀ hz
      obtain ⟨s', hzs', -⟩ := Write.forgetSourceAt_cons hwz hzs
      have hrz' : Read root' Q₁ z' := hwroot.readback
      obtain ⟨Α', inside, hfs⟩ := (hwf'.read_at hrz' hD).forgetSource hzs'
      have hA : Read root' (Q₁ ++ [e₁]) s' :=
        hrz'.append (Read.cons_iff.mpr ⟨s', Value.childAt_of_forgetSourceAt hzs', .base rfl rfl⟩)
      have hAB : (Q₁ ++ [e₁]) ++ (R₁ ++ S) = π'.projs ++ S := by rw [hP]; simp
      obtain ⟨m, hm, hmB⟩ := Read.split (hAB ▸ hrr)
      obtain rfl := Read.det hm hA
      exact (hfrom hAB hA hfs hmB).imp_right Or.inl
    by_cases hgb : Env.GiveBackCover D Δ Ξ X Ω₁ π_w v_w
    swap
    · -- a moving step other than a covered give-back
      exact .inr (.inr (.inr hgb))
    obtain ⟨hn, horc, hob⟩ := hgb
    obtain ⟨hnvis, hdy⟩ := hob x root hm₁ (hq ▸ hrd)
    rcases Read.visibleAlong_cover' hrd with hvis | ⟨Q, e, R0, y, c₀, hP, hQv, hQ, hyc, hyv, hR0⟩
    · exact absurd (hq ▸ hvis) hnvis
    have hffy : y.ForgetFreeAlong (e :: R0) := by
      rw [hP] at hff
      exact hff.right_of_read hQ
    by_cases hcc : y.IsContentContainer
    swap
    · -- the loan lies below a var payload
      exact .inr (.inr (.inl ⟨Q, e, R0, y, c₀, hP, hQ, hyc,
        (Value.forgetFree_visibleBlocked hyc hyv hffy.1).resolve_right hcc⟩))
    -- the loan lies below a PMB/CMB/folded container: its cover
    have hdy' : (∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ X) ∨
        v_w.EscapedAt root (Q ++ e :: R0) := by
      rw [← hP, hq]
      exact hdy
    have hff' : root.ForgetFreeAlong (Q ++ e :: R0) := by rw [← hP]; exact hff
    obtain ⟨R₁, R₂, w₀, hR0eq, hw₀, Α, inside, hbf⟩ :=
      horc x root Q e R0 y c₀ v_w hm₁ hQv hQ hcc hyc hR0 hff' hn hdy'
    have hA0 : Read root (Q ++ e :: R₁) w₀ := hQ.append (Read.cons_iff.mpr ⟨c₀, hyc, hw₀⟩)
    have hPA : π'.projs = (Q ++ e :: R₁) ++ R₂ := by rw [hP, hR0eq]; simp
    rw [hPA] at hwr hrd
    obtain ⟨wa, w₀', hwa, hwt, hwroot⟩ := Write.split hwr
    obtain rfl : wa = w₀ := Read.det hwa hA0
    have hrw' : Read root' (Q ++ e :: R₁) w₀' := hwroot.readback
    obtain ⟨m, hm, hR2⟩ := Read.split hrd
    obtain rfl := Read.det hm hA0
    have hbt : BC.Forgettable D Δ.toBC (Ξ.extend X []) Α true w₀'.toBC := by
      have h' := BC.Forgettable.subtype (Write.subtype_back_le hwt hR2 hsub Α) hbf
      cases inside
      · exact h'.inside_true
      · exact h'
    have he : e ≠ .bot := Value.IsContentContainer.childAt_ne_bot hcc hyc
    have hbot : PathElem.bot ∉ Q ++ e :: R₁ := by
      have hc₀ : c₀.ForgetFreeAlong R₁ := by
        have h₁ := hffy.2 c₀ hyc
        rw [hR0eq] at h₁
        exact h₁.left_of_append
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hQv.bot_not_mem, Ne.symm he, hc₀.bot_not_mem hw₀⟩
    have hwf₀ := hwf'.read_at hrw' hD
    have hHL : w₀'.HiddenLive (Ξ.extend X []) := fun η hη => hlive' η (hrw'.hidden_subset η hη)
    have hAD : w₀'.AnchorsDead (Ξ.extend X []) := hanc'.read hbot hrw'
    have hft := transportForgettableBackward hD hwf₀ (hval'.read hrw') rfl
      hbt.change_alpha_inside hHL hAD
    have hAB : (Q ++ e :: R₁) ++ (R₂ ++ S) = π'.projs ++ S := by rw [hPA]; simp
    obtain ⟨m', hm', hmB⟩ := Read.split (hAB ▸ hrr)
    obtain rfl := Read.det hm' hrw'
    exact (hfrom hAB hrw' hft hmB).imp_right Or.inl
  /- TODO(selfref): Q5/Q6 and MB-Keep (`reports/bc3-assess-container-fks.md` §Q5), the one fact
     the cover route leaves open in the cleanup run, for a tracked mutable borrow
     `MB(ℓ, α₀, α, τ_p₀, τ_p, w)` written by a moving step at a position BC does not see, in a frame
     below the current one: its kill-step at its current lifetime, `kill(Ξ ∪ {X, ∅}, α) ⊢ w : τ_p`,
     when (1) the step is not a give-back into a loan covered by `outer_revealed_covered`
     (`Env.GiveBackCover`: the cyclic conversions MB/PMB/RB-Cyclic, and the kept borrow of
     MB-Keep), or the loan given back into lies below a var payload (outside ORC's containers), and
     no forgettability source lies above the written site;
     or (2) from its forgettable context it lies below a var payload or an anchored ADT value
     (`Forgettable.killStep_or_blocked` stops there: the payload's frozen typing, CE-A1's
     `Γ.kill ζ`); and (3) the live form `Ξ ∪ {X, ∅} ⊢ w : τ_p` for a live current lifetime inside a
     folded value not hiding `α₀` (forgettability gives only the killed form). It cannot come from
     the container's local WF: a stored BC borrow type need not satisfy `π_c ≤ π_p` (CE-CF1). -/
  have hres : ((∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
        Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          ∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ)) ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y c : Value),
        π'.projs = Q ++ e :: R ∧ Read root Q y ∧ y.childAt e = some c ∧
        ∃ name, y = .var name c) ∨
      ¬ Env.GiveBackCover D Δ Ξ X Ω₁ π_w v_w →
      HasType D Δ ((Ξ.extend X []).kill α) ∅ w τ_p) ∧
      (α ≠ none → (Env.outFrames^[k] Ω').InsideFoldedNotHiding (π' ++ S) α₀ →
        HasType D Δ (Ξ.extend X []) ∅ w τ_p) := by
    sorry
  have hk : HasType D Δ ((Ξ.extend X []).kill α) ∅ w τ_p := hcore.elim id hres.1
  refine ⟨fun ha => ?_, fun _ => HasType.mono (hle.kill (some α₀)) (HasType.kill_le hk hvMB.1)⟩
  cases α with
  | none => exact HasType.mono hle hk
  | some a =>
      rcases ha with ha | hi
      · cases ha
      · exact HasType.mono hle (hres.2 (by simp) hi)

/-- **The clauses below the site of a moving step**, in the state it reaches, at depth `k`, for a
    give-back from the cover of its receiving loan (`Env.GiveBackCover`), up to the residual of
    `Env.CallerContainerBelow.of_write_core`. -/
theorem Env.CallerContainerBelow.of_write {Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω₁ Ω' : Env} {π_w : Path} {v_w new : Value} (k : Nat) {π' : Path}
    (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ X) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.extend X []) Α new.toBC v_w.toBC)
    (hp : π'.pos + Env.outOffset k Ω₁ = π_w.pos) (hq : π'.projs = π_w.projs) :
    Env.CallerContainerBelow D Δ Ξ.thaw F X (Env.outFrames^[k] Ω') π' :=
  Env.CallerContainerBelow.of_write_core k hD hf hX hr hw hsub hp hq

end BorrowCheck.LLBCA.Call

end
