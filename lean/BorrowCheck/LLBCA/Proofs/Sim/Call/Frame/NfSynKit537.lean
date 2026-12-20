module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProt
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19LiveEntry401
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SynDepthDefs372

@[expose] public section

/-! # The kit of the caller fact `Call.CallerNfSyn_m537` (round m537A)

Proof-only (`reports/bc3-wA-m537.md`, R-COV P1; the loan twins of round m443A's
`Value.MbSynV_m443A` kit, `Call/Frame/MbSynCaller443.lean`, and of m532I's scratch
`Env.NfSynK_m372B.nfSynV_m532I` / `.erase_m532I`): the clause at one binding across a change of the
environment, a change of the stored types and the strict view (the caller's layout restore); no
subject of a lifetime that is not live, kept by the evaluation of the operands; the depth-`1`
clause read at a binding of the frames below the current one and its entry from the callee's
stored `outer_nf_syn`.
-/

namespace BorrowCheck.LLBCA

/-! ### The clause at one binding -/

/-- **A change of the environment** keeping the anchor pairs and keeping hidden the lifetimes
    hidden in `u`, with a smaller gate (`Value.MbSynV_m443A.env`). -/
theorem Value.SynV_m537.env {S : Value → PathElems → Lifetime → Prop} {g g' : Lifetime → Prop}
    {E E' : Env} {u : Value} (h : Value.SynV_m537 S g E u) (hg : ∀ a, g' a → g a)
    (hanc : ∀ p ∈ E.anchors, p ∈ E'.anchors) (hrh : ∀ η ∈ u.hidden, η ∈ E'.hidden) :
    Value.SynV_m537 S g' E' u := by
  intro P a hs hg'
  refine (h P a hs (hg a hg')).imp id fun hi => ?_
  obtain ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη | ⟨η, hη, hc⟩⟩ := hi
  · exact ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inl hη⟩
  · exact ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inr ⟨η, hη,
      Env.mem_chain_of_anchors hanc hc (hrh η (hrQ.hidden_subset η (by simp [Value.hidden, hη])))⟩⟩

/-- **The loan clause across a change of the stored types** (`Value.MbSynV_m443A.of_eraseTypes`). -/
theorem Value.SynV_m537.subjA_eraseTypes {g : Lifetime → Prop} {E : Env} {r w : Value}
    (h : Value.SynV_m537 Value.SubjA_m402A g E r) (he : w.eraseTypes = r.eraseTypes) :
    Value.SynV_m537 Value.SubjA_m402A g E w := by
  intro P a hs hg
  rcases h P a (Value.SubjA_m402A.eraseRel_m402A (.inr he.symm) hs) hg with hns | hi
  · exact .inl fun hsp => hns (Value.foldedSpineAlong_of_eraseTypes_m443A he.symm hsp)
  · refine .inr ?_
    obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := hi
    obtain ⟨s, hs, hss⟩ := Value.rel_read_fwd (Rel := fun v v' => v.eraseTypes = v'.eraseTypes)
      (fun hrel hc' => Value.eraseTypes_childAt hrel.symm hc' |>.imp fun _ h' => ⟨h'.1, h'.2.symm⟩)
      he.symm hrQ
    simp only [Value.eraseTypes] at hss
    obtain ⟨τs', vs, rfl, -, -⟩ := Value.eraseTypes_eq_adt_m227A hss.symm
    exact ⟨Q, e, S, T, n, αs, τs', vs, ηs, ζ, φ, hP, hs, hη⟩

open MbOrigin InvisibleBorrowsAt in
/-- **A node of a strict view, back in the value** (`Value.strictView_mbSpine_m443A` for any node):
    the node is read in the value at a path whose folded spine and hiding folds correspond, as
    itself or as the strict view of a node that is no erased hidden shared loan. -/
theorem Value.strictView_back_m537 {v : Value} {P : PathElems} {n' : Value}
    (h : Read v.strictView P n') :
    ∃ Q n, Read v Q n ∧
      (n' = n ∨ ((∀ ℓ u, n ≠ .shrLoan false ℓ none u) ∧ n' = n.strictView)) ∧
      (v.strictView.FoldedSpineAlong P → v.FoldedSpineAlong Q) ∧
      ∀ b, v.InsideFoldedHidingAlong Q b → v.strictView.InsideFoldedHidingAlong P b := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v P with
  | h n ih =>
      subst hsize
      by_cases hsl : ∃ ℓ' u, v = .shrLoan false ℓ' none u
      · obtain ⟨ℓ', u, rfl⟩ := hsl
        have hu : Read u.strictView P n' := by simpa only [Value.strictView] using h
        obtain ⟨Q, w, hr, hrel, hsp, hH⟩ := ih (sizeOf u) (by simp) hu rfl
        refine ⟨.loan :: Q, w, Read.cons_iff.mpr ⟨u, rfl, hr⟩, hrel, fun hs => ?_, fun b hb => ?_⟩
        · have hs' : u.strictView.FoldedSpineAlong P := by simpa only [Value.strictView] using hs
          exact hsp hs'
        · simp only [Value.strictView]
          rcases (hiding_cons (c := u) rfl).mp hb with ⟨_, _, _, _, _, _, _, _, he, -⟩ | hb
          · cases he
          · exact hH b hb
      · have hv : ∀ ℓ' u, v ≠ .shrLoan false ℓ' none u := fun ℓ' u he => hsl ⟨ℓ', u, he⟩
        obtain ⟨f, hf, hch, -⟩ := Value.strictView_children v hv
        have hfold : ∀ b, FoldedHiding v b → FoldedHiding v.strictView b := by
          rintro b ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hb⟩
          exact ⟨T, n, αs, τs, Values.strictView υs, ηs, ζ, φ, by simp only [Value.strictView], hb⟩
        have hhead : ∀ {e : PathElem} {c : Value}, v.childAt e = some c →
            v.strictView.FoldedSpineAlong [e] → v.FoldedSpineAlong [e] := by
          intro e c hc hs
          obtain ⟨hh, -⟩ := (Value.foldedSpineAlong_single_iff_m443A _ e).mp hs
          refine (Value.foldedSpineAlong_single_iff_m443A v e).mpr ⟨?_, by rw [hc]; rfl⟩
          rw [← Value.pinSpineHead_strictView_m443A v hv]
          exact hh
        cases P with
        | nil =>
            have he := h.det (.base rfl rfl)
            have hnil : ∀ b, ¬ Value.InsideFoldedHidingAlong v [] b := by
              rintro b ⟨Q, e, S, _, _, _, _, _, _, _, _, hP, -⟩
              simp at hP
            exact ⟨[], v, .base rfl rfl, .inr ⟨hv, he⟩, fun _ => trivial,
              fun b hb => absurd hb (hnil b)⟩
        | cons e P =>
            obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
            have hc'' := hc'
            rw [hch e] at hc'
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
            have hlt := Value.sizeOf_childAt hc
            rcases hf c with hfc | hfc
            · rw [hfc] at hr
              obtain ⟨Q, w, hrQ, hrel, hsp, hH⟩ := ih (sizeOf c) hlt hr rfl
              refine ⟨e :: Q, w, Read.cons_iff.mpr ⟨c, hc, hrQ⟩, hrel, fun hs => ?_, fun b hb => ?_⟩
              · obtain ⟨hs1, d, hd, hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
                rw [hc''] at hd
                obtain rfl := Option.some.inj hd
                rw [hfc] at hsd
                exact Value.foldedSpineAlong_cons_iff.mpr ⟨hhead hc hs1, c, hc, hsp hsd⟩
              · rcases (hiding_cons hc).mp hb with hb | hb
                · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
                · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hH b hb))
            · rw [hfc] at hr
              refine ⟨e :: P, n', Read.cons_iff.mpr ⟨c, hc, hr⟩, .inl rfl, fun hs => ?_,
                fun b hb => ?_⟩
              · obtain ⟨hs1, d, hd, hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
                rw [hc''] at hd
                obtain rfl := Option.some.inj hd
                rw [hfc] at hsd
                exact Value.foldedSpineAlong_cons_iff.mpr ⟨hhead hc hs1, c, hc, hsd⟩
              · rcases (hiding_cons hc).mp hb with hb | hb
                · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
                · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hb))

/-- **A subject node of the strict view of a node is a subject node of the node** (the strict view
    rewrites the content only). -/
theorem Value.subjA_of_strictView_m537 {n : Value} {a : Lifetime}
    (hn : ∀ ℓ u, n ≠ .shrLoan false ℓ none u) (h : n.strictView.SubjA_m402A [] a) :
    n.SubjA_m402A [] a := by
  cases n with
  | virtualMutLoan α₀ α v τ_f τs =>
      exact Value.SubjA_m402A.fwd h (Write.virtualMutLoan rfl rfl rfl (.base rfl rfl))
        (List.cons_ne_nil _ _)
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      exact Value.SubjA_m402A.fwd h (Write.resLoan rfl rfl rfl (.base rfl rfl))
        (List.cons_ne_nil _ _)
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
  | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simpa only [Value.strictView] using h
  | tuple | variants | mutBorrow | fakeMutLoan | activatedResLoan | activatedResBorrow | box | adt
  | ifThenElse =>
      exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
  | shrLoan vis ℓ α u =>
      cases vis with
      | true =>
          exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
      | false =>
          cases α with
          | none => exact absurd rfl (hn ℓ u)
          | some α =>
              exact absurd h
                (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
  | bot o τ =>
      cases o with
      | none =>
          exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
      | some u =>
          exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none =>
          exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
      | some u =>
          exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none =>
          exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)
      | some u =>
          exact absurd h (Value.noSubjA_of_m402A (by simp [Value.strictView, Value.isSubjA_m402A]) a)

open InvisibleBorrowsAt in
/-- **The loan clause across the strict view** (`Value.MbSynV_m443A.strictView`). -/
theorem Value.SynV_m537.subjA_strictView {g : Lifetime → Prop} {E : Env} {w : Value}
    (h : Value.SynV_m537 Value.SubjA_m402A g E w) :
    Value.SynV_m537 Value.SubjA_m402A g E w.strictView := by
  intro P a hs hg
  obtain ⟨n', hn', hsn⟩ := hs.split
  obtain ⟨Q, n, hrQ, hrel, hsp, hH⟩ := Value.strictView_back_m537 hn'
  have hsQ : w.SubjA_m402A Q a := by
    refine Value.SubjA_m402A.of_read hrQ ?_
    rcases hrel with rfl | ⟨hn, rfl⟩
    · exact hsn
    · exact Value.subjA_of_strictView_m537 hn hsn
  rcases h Q a hsQ hg with hns | hi
  · exact .inl fun hs => hns (hsp hs)
  · obtain ⟨b, hb, hfb⟩ := Value.insideFoldedHidingChainAlong_iff_m443A.mp hi
    exact .inr (Value.insideFoldedHidingChainAlong_iff_m443A.mpr ⟨b, hb, hH b hfb⟩)

/-! ### No subject of a given lifetime -/

/-- A subject node's lifetime is live in a context its node is valid in. -/
theorem Value.subjA_live_m537 {Ξ : BC.LftCtx} {n : Value} {a : Lifetime}
    (hv : n.AllValidLifetimes Ξ) (hn : n.SubjA_m402A [] a) : BC.LftLive Ξ a := by
  rcases hn with (((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩) |
      (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)) |
      ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, -⟩
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact hv.1
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact hv.1
  · obtain rfl := Read.det hr (.base rfl rfl)
    rcases ha with rfl | rfl
    · exact hv.1
    · exact hv.2.2.1
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact hv.1
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact hv.1
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact hv.1

theorem Value.AvoidsLand_m537.read {a : Lifetime} {v c : Value} {P : PathElems}
    (h : v.AvoidsLand_m537 a) (hr : Read v P c) : c.AvoidsLand_m537 a :=
  fun Q hs => h (P ++ Q) (Value.SubjA_m402A.append hr hs)

theorem Value.AvoidsLand_m537.of_children {a : Lifetime} {v : Value}
    (hhead : ¬ v.SubjA_m402A [] a)
    (hch : ∀ e c, v.childAt e = some c → c.AvoidsLand_m537 a) : v.AvoidsLand_m537 a := by
  intro P hs
  obtain ⟨n, hrn, hn⟩ := hs.split
  cases P with
  | nil =>
      obtain rfl := Read.det hrn (.base rfl rfl)
      exact hhead hn
  | cons e P =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hrn
      exact hch e d hd P (Value.SubjA_m402A.of_read hdr hn)

theorem Value.AvoidsLand_m537.write {a : Lifetime} {v new out : Value} {P : PathElems}
    (h : v.AvoidsLand_m537 a) (hnew : new.AvoidsLand_m537 a) (hw : Write v P new out) :
    out.AvoidsLand_m537 a := by
  intro R hs
  obtain ⟨r, hr, hn⟩ := hs.split
  rcases hw.read_cases hr with ⟨-, hs'⟩ | ⟨S, -, hs'⟩ | ⟨S, -, hne, old, hold, hwo⟩
  · exact h R (Value.SubjA_m402A.of_read hs' hn)
  · exact hnew S (Value.SubjA_m402A.of_read hs' hn)
  · obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := S) (π₁ := [])
      (by rw [List.append_nil]; exact hwo)
    exact h R (Value.SubjA_m402A.of_read hold
      (Value.SubjA_m402A.fwd hn (Write.reverse_tuD hwo hu) hne))

private theorem Value.AvoidsLand_m537.leaf {a : Lifetime} {v : Value}
    (hhead : ¬ v.SubjA_m402A [] a) (hleaf : ∀ e, v.childAt e = none) : v.AvoidsLand_m537 a :=
  Value.AvoidsLand_m537.of_children hhead fun e c hc => by rw [hleaf e] at hc; cases hc

private theorem Value.AvoidsLand_m537.child {a : Lifetime} {v c : Value} {e : PathElem}
    (h : v.AvoidsLand_m537 a) (hc : v.childAt e = some c) : c.AvoidsLand_m537 a :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A copy creates no subject. -/
theorem Copy.avoidsLand_m537 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {v v' : Value} (h : Copy D Δ Γ v v') (hv : v.AvoidsLand_m537 a) : v'.AvoidsLand_m537 a := by
  induction h with
  | var hv₀ hv' _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_
      cases e with
      | var =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .var) rfl)
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | lit _ hv' | literalValue _ hv' | shrBorrow _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      exact Value.AvoidsLand_m537.leaf
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a)
        fun e => by
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | tuple hv₀ hv' hlen _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          have hi' : i < _ := hlen ▸ hi
          exact ih i hi' (hv.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hi'))
      | _ => simp [Value.childAt] at hc
  | adt hv₀ hv' hlen _ _ _ _ _ _ _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          have hi' : i < _ := hlen ▸ hi
          exact ih i hi' (hv.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hi'))
      | _ => simp [Value.childAt] at hc
  | adtVariants hv₀ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          have hi' : i < _ := hlen ▸ hi
          exact ih i hi' (hv.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hi'))
      | _ => simp [Value.childAt] at hc
  | variantsSkip hv₀ _ ih =>
      subst hv₀
      refine ih (Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_)
      cases e with
      | field i => exact hv.child (e := .field i) (by simpa [Value.childAt] using hc)
      | _ => simp [Value.childAt] at hc
  | shrLoan hv₀ _ ih | virtualMutLoanSkip hv₀ _ ih | fakeMutLoanSkip hv₀ _ ih
  | activatedResBorrowSkip hv₀ _ ih | activatedResLoanSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .loan) rfl)
  | botSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .bot) rfl)
  | deadMutBorrowSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .bot) rfl)
  | deadShrBorrowSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .bot) rfl)
  | ifThenElseSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .ifThenElse) rfl)
  | ifThenElse hv₀ hv' _ _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_
      cases e with
      | ifThenElse =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .ifThenElse) rfl)
      | deref | loan | cycle | bot | var | field => simp [Value.childAt] at hc

theorem Env.AvoidsLandB_m537.write {a : Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Ω.AvoidsLandB_m537 a) (hnew : new.AvoidsLand_m537 a) (hw : EnvWrite Ω π new Ω') :
    Ω'.AvoidsLandB_m537 a := by
  intro b hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨b₀, r, out, hr, hout, hwr⟩ := hw.binding_cases
  by_cases hip : i = π.pos
  · subst hip
    rw [hout] at hi
    cases hi
    exact (h _ (List.mem_of_getElem? hr)).write hnew hwr
  · rw [hw.bindings_getElem?_ne hip] at hi
    exact h b (List.mem_of_getElem? hi)

theorem Env.AvoidsLandB_m537.envRead {a : Lifetime} {Ω : Env} {π : Path} {v : Value}
    (h : Ω.AvoidsLandB_m537 a) (hr : EnvRead Ω π v) : v.AvoidsLand_m537 a := by
  cases hr with
  | base hl hrd =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact (h b (List.mem_of_getElem? hb)).read hrd

theorem Env.AvoidsLandB_m537.consAnonList {a : Lifetime} {vs : List Value} {Ω : Env} :
    (Env.consAnonList vs Ω).AvoidsLandB_m537 a ↔
      (∀ v ∈ vs, v.AvoidsLand_m537 a) ∧ Ω.AvoidsLandB_m537 a := by
  simp only [Env.AvoidsLandB_m537, Env.bindings_consAnonList, List.mem_append, List.mem_map]
  constructor
  · intro h
    exact ⟨fun v hv => h _ (.inl ⟨v, hv, rfl⟩), fun b hb => h b (.inr hb)⟩
  · rintro ⟨h₁, h₂⟩ b (⟨v, hv, rfl⟩ | hb)
    · exact h₁ v hv
    · exact h₂ b hb

/-- A valid environment avoids every subject lifetime not live in its context. -/
theorem Env.AvoidsLandB_m537.of_allValid {Ξ : BC.LftCtx} {a : Lifetime} {Ω : Env}
    (h : ∀ b ∈ Ω.bindings, b.2.AllValidLifetimes Ξ) (ha : ¬ BC.LftLive Ξ a) :
    Ω.AvoidsLandB_m537 a := by
  intro b hb P hs
  obtain ⟨n, hr, hn⟩ := hs.split
  exact ha (Value.subjA_live_m537 (Value.AllValidLifetimes.read (h b hb) hr) hn)

theorem EvalOp.avoidsLand_seq_m537 {a : Lifetime} {Ω : Env} {ops : List BC.Operand}
    {vs : List Value} {Ωs : List Env} (henvs : Ωs.length = ops.length + 1) (h0 : Ωs[0] = Ω)
    (hvalues : vs.length = ops.length)
    (ih : ∀ (i : Nat) (hi : i < ops.length),
      (Env.consAnonList (vs.take i).reverse Ωs[i]).AvoidsLandB_m537 a →
        (vs[i]'(by omega)).AvoidsLand_m537 a ∧
          (Env.consAnonList (vs.take i).reverse Ωs[i + 1]).AvoidsLandB_m537 a)
    (hΩ : Ω.AvoidsLandB_m537 a) :
    (∀ j (hj : j < vs.length), vs[j].AvoidsLand_m537 a) ∧
      (Ωs[ops.length]'(by omega)).AvoidsLandB_m537 a := by
  have key : ∀ i (hi : i ≤ ops.length),
      (∀ j (hj : j < i), (vs[j]'(by omega)).AvoidsLand_m537 a) ∧
      (Ωs[i]'(by omega)).AvoidsLandB_m537 a := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by rw [h0]; exact hΩ⟩
    | succ i ihi =>
        intro hi
        obtain ⟨hvs, hΩi⟩ := ihi (by omega)
        have hin : (Env.consAnonList (vs.take i).reverse (Ωs[i]'(by omega))).AvoidsLandB_m537 a := by
          refine Env.AvoidsLandB_m537.consAnonList.mpr ⟨fun v hv => ?_, hΩi⟩
          rw [List.mem_reverse] at hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          rw [List.getElem_take]
          exact hvs j (by simp only [List.length_take] at hj; omega)
        obtain ⟨h1, h2⟩ := ih i (by omega) hin
        refine ⟨fun j hj => ?_, (Env.AvoidsLandB_m537.consAnonList.mp h2).2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hvs j hj
        · exact h1
  exact ⟨fun j hj => (key ops.length le_rfl).1 j (by omega), (key ops.length le_rfl).2⟩

/-- **Operand evaluation creates no subject** (`EvalOp.avoidsInit_m443A`). -/
theorem EvalOp.avoidsLand_m537 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω')
    (hΩ : Ω.AvoidsLandB_m537 a) : v.AvoidsLand_m537 a ∧ Ω'.AvoidsLandB_m537 a := by
  induction h with
  | move _ hp _ _ hw =>
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hΩ.envRead hr, hΩ.write (Value.AvoidsLand_m537.leaf
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a)
        fun e => by
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]) hw⟩
  | copy _ hp hc hΩ' =>
      subst hΩ'
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hc.avoidsLand_m537 (hΩ.envRead hr), hΩ⟩
  | lit _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsLand_m537.leaf
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a)
        fun e => by
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | literalValue _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsLand_m537.leaf
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a)
        fun e => by
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | @tuple Ω₀ _ v₀ Ω₁ ops vs Ωs _ hv henvs h0 hlast hvalues _ ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsLand_seq_m537 henvs h0 hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_,
        by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc
  | cons _ hv henvs h0 _ _ _ _ _ _ _ hvalues _ hlast ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsLand_seq_m537 henvs h0.symm hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsLand_m537.of_children
        (Value.noSubjA_of_m402A (by simp [Value.isSubjA_m402A]) a) fun e c hc => ?_,
        by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc

/-- **The arguments keep a subject lifetime avoided** (`EvalOp.chain_avoidsInit_m443A`). -/
theorem EvalOp.chain_avoidsLand_m537 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {a : Lifetime} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hΩ : Ω.AvoidsLandB_m537 a) :
    ∀ k ≤ ops.length,
      (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).AvoidsLandB_m537 a := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [Env.consAnonList, h0] using hΩ
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      obtain ⟨hv, hΩ'⟩ := EvalOp.avoidsLand_m537 (hchain k (by omega) ops[k]
        (List.getElem?_eq_getElem (by omega))) hprev
      obtain ⟨hheld, hrest⟩ := Env.AvoidsLandB_m537.consAnonList.mp hΩ'
      refine Env.AvoidsLandB_m537.consAnonList.mpr ⟨fun v hm => ?_, hrest⟩
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hv
      · exact hheld v hm

/-! ### The depth-`1` clause: read, entry -/

/-- **The depth-`1` clause read at a binding of the frames below the current one** (m532I's
    `Env.NfSynK_m372B.nfSynV_m532I`). -/
theorem Env.NfSynK_m372B.synV_m537 {G : Finset Lifetime} {Ω : Env}
    (h : Env.NfSynK_m372B G 1 Ω) {x : String} {r : Value}
    (hm : (BC.Binder.named x, r) ∈ Ω.outFrames.bindings) :
    Value.SynV_m537 Value.SubjA_m402A (fun a => a ∉ G ∧ a ∉ Ω.reach G) Ω r := by
  obtain ⟨i, hi, hget⟩ := Call.Env.exists_pos_of_mem_outFrames hm
  intro P a hs hg
  have hs' : (r.LandSubjectAt P a ∧ a ∉ G) ∨
      (r.RbNeAt_m402A P a ∧ a ∉ G ∧ a ∉ Ω.reach G) :=
    hs.imp (fun hl => ⟨hl, hg.1⟩) (fun hrb => ⟨hrb, hg⟩)
  exact h i x r P a (by simpa [Call.Env.outOffset] using hi) hget hs'

/-- **The entry of the caller's frame at depth `1`, for the set `G`** (the loan twin of
    `Env.mbSynK_entry_m443A`): from the callee's stored clause at the frozen set `Γ.live ∪ Γ.frozen`
    (`Γ.freeze`), the target's outer bindings being bindings of the caller's state `E`, the rest
    `Γ.live \ G` the lifetime of no subject of `E` and starting no anchor pair of `E`
    (m532I's `Env.NfSynK_m372B.erase_m532I`). -/
theorem Env.nfSynK_entry_m537 {Γ : BC.LftCtx} {G : Finset Lifetime} {E Ω₁ : Env}
    (hst : Env.NfSynK_m372B (Γ.live ∪ Γ.frozen) 1 Ω₁)
    (hav : ∀ a ∈ Γ.live \ G, E.AvoidsLandB_m537 a)
    (hanc : ∀ p ∈ E.anchors, p.1 ∉ Γ.live \ G)
    (hA : ∀ p ∈ Ω₁.anchors, p ∈ E.anchors)
    (hs : ∀ j, Ω₁.curFrame.bindings.length ≤ j → ∃ k : Nat, Ω₁.bindings[j]? = E.bindings[k]?) :
    Env.NfSynK_m372B G 1 Ω₁ := by
  intro i x root P a hi hb hsj
  rcases hsj with ⟨hl, hg⟩ | ⟨hrb, hg, hgr⟩
  · by_cases haF : a ∈ Γ.live ∪ Γ.frozen
    · exfalso
      have hal : a ∈ Γ.live := (Finset.mem_union.mp haF).elim id fun h => Γ.frozenLive h
      have hi' : Ω₁.curFrame.bindings.length ≤ i := by simpa [Call.Env.outOffset] using hi
      obtain ⟨k, hk⟩ := hs i hi'
      rw [hk] at hb
      exact hav a (Finset.mem_sdiff.mpr ⟨hal, hg⟩) _ (List.mem_of_getElem? hb) P (.inl hl)
    · exact hst i x root P a hi hb (.inl ⟨hl, haF⟩)
  · by_cases haF : a ∈ Γ.live ∪ Γ.frozen
    · exfalso
      have hal : a ∈ Γ.live := (Finset.mem_union.mp haF).elim id fun h => Γ.frozenLive h
      have hi' : Ω₁.curFrame.bindings.length ≤ i := by simpa [Call.Env.outOffset] using hi
      obtain ⟨k, hk⟩ := hs i hi'
      rw [hk] at hb
      exact hav a (Finset.mem_sdiff.mpr ⟨hal, hg⟩) _ (List.mem_of_getElem? hb) P (.inr hrb)
    · have haR : a ∉ Ω₁.reach (Γ.live ∪ Γ.frozen) := by
        intro hreach
        have hreachL : a ∈ Ω₁.reach Γ.live :=
          Env.reach_mono (fun z hz => (Finset.mem_union.mp hz).elim id fun h => Γ.frozenLive h)
            hreach
        have hreachE : a ∈ Ω₁.reach (Γ.live \ (Γ.live \ G)) :=
          Env.reach_sdiff_of_noStart_m401 (fun p hp => hanc p (hA p hp)) hreachL
        exact hgr (Env.reach_mono (fun z hz => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
          by_contra hnG
          exact h2 (Finset.mem_sdiff.mpr ⟨h1, hnG⟩)) hreachE)
      exact hst i x root P a hi hb (.inr ⟨hrb, haF, haR⟩)

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The seventh caller fact at the gate of the CallPtr `End {γ}`** (round m537A; the loan twin of
    `Call.callerFacts_mbSyn_m447A`): at `G = Γ.live`, whose rest `{γ}` is the lifetime of no subject
    of the operand's result and starts no anchor pair (the caller's state is valid, `γ` is fresh). -/
theorem callerFacts_nfSyn_m537 {Γ Ξ' : BC.LftCtx} {γ : Lifetime} {Ω Ω₁ Ωr : Env}
    {op : BC.Operand} {f : String} {τs_v : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hi : Env.SimInvariant D Δ Γ [] Ω) (hγΓ : γ ∉ Γ.live) (hγX : γ ∉ Ω.hidden)
    (heop : EvalOp D Δ (Γ.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hanγ : ∀ p ∈ Ω₁.anchors, p.1 ∉ ({γ} : Finset Lifetime)) :
    ∀ u, CallerFacts D Δ (Γ.freshBelow γ) Ω₁ Ξ' Ωr u →
      Value.SynV_m537 Value.SubjA_m402A (fun a => a ∉ Γ.live ∧ a ∉ Ωr.reach Γ.live) Ωr u := by
  have hlive : Γ.live ⊆ (Γ.freshBelow γ).live := fun _ h => Finset.mem_insert_of_mem h
  have hrest : ∀ {a}, a ∈ (Γ.freshBelow γ).live \ Γ.live → a = γ := fun ha => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_insert.mp h₁ with h | h
    · exact h
    · exact absurd h h₂
  have hav₀ : Ω.AvoidsLandB_m537 γ := by
    refine Env.AvoidsLandB_m537.of_allValid (Ξ := Env.hctx Γ Ω) (fun b hb => ?_) ?_
    · have h := hi.core.wellFormedAndLive.allLive b (by simpa only [Env.consAnonList] using hb)
      simpa only [Env.consAnonList] using h
    · intro hl
      rcases (Env.hctx_live_mem_iff Γ Ω γ).mp hl with h | h
      · exact hγΓ h
      · exact hγX h
  have hav : Ω₁.AvoidsLandB_m537 γ := (EvalOp.avoidsLand_m537 heop hav₀).2
  exact fun u hu => hu.2.2.2.2.2.2.1 Γ.live hlive (fun a ha => by rw [hrest ha]; exact hav)
    (fun p hp ha => hanγ p hp (by rw [hrest ha]; exact Finset.mem_singleton_self γ))

end BorrowCheck.LLBCA.Call

end
