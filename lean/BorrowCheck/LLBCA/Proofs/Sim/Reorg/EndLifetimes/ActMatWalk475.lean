module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkCover437
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WrapWalk

/-!
# ActMAT at the walk: the fresh kill-steps and the dead-region protection (round m475B)

`reports/bc3-wB-m475.md`. The walk's facts across one ActMAT (`Env.ActMatStep_m475B`): every
mutable borrow below the written node is the source's one `loan` up, with the same content, at an
invisible, non-revealable position inside no folded value not hiding a lifetime (an activated
reserved loan is above it), whose folded ancestors hiding a lifetime are the source's
(`Value.MatInert_m475B`): its FKS v2 clauses are the source's (`Env.actMat_fksFresh_m475B`); a
borrow crossed by the write keeps its BC view (the write is below an activated node). No
dead-region subject below the written node exists (`Value.ActMatNode_m475B`), so
`Env.ArlDeadRegionProtOn` is kept (`Env.ArlDeadRegionProtOn.of_mat_m475B`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Reads in ActMAT's written node**: the node itself, or one `loan` down a node of the content. -/
theorem Value.mat_read_back_m475B {ℓ : LoanId} {ρ : Option Lifetime} {c : Value} {R : PathElems}
    {y : Value} (hr : Read (.shrLoan true ℓ ρ c) R y) :
    (R = [] ∧ y = .shrLoan true ℓ ρ c) ∨ ∃ R', R = .loan :: R' ∧ Read c R' y := by
  cases R with
  | nil => exact .inl ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e R' =>
      obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact .inr ⟨R', rfl, hdR⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **A mutable borrow across ActMAT's write** (the twin of `EnvWrite.insertSlr_back_m453B`): below
    the written node, the source's borrow one `loan` up; or at a position not strictly below `π`,
    where the source has a mutable borrow with the same signature whose content is the same or, for
    a borrow crossed by `π`, has the node written below it. -/
theorem EnvWrite.insertMat_back_m475B {E E' : Env} {π : Path} {ℓ : LoanId} {ρ : Option Lifetime}
    {c : Value} (hr : EnvRead E π c) (hw : EnvWrite E π (.shrLoan true ℓ ρ c) E')
    {q : Path} {ℓ' : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p' : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w')) :
    (∃ R', q = π ++ (PathElem.loan :: R') ∧
      EnvRead E (π ++ R') (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w')) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
        Write w P₂ (.shrLoan true ℓ ρ c) w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · rcases Value.mat_read_back_m475B hS with ⟨-, he⟩ | ⟨R', rfl, hy⟩
    · cases he
    · refine .inl ⟨R', rfl, ?_⟩
      obtain ⟨p, P⟩ := π
      exact EnvRead.append hr hy
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | bot hv | var hv | derefBox hv | pinnedMutBorrow hv | cyclicMutBorrow hv
          | deadMutBorrow hv | deadShrBorrow hv
          | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | activatedResBorrow hv | resLoan hv
          | activatedResLoan hv | cyclicResLoan hv | ifThenElse hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv =>
              simp_all

/-- Below ActMAT's write, the folded ancestors hiding a lifetime are the source's (none is inside
    the inert content). -/
theorem EnvWrite.insideFoldedHiding_insertMat_m475B {E E' : Env} {π : Path} {ℓ : LoanId}
    {ρ : Option Lifetime} {c : Value} (hin : c.MatInert_m475B) (hr : EnvRead E π c)
    (hw : EnvWrite E π (.shrLoan true ℓ ρ c) E') {R' : PathElems} {β : Lifetime}
    (hi : E.InsideFoldedHiding (π ++ R') β) :
    E'.InsideFoldedHiding (π ++ (PathElem.loan :: R')) β := by
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, -, hra, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
  · have hne : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := fun e S h => by
      have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
      have := congrArg List.length h'
      simp at this
    exact ((hw.insideFoldedHiding_iff π hne).mpr hi).append _
  · have := (hin a' _ hra).2.2 Tau n false αs τs υs ηs ζ φ rfl
    subst this
    simp at hη

private theorem Env.fksHasType_of_toBC_m475B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- A write strictly below an activated node read along a mutable borrow's content keeps the
    borrow content's BC view. -/
theorem Write.toBC_belowAct_m475B {root w w' nt u : Value} {qP Q P₂ : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {τ_s : BC.Ty}
    (hq : Read root qP (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hQ : Q ++ [PathElem.loan] = qP ++ PathElem.deref :: P₂)
    (hW : Write w P₂ nt w') : w'.toBC = w.toBC := by
  refine Write.toBC_invisible_m437A hW fun hv => ?_
  rcases List.eq_nil_or_concat P₂ with rfl | ⟨T, e, rfl⟩
  · have := congrArg List.getLast? hQ
    simp at this
  · simp only [List.concat_eq_append] at hQ hv
    have hQ' : Q ++ [PathElem.loan] = (qP ++ PathElem.deref :: T) ++ [e] := by
      rw [hQ]
      simp
    obtain ⟨rfl, he⟩ := List.append_inj' hQ' rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    have hrT : Read w T u := by
      obtain ⟨m, hm, hmT⟩ := Read.split hrK
      obtain rfl := Read.det hm hq
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hmT
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      exact hdT
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp ((Read.visibleAlong_append hrT _).mp hv).2
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd

/-- **The fresh kill-steps of an ActMAT** (the twin of `Env.FrozenKillStepsHeld2.slrWrite_m453B`
    for the borrows a cascade step does not keep): a borrow below the written node is the source's
    one `loan` up, whose FKS v2 clauses are kept (invisible; not revealable and inside no folded
    value not hiding a lifetime, both below an activated reserved loan; its folded ancestors hiding
    a lifetime kept, `EnvWrite.insideFoldedHiding_insertMat_m475B`; the current frame). Every other
    borrow is kept (a crossed borrow keeps its BC view, `Write.toBC_belowAct_m475B`). -/
theorem Env.actMat_fksFresh_m475B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {ρ : Option Lifetime}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω)
    (hrK : EnvRead Ω ⟨i, Q⟩ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hrK' : EnvRead Ω' ⟨i, Q⟩ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.shrLoan true ℓ ρ c)))
    (hr : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c)
    (hw : EnvWrite Ω ⟨i, Q ++ [.loan]⟩ (.shrLoan true ℓ ρ c) Ω')
    (hin : c.MatInert_m475B) (hi : i < Ω.curFrame.bindings.length)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors) :
    Env.FksFresh D Δ Γ Ω Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun q => by rw [hanc]) hu
  have hM := hf.main
  intro q ℓ' α₀ α τ_p_0 τ_p w hx hnk
  rcases EnvWrite.insertMat_back_m475B hr hw hx with ⟨R', rfl, hx₀⟩ | ⟨-, w₀, hx₀, hw₀⟩
  · have hq : (⟨i, Q ++ [.loan]⟩ : Path) ++ (PathElem.loan :: R') =
        ⟨i, Q ++ .loan :: (.loan :: R')⟩ := by
      change (⟨i, (Q ++ [.loan]) ++ .loan :: R'⟩ : Path) = _
      simp
    have hq₀ : (⟨i, Q ++ [.loan]⟩ : Path) ++ R' = ⟨i, Q ++ .loan :: R'⟩ := by
      change (⟨i, (Q ++ [.loan]) ++ R'⟩ : Path) = _
      simp
    have hbelow' := Env.below_arl_m475B (T := .loan :: R') hrK'
    rw [← hq] at hbelow'
    have hbelow₀ := Env.below_arl_m475B (T := R') hrK
    rw [← hq₀] at hbelow₀
    refine ⟨fun hnv hc hhc => ?_, fun a' ha' hnv ho => ?_⟩
    · have hc₀ := Env.wrapAt_subject (q' := (⟨i, Q ++ [.loan]⟩ : Path) ++ R') hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain ((⟨i, Q ++ [.loan]⟩ : Path) ++ R') α₀ := fun hic =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
          (fun β' hβ => EnvWrite.insideFoldedHiding_insertMat_m475B hin hr hw hβ) hic)
      obtain ⟨h₁, h₂⟩ := hM _ ℓ' α₀ α τ_p_0 τ_p w hx₀ hbelow₀.1 hc₀ hhc₀
      rw [hK]
      refine ⟨fun hlp => h₁ (hlp.imp_right fun hl' => ?_), h₂⟩
      exfalso
      rcases hl' with hi' | hi' | ⟨-, hr' | hr'⟩
      · exact hbelow'.2.1 hi'.visiblePathUpToFolded
      · exact Env.not_insideFoldedNotHidingHeld_zero hi'
      · exact hbelow'.2.2 hr'
      · exact Env.not_revealablePathHeld_zero hr'
    · exfalso
      unfold Env.OutsideCurFrame at ho
      rw [hlen] at ho
      exact absurd hi (Nat.not_lt.mpr ho)
  · exfalso
    apply hnk
    refine ⟨w₀, hx₀, ?_⟩
    rcases hw₀ with rfl | ⟨P₂, hπ, hW⟩
    · rfl
    · obtain ⟨hl, hrd⟩ := hrK
      obtain ⟨hlq, hrq⟩ := hx₀
      have hpos : q.pos = i := (congrArg Path.pos hπ).symm
      change Ω.lookup q.pos = some _ at hlq
      rw [hpos] at hlq
      change Ω.lookup i = some _ at hl
      obtain rfl := Option.some.inj (hlq.symm.trans hl)
      have hp := congrArg Path.projs hπ
      simp only [Path.append_projs] at hp
      exact Write.toBC_belowAct_m475B hrq hrd rfl hp hW

/-- **`Env.ArlDeadRegionProtOn` across an ActMAT** (`Env.ArlDeadRegionProtOn.of_write` with the
    pin-childless clause replaced by: no subject of the target extends the written position, which
    the step's node clause and inert content give, `Value.ActMatNode_m475B`). -/
theorem Env.ArlDeadRegionProtOn.of_mat_m475B {S : String → Prop} {K : BC.LftCtx}
    {Ω : Env} {i : Nat} {root out : Value} {Q : PathElems} {u c : Value} {ℓ : LoanId}
    {ρ : Option Lifetime} (h : Env.ArlDeadRegionProtOn S K Ω)
    (hl : Ω.lookup i = some root) (hvQ : root.VisibleAlong Q) (hrK : Read root Q u)
    (hnode : Value.ActMatNode_m475B u c) (hin : c.MatInert_m475B)
    (hro : Read root (Q ++ [.loan]) c) (hwr : Write root (Q ++ [.loan]) (.shrLoan true ℓ ρ c) out)
    (hwK : Write root Q (u.actSet (.shrLoan true ℓ ρ c)) out)
    (hK : Env.hctx K (Ω.update i out) = Env.hctx K Ω) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hP : Env.prot K (Ω.update i out) = Env.prot K Ω) :
    Env.ArlDeadRegionProtOn S K (Ω.update i out) := by
  obtain ⟨a₀, τ_p₀, τ_c₀, β₀, τ_f₀, rfl, hnoS⟩ := hnode
  simp only [Value.actSet] at hwK
  intro j x root' Q' R a τ_p₁ τ_c₁ β τ_f c' ℓ' α₀ α τ_p_0 τ_p w b τ'_p τ'_c hj hget hSx hvis hrK'
    hrM hpa hst hb hh
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω i out
  rw [hlen] at hj
  have hbind := Env.bindings_update Ω i out hget₀
  rw [hbind] at hget
  by_cases hpos : j = i
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hcR : Read out Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c') →
        Read out (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ' α₀ (some α) τ_p_0 τ_p w) → False := by
      intro h1 hrM'
      cases Read.det h1 hwK.readback
      have hrc : Read c R (.mutBorrow ℓ' α₀ (some α) τ_p_0 τ_p w) := by
        obtain ⟨m, hm, hmR⟩ := Read.split hrM'
        obtain rfl := Read.det hm hwK.readback
        obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hmR
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        obtain ⟨d₂, hd₂, hd₂R⟩ := Read.cons_iff.mp hdR
        simp only [Value.childAt, Option.some.injEq] at hd₂
        subst hd₂
        exact hd₂R
      exact hnoS R ℓ' α₀ α τ_p_0 τ_p w b τ'_p τ'_c hrc hst
    have hS : ∀ U, Q' ++ .loan :: .loan :: R ≠ (Q ++ [.loan]) ++ U := by
      intro U hU
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hU
      rcases List.append_eq_append_iff.mp hU.symm with ⟨a'', rfl, hrest⟩ | ⟨c'', hQ, hrest⟩
      · cases a'' with
        | nil =>
            simp only [List.append_nil] at hrK' hrM
            exact hcR hrK' hrM
        | cons e a₂ =>
            simp only [List.cons_append, List.cons.injEq] at hrest
            obtain ⟨rfl, -⟩ := hrest
            obtain ⟨m, hm, hma⟩ := Read.split hrK'
            obtain rfl := Read.det hm hwK.readback
            obtain ⟨d, hd, hda⟩ := Read.cons_iff.mp hma
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            rcases Value.mat_read_back_m475B hda with ⟨-, he⟩ | ⟨R', -, hy⟩
            · cases he
            · exact (hin R' _ hy).1 a τ_p₁ τ_c₁ β τ_f c' rfl
      · cases c'' with
        | nil =>
            simp only [List.append_nil] at hQ
            subst hQ
            exact hcR hrK' hrM
        | cons e c₂ =>
            subst hQ
            obtain ⟨old, new, hold, hwo, hwnew⟩ := Write.split hwK
            obtain rfl := Read.det hwnew.readback hrK'
            obtain ⟨u₀, rfl⟩ := Write.cons_inv_activatedResLoan hwo
            obtain ⟨d, hd, -⟩ :=
              Value.visibleAlong_cons.mp ((Read.visibleAlong_append hold _).mp hvQ).2
            simp [Value.visibleChildAt] at hd
    have hQ : ∀ U, Q' ≠ (Q ++ [.loan]) ++ U := fun U hU =>
      hS (U ++ .loan :: .loan :: R) (by rw [hU, List.append_assoc])
    obtain ⟨rK, hrK₀, hrelK⟩ := hwr.read_back_nonext hro hQ hrK'
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
      rcases hrelK with rfl | ⟨T, hT, hwT, -⟩
      · exact ⟨c', rfl⟩
      · cases T with
        | nil => exact absurd (by simpa using hT.symm) (hQ [])
        | cons e T => exact Write.cons_inv_activatedResLoan hwT
    subst hc₀
    obtain ⟨rM, hrM₀, hrelM⟩ := hwr.read_back_nonext hro hS hrM
    obtain ⟨w₀, rfl, -⟩ := Value.WrapRel.mutBorrow_back
      (show Value.WrapRel (.shrLoan true ℓ ρ c) c rM (.mutBorrow ℓ' α₀ (some α) τ_p_0 τ_p w) from
        hrelM.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) (fun _ _ _ _ _ _ he => by cases he)
      rfl
    exact h _ x r₀ Q' R a τ_p₁ τ_c₁ β τ_f c₀ ℓ' α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hj hget₀ hSx
      ((hwr.visibleAlong_nonext hQ).mp hvis) hrK₀ hrM₀ (hwr.pinAlong_back hpa hS) hst hb hh
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h j x root' Q' R a τ_p₁ τ_c₁ β τ_f c' ℓ' α₀ α τ_p_0 τ_p w b τ'_p τ'_c hj hget hSx hvis hrK'
      hrM hpa hst hb hh

end BorrowCheck.LLBCA

end
