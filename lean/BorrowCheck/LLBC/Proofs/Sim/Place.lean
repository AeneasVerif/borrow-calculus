module

public import BorrowCheck.LLBC.Proofs.Sim.Paths
public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

def Capa.toLLBC : Capa → LLBC.Capa
  | .mut => .mut
  | .immut | .deref _ => .immut
  | .noShrDeref => .noShrDeref

private theorem path_append_def (π : LLBC.Path) (Pi : LLBC.PathElems) :
    π ++ Pi = ⟨π.pos, π.projs ++ Pi⟩ := rfl

@[simp] theorem _root_.BorrowCheck.LLBC.Path.append_nil (π : LLBC.Path) :
    π ++ ([] : LLBC.PathElems) = π := by
  simp only [path_append_def, List.append_nil]

theorem Read.pathToLLBC_append {v w : Value} {P : PathElems} (h : Read v P w)
    (Q : PathElems) :
    v.pathToLLBC (P ++ Q) =
      (v.pathToLLBC P).bind (fun Pi => (w.pathToLLBC Q).map (Pi ++ ·)) := by
  induction h with
  | base hP hw =>
      subst hP
      subst hw
      simp [Value.pathToLLBC]
  | var hv hP hr ih =>
      subst hv
      subst hP
      simpa only [List.cons_append, Value.pathToLLBC] using ih
  | derefBox hv hP hr ih =>
      subst hv
      subst hP
      simp [Value.pathToLLBC, ih, Option.bind_map, Option.map_bind, Function.comp_def]
  | derefMutBorrow hv hP hr ih =>
      subst hv
      subst hP
      simp [Value.pathToLLBC, ih, Option.bind_map, Option.map_bind, Function.comp_def]
  | deadMutBorrow hv hP hr ih =>
      subst hv
      subst hP
      simpa only [List.cons_append, Value.pathToLLBC] using ih
  | deadShrBorrow hv hP hr ih =>
      subst hv
      subst hP
      simpa only [List.cons_append, Value.pathToLLBC] using ih
  | cyclicMutBorrow hv hP hr ih =>
      subst hv
      subst hP
      simp [Value.pathToLLBC, ih, Option.bind_map, Option.map_bind, Function.comp_def]
  | virtualMutLoan hv hP hr ih =>
      subst hv
      subst hP
      simpa only [List.cons_append, Value.pathToLLBC] using ih
  | fakeMutLoan hv hP hr ih =>
      subst hv
      subst hP
      simpa only [List.cons_append, Value.pathToLLBC] using ih
  | bot hv hP hr ih =>
      subst hv
      subst hP
      simpa only [List.cons_append, Value.pathToLLBC] using ih
  | shrLoan hv hP hr ih =>
      subst hv
      subst hP
      simp [Value.pathToLLBC, ih, Option.bind_map, Option.map_bind, Function.comp_def]
  | fieldTuple hv hget hP hr ih =>
      subst hv
      subst hP
      simp [Value.pathToLLBC, hget, ih, Option.bind_map, Option.map_bind, Function.comp_def]
  | fieldAdt hv hget hP hr ih =>
      subst hv
      subst hP
      simp [Value.pathToLLBC, hget, ih, Option.bind_map, Option.map_bind, Function.comp_def]

theorem EnvRead.pathToLLBC_append {Ω : Env} {π : Path} {v : Value}
    {π_l : LLBC.Path} {Q : PathElems} {Qi : LLBC.PathElems}
    (hr : EnvRead Ω π v) (hπ : Ω.pathToLLBC π = some π_l)
    (hQ : v.pathToLLBC Q = some Qi) :
    Ω.pathToLLBC (π ++ Q) = some (π_l ++ Qi) := by
  cases hr with
  | @base v₀ hl hr =>
      simp only [Env.pathToLLBC, hl, Option.bind_some] at hπ
      cases hP : v₀.pathToLLBC π.projs with
      | none => simp [hP] at hπ
      | some Pi =>
          simp [hP] at hπ
          subst π_l
          simp [Env.pathToLLBC, hl, hr.pathToLLBC_append Q, hP, hQ, path_append_def]

private theorem extend_prefix {Ω_r : Env} {Ω_l : LLBC.Env} {π : Path} {v v₀ : Value}
    {π_l : LLBC.Path} {w w₀ : LLBC.Value} {Q : PathElems} {Qi : LLBC.PathElems}
    (hr : EnvRead Ω_r π v) (hl : LLBC.EnvRead Ω_l π_l w)
    (hπ : Ω_r.pathToLLBC π = some π_l)
    (hs : Read v Q v₀) (hs_l : LLBC.Read w Qi w₀) (hQ : v.pathToLLBC Q = some Qi) :
    EnvRead Ω_r (π ++ Q) v₀ ∧ LLBC.EnvRead Ω_l (π_l ++ Qi) w₀ ∧
      Ω_r.pathToLLBC (π ++ Q) = some (π_l ++ Qi) :=
  ⟨hr.append hs, hl.append hs_l, hr.pathToLLBC_append hπ hQ⟩

theorem EnvRead.extend_translated {Ω_r : Env} {Ω_l : LLBC.Env} {π : Path} {v v₀ : Value}
    {π_l : LLBC.Path} {w w₀ : LLBC.Value} {Q : PathElems} {Qi : LLBC.PathElems}
    (hr : EnvRead Ω_r π v) (hl : LLBC.EnvRead Ω_l π_l w)
    (hπ : Ω_r.pathToLLBC π = some π_l)
    (hs : Read v Q v₀) (hs_l : LLBC.Read w Qi w₀) (hQ : v.pathToLLBC Q = some Qi) :
    EnvRead Ω_r (π ++ Q) v₀ ∧ LLBC.EnvRead Ω_l (π_l ++ Qi) w₀ ∧
      Ω_r.pathToLLBC (π ++ Q) = some (π_l ++ Qi) :=
  extend_prefix hr hl hπ hs hs_l hQ

private theorem Capa.toLLBC_ne_mut {k : Capa} (h : k ≠ .mut) :
    k.toLLBC ≠ .mut := by
  cases k with
  | «mut» => exact (h rfl).elim
  | immut => simp [Capa.toLLBC]
  | noShrDeref => simp [Capa.toLLBC]
  | deref α => simp [Capa.toLLBC]

/-- Both prefix reads refer to actual values; target layout choices remain arbitrary. -/
theorem PlaceEval.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {π π' : Path} {v r : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k r π') (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∀ {π_l : LLBC.Path} {w : LLBC.Value}, EnvRead Ω π v → LLBC.EnvRead Ω_l π_l w →
      Ω.pathToLLBC π = some π_l → ToLLBC D Δ v w →
      ∃ π'_l wr, Ω.pathToLLBC π' = some π'_l ∧ ToLLBC D Δ r wr ∧
        LLBC.PlaceEval Ω_l π_l w P k.toLLBC wr π'_l ∧ LLBC.EnvRead Ω_l π'_l wr := by
  induction h with
  | base hP hw =>
      intro π_l w hr hl hπ hrel
      subst hP
      subst hw
      exact ⟨π_l, w, hπ, hrel, .base rfl rfl rfl, hl⟩
  | derefBox hv hP hp ih =>
      intro π_l w hr hl hπ hrel
      subst hv
      subst hP
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨w₀, rfl, hrel⟩ := hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.deref]) hr hl hπ
        (.derefBox rfl rfl (.base rfl rfl)) (.derefBox rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      exact ⟨π'_l, wr, hπ', hrr, .derefBox rfl rfl ht, hout⟩
  | @derefMutBorrow π π' v v_c w ℓ α₀ α τ P Q k hv hP hk hp ih =>
      intro π_l wt hr hl hπ hrel
      subst hv
      subst hP
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨w₀, rfl, hrel⟩ := hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.deref]) hr hl hπ
        (.derefMutBorrow rfl rfl (.base rfl rfl)) (.mutBorrow rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      exact ⟨π'_l, wr, hπ', hrr, .derefMutBorrow rfl rfl ht, hout⟩
  | @derefMutBorrowDerefCapa π π' v v_c w ℓ α₀ γ α τ P Q k hv hP hk hl hp ih =>
      intro π_l wt hr hread_l hπ hrel
      subst hv
      subst hP
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨w₀, rfl, hrel⟩ := hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.deref]) hr hread_l hπ
        (.derefMutBorrow rfl rfl (.base rfl rfl)) (.mutBorrow rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      exact ⟨π'_l, wr, hπ', hrr, .derefMutBorrow rfl rfl ht, hout⟩
  | @derefShrBorrow π π' π'' v vl w ℓ P_b α₀ τ₀ α β τ vis P' P_k k hv hloan hP hk hp ih =>
      intro π_l wt hr hl hπ hrel
      subst hv
      subst hP
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨τ_b, rfl, hAnn⟩ := hrel
      obtain ⟨π_loan, wloan, hπ_loan, hloan_l, hloan_rel⟩ := hloan.toLLBC hEnv
      rw [ToLLBC.cases_iff] at hloan_rel
      obtain ⟨wl, rfl, hrel⟩ := hloan_rel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.loan]) hloan hloan_l hπ_loan
        (.shrLoan rfl rfl (.base rfl rfl)) (.shrLoan rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      have hk_l : k.toLLBC = .immut := by
        rcases hk with hk | ⟨γ, hk, hle⟩
        · simp [hk, Capa.toLLBC]
        · simp [hk, Capa.toLLBC]
      exact ⟨π'_l, wr, hπ', hrr, .derefShrBorrow rfl rfl hk_l hloan_l ht, hout⟩
  | enterDeadMutBorrow hv hk hp ih =>
      intro π_l w hr hl hπ hrel
      subst hv
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := []) hr hl hπ
        (.deadMutBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      simpa only [LLBC.Path.append_nil] using ih hr₀ hl₀ hπ₀ hrel
  | enterDeadShrBorrow hv hk hp ih =>
      intro π_l w hr hl hπ hrel
      subst hv
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := []) hr hl hπ
        (.deadShrBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      simpa only [LLBC.Path.append_nil] using ih hr₀ hl₀ hπ₀ hrel
  | @enterSharedLoan π π' v v₀ w vis ℓ α P k hv hk hp ih =>
      intro π_l wt hr hl hπ hrel
      subst hv
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨w₀, rfl, hrel⟩ := hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.loan]) hr hl hπ
        (.shrLoan rfl rfl (.base rfl rfl)) (.shrLoan rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      exact ⟨π'_l, wr, hπ', hrr, .enterSharedLoan rfl (Capa.toLLBC_ne_mut hk) ht, hout⟩
  | enterVirtualMutLoan hv hk hp ih =>
      intro π_l w hr hl hπ hrel
      subst hv
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := []) hr hl hπ
        (.virtualMutLoan rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      simpa only [LLBC.Path.append_nil] using ih hr₀ hl₀ hπ₀ hrel
  | enterFakeMutLoan hv hp ih =>
      intro π_l w hr hl hπ hrel
      subst hv
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := []) hr hl hπ
        (.fakeMutLoan rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      simpa only [LLBC.Path.append_nil] using ih hr₀ hl₀ hπ₀ hrel
  | @cyclicMutLoan π π_b π' v v_c w vis ℓ α β τ_p τ_c τ_f τs P k hv hborrow hp ih =>
      intro π_l wt hr hl hπ hrel
      subst hv
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨τ_l, rfl, hAnn⟩ := hrel
      obtain ⟨π_b_l, wborrow, hπ_b, hborrow_l, hborrow_rel⟩ := hborrow.toLLBC hEnv
      rw [ToLLBC.cases_iff] at hborrow_rel
      obtain ⟨τ_b, wc, rfl, hAnn_b, hrel⟩ := hborrow_rel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.cycle]) hborrow hborrow_l hπ_b
        (.cyclicMutBorrow rfl rfl (.base rfl rfl)) (.cyclicMutBorrow rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      exact ⟨π'_l, wr, hπ', hrr, .cyclicMutLoan rfl hborrow_l ht, hout⟩
  | enterVirtualBottom hv hp ih =>
      intro π_l w hr hl hπ hrel
      subst hv
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := []) hr hl hπ
        (.bot rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      simpa only [LLBC.Path.append_nil] using ih hr₀ hl₀ hπ₀ hrel
  | @fieldTuple π π' v v_i w vs i P Q k hv hget hP hp ih =>
      intro π_l wt hr hl hπ hrel
      subst hv
      subst hP
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨ws, rfl, hs⟩ := hrel
      obtain ⟨wi, hget', hrel⟩ := ToLLBC.list_lookup hs hget
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.field i]) hr hl hπ
        (.fieldTuple rfl hget rfl (.base rfl rfl)) (.fieldTuple rfl hget' rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hget])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      exact ⟨π'_l, wr, hπ', hrr, .fieldTuple rfl hget' rfl ht, hout⟩
  | @fieldAdt π π' v v_f w T n cons αs τs vs i P Q k hv hget hP hp ih =>
      intro π_l wt hr hl hπ hrel
      subst hv
      subst hP
      rw [ToLLBC.cases_iff] at hrel
      obtain ⟨τs', ws, rfl, hAnn, hs⟩ := hrel
      obtain ⟨wi, hget', hrel⟩ := ToLLBC.list_lookup hs hget
      obtain ⟨hr₀, hl₀, hπ₀⟩ := extend_prefix (Qi := [.field i]) hr hl hπ
        (.fieldAdt rfl hget rfl (.base rfl rfl)) (.fieldAdt rfl hget' rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hget])
      obtain ⟨π'_l, wr, hπ', hrr, ht, hout⟩ := ih hr₀ hl₀ hπ₀ hrel
      exact ⟨π'_l, wr, hπ', hrr, .fieldAdt rfl hget' rfl ht, hout⟩

theorem Place.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env}
    {p : BC.Place} {k : Capa} {v : Value} {π : Path}
    (h : Place Γ Ω p k v π) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ π_l w, Ω.pathToLLBC π = some π_l ∧
      LLBC.Place Ω_l p k.toLLBC w π_l ∧ ToLLBC D Δ v w := by
  cases h with
  | @base i v₀ hf hl hp =>
      have hr : EnvRead Ω ⟨i, []⟩ v₀ := .base hl (.base rfl rfl)
      obtain ⟨w₀, hl', hrel⟩ := hEnv.lookup hl
      rw [Env.toLLBCPos_of_findVarPos hf] at hl'
      have hread_l : LLBC.EnvRead Ω_l ⟨i, []⟩ w₀ := .base hl' (.base rfl rfl)
      have hπ : Ω.pathToLLBC ⟨i, []⟩ = some (⟨i, []⟩ : LLBC.Path) := by
        simp [Env.pathToLLBC, hl, Value.pathToLLBC, Env.toLLBCPos_of_findVarPos hf]
      obtain ⟨π_l, w, hπ_l, hrel', ht, hout⟩ := hp.toLLBC hEnv hr hread_l hπ hrel
      refine ⟨π_l, w, hπ_l, .base ?_ hl' ht, hrel'⟩
      simpa only [hEnv.findVarPos] using hf

end BorrowCheck.LLBCA

end
