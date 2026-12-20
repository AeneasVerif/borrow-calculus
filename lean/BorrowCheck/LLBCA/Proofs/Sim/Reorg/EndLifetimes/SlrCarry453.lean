module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrDemote453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitExit216
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CurAnchStepF
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsExit315

/-!
# SLR-DEMOTE: the carries of the End exit's live step (round m453B)

`reports/bc3-wB-m453.md`. The twins, for SLR-DEMOTE (`Env.ExitWrapVStepSlr_m453B`, a current-frame
write inside a folded field), of WRAP-V's carries read by `Env.exitLiveStepCarryE_all`
(`Call/Frame/ExitP3X.lean`): `rb_hidden_eq` (`RbHiddenEqExit418.lean`), the stored syntactic
clauses (`OuterMbSynExit367B.lean`, `OuterNFSynExit360.lean`, `SynKit372.lean`), OSV
(`ExitOSV.lean`), the gated forms (`RFormsExit315.lean`), the End kit (`EndKitExit216.lean`) and the
current frame's anchor form (`CurAnchStepF.lean`). The outer clauses are kept because the write is
in the current frame; the content clauses read the written node back into the overwritten
reservation (`Value.slr_read_back_m453B`, `EnvWrite.insertSlr_back_m453B`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### `rb_hidden_eq` -/

/-- A hide writes no reserved borrow. -/
theorem Value.HideOne_m453B.not_rb {c : Value} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p : BC.Ty} {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty}
    (h : Value.HideOne_m453B c (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) : False := by
  obtain ⟨S, ℓ', β', w, -, -, -, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S =>
      cases hw with
      | base hp _ => cases hp
      | _ => simp_all

/-- **The written node of SLR-DEMOTE has the reserved-borrow form** of the overwritten reservation
    (its reserved borrows are the current's: the hides write none). -/
theorem Value.slr_rbEqOn_m453B {H : List Lifetime} {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool} (hh : Value.Hides_m453B v_c v'_c)
    (hu : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).RbEqOn H) :
    (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).RbEqOn H := by
  intro P res ℓ' α₀ α τ_p' τs b₀' β τ_f_0 τ_f' hr hH
  rcases Value.slr_read_back_m453B hh hr with ⟨-, he⟩ | ⟨-, he⟩ | ⟨R', rfl, y, hy, hhy⟩
  · cases he
  · cases he
  · obtain rfl := hhy.eq_of_target fun c hc => hc.not_rb
    exact hu _ res ℓ' α₀ α τ_p' τs b₀' β τ_f_0 τ_f' hy hH

/-- **`rb_hidden_eq` across SLR-DEMOTE.** -/
theorem Env.ExitWrapVStepSlr_m453B.rb_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') (hrb : Env.RbOn_m418B H Ω) :
    Env.RbOn_m418B H Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, -, -, -, -, hrAll, hwAll, -, hhs, -, rfl⟩ := h.write
  have hroot : root.RbEqOn H := hrb (_, root) (List.mem_of_getElem? hget)
  have hnew := Value.slr_rbEqOn_m453B (ℓn := ℓn) (γ := γ) hhs (hroot.read hrAll)
  intro p hp
  rcases Env.mem_bindings_update_m418B hp with h' | h'
  · exact hrb p h'
  · exact h' ▸ hroot.write hnew hwAll

/-! ### The stored syntactic clauses and OSV (the outer frames are kept) -/

theorem Env.ExitWrapVStepSlr_m453B.outBindings_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  obtain ⟨i, out, hi, rfl⟩ := h.cur
  rw [Env.outFrames_update_of_lt Ω i out hi]

/-- **`outer_mb_syn` across SLR-DEMOTE** (a current-frame write). -/
theorem Env.ExitWrapVStepSlr_m453B.mb_m453B {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') (hP : Env.OuterMbSynIn_m367B Γ' E Ω) :
    Env.OuterMbSynIn_m367B Γ' E Ω' :=
  hP.of_outFrames_m367B h.outBindings_m453B

/-- **`outer_nf_syn` across SLR-DEMOTE** (a current-frame write). -/
theorem Env.ExitWrapVStepSlr_m453B.nf_m453B {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') (hP : Env.OuterNFSynInA_m402A Γ' E Ω) :
    Env.OuterNFSynInA_m402A Γ' E Ω' :=
  hP.of_outFrames_m402A h.outBindings_m453B

/-- **The per-depth step across SLR-DEMOTE** (a current-frame write, below every offset). -/
theorem Env.ExitWrapVStepSlr_m453B.synStep_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.SynStep_m372B Ω Ω' := by
  obtain ⟨i, out, hi, hΩ⟩ := h.cur
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k => by
    rw [hΩ]
    exact Env.outOffset_update_m372B k Ω i out
  subst hΩ
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B
      (hK.update_lt_m372B' (lt_of_lt_of_le hi (Env.curLen_le_outOffset_m372B k Ω))) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B
      (hK.update_lt_m372B' (lt_of_lt_of_le hi (Env.curLen_le_outOffset_m372B k Ω))) (hoff _) hH
      hA⟩

/-- **OSV across SLR-DEMOTE** (a write inside a folded value). -/
theorem Env.ExitWrapVStepSlr_m453B.osv_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, -, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, rfl⟩ := hs
  exact h.foldWrite hget hrK hwK hhid hA

/-! ### The back-reading of the borrows -/

/-- The borrows of the target of SLR-DEMOTE, in the form the End kit's and the gated forms'
    back-transports read (`Env.endKS_wrapBack_m216A`, `Env.RFormsGE_m315B.wrapBack_m315B`). -/
theorem EnvWrite.slrBack_m453B {E E' : Env} {π : Path} {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool} (hh : Value.Hides_m453B v_c v'_c)
    (hr : EnvRead E π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite E π (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      E') :
    ∀ (q : Path) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p' : BC.Ty)
      (w' : Value), EnvRead E' q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w') →
      (∃ T', q = π ++ (PathElem.loan :: T') ∧
        EnvRead E (π ++ T') (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w') ∧
        (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a)) ∨
      ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
        ∃ w, EnvRead E q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) ∧
        (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
          Write w P₂ (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
            w')) := by
  intro q ℓ' α₀ α τ_p_0 τ_p' w' hq
  rcases EnvWrite.insertSlr_back_m453B hh hr hw hq with ⟨R', rfl, hx₀⟩ | h
  · exact .inl ⟨PathElem.loan :: R', rfl, hx₀,
      fun β hβ => EnvWrite.insideFoldedHiding_insertSlr_m453B hh hr hw hβ⟩
  · exact .inr h

/-- **The gated forms across SLR-DEMOTE** (the KS half's back-transport; every crossed borrow is in
    the current frame, so none is gated). -/
theorem Env.RFormsGE_m315B.exitSlr_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx} {k : Nat}
    {S H : Finset Lifetime} {Ω Ω' : Env} (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hs : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k', P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, hi, -, -, -, hrAll, hwAll, -, hhs, -, rfl⟩ := hs.write
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q ++ .field k' :: P⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hww : EnvWrite Ω ⟨i, Q ++ .field k' :: P⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) (Ω.update i out) :=
    .base hl hwAll rfl
  refine h.wrapBack_m315B hU hSh hww hhid hanc' (EnvWrite.slrBack_m453B hhs hr hww)
    fun q ℓ' α₀ a' τ0 τp w₀ w S₂ hq h₀ hπ hW ⟨ho, _⟩ b' ht => ?_
  exfalso
  unfold Env.OutsideCurFrame at ho
  rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
  omega

/-! ### The End kit -/

/-- **The End kit across SLR-DEMOTE** (the twin of `Env.EndKit_m196C.vmlCurCF_m350B`): landing and
    promise by the current-frame update, the KS half and F‴ₕ by the back-transports of the
    borrows (`EnvWrite.slrBack_m453B`; a crossed borrow is in the current frame, so no gated KS
    crossing; F‴ₕ's crossed borrows by (CF)). -/
theorem Env.EndKit_m196C.exitSlr_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') : Env.EndKit_m196C D Δ Γ Ω' := by
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k', P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, hi, -, -, -, hrAll, hwAll, -, hhs, hcf, rfl⟩ := h.write
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hr : EnvRead Ω ⟨i, Q ++ .field k' :: P⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hww : EnvWrite Ω ⟨i, Q ++ .field k' :: P⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) (Ω.update i out) :=
    .base hl hwAll rfl
  have hback := EnvWrite.slrBack_m453B hhs hr hww
  have hks := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hww hhid
    hanc' hback
    (fun q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ b' ht => by
      exfalso
      unfold Env.OutsideCurFrame at ho
      rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
      omega)
  exact ⟨hk.loansLandedOuter.updateCur_m350B hget hi hHid hanc',
    hk.promiseLandedOuter.updateCur_m350B hget hi hHid hanc', hks.1,
    hk.fksViewHidUnprot.wrapBackCF_m230I hcore.visNS_m216A hww hhid hanc' hback hcf,
    hk.curHiddenPinned2V.writeOfSub_m216A hget hrAll hwAll hhid hanc'
      fun U ℓ' α₀' b' τ0 τp w hmU hal _ _ => by
        exfalso
        cases U with
        | nil => cases Read.det (.base rfl rfl) hmU
        | cons e U' =>
            obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
            cases e with
            | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hd
                subst hd
                cases U' with
                | nil => cases Read.det (.base rfl rfl) hdU
                | cons e' U'' =>
                    exact hal ((Q ++ .field k' :: P) ++ [.loan]) e' U''
                      (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) (by simp)
                      (hwAll.readback.append (Read.cons_iff.mpr
                        ⟨.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f, rfl,
                          .base rfl rfl⟩)) (by simp [Value.PinBlocks])⟩

/-! ### The current frame's anchor form -/

/-- A write of a node with the same peeled form keeps the peeled root. -/
theorem Write.peelW_same_m453B {v v' nt old : Value} {S : PathElems} (hw : Write v S nt v')
    (hr : Read v S old) (he : nt.peelW_m155I = old.peelW_m155I) :
    v'.peelW_m155I = v.peelW_m155I := by
  obtain ⟨S', hw', hr', -⟩ := hw.peelW_m158I
  rw [he] at hw'
  exact Write.det hw' (hr' old hr).write_self

/-- One hide keeps the peeled form (the peel drops shared loans). -/
theorem Value.HideOne_m453B.peelW_eq {c c' : Value} (h : Value.HideOne_m453B c c') :
    c'.peelW_m155I = c.peelW_m155I := by
  obtain ⟨S, ℓ, β, w, -, -, hr, hw⟩ := h
  exact Write.peelW_same_m453B hw hr (by simp only [Value.peelW_m155I])

/-- The hides keep the peeled form. -/
theorem Value.Hides_m453B.peelW_eq {c c' : Value} (h : Value.Hides_m453B c c') :
    c'.peelW_m155I = c.peelW_m155I := by
  induction h with
  | refl => rfl
  | tail _ h₁ ih => rw [h₁.peelW_eq, ih]

/-- **SLR-DEMOTE keeps the current frame's anchor form** (field `wrapV`'s twin): the peeled root is
    that of the root with the reservation settled in place (the peel drops the new shared loan and
    the hides), a leaf write for the form (`Value.AnchMBP_m207B.write_leaf_m211B`). -/
theorem Env.ExitWrapVStepSlr_m453B.curAnchHard_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env} (hs : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω₁)
    (hanc : Ω₁.anchors = Ω.anchors) (h : Env.CurAnchHard_m205B Γ E Ω) :
    Env.CurAnchHard_m205B Γ E Ω₁ := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k', P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, hi, -, -, -, hrAll, hwAll, -, hhs, -, rfl⟩ := hs.write
  refine h.update_m211B (Env.prot_congr_perm rfl fun p => by rw [hanc]).symm.subset
    fun x' root' hget' hroot => ?_
  rw [Env.curFrame_bindings_getElem? hi] at hget'
  rw [hget] at hget'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
  obtain ⟨r₁, hw₁⟩ := read_write_exists hrAll
    (.resLoan false ℓ a₀ none τ_p v_c vis b₀ b τ_f τs_f)
  have h₁ : r₁.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) := hroot.write_leaf_m211B hw₁ hrAll
    (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun _ _ _ _ _ _ he => by cases he)
  have hw₂ := Write.overwrite hw₁ hwAll
  have hpe : out.peelW_m155I = r₁.peelW_m155I :=
    Write.peelW_same_m453B hw₂ hw₁.readback (by simp only [Value.peelW_m155I, hhs.peelW_eq])
  unfold Value.AnchMBP_m207B at h₁ ⊢
  rw [hpe]
  exact h₁

/-! ### P3-N and P3-X (the outer frames are kept) -/

/-- **P3-N across SLR-DEMOTE** (a current-frame write). -/
theorem Env.ExitWrapVStepSlr_m453B.tuN_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k', P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, hi, -, -, -, -, -, -, -, -, rfl⟩ := h.write
  exact hP3.update_cur_m453B hget hi

/-- **P3-X across SLR-DEMOTE** (a current-frame write). -/
theorem Env.ExitWrapVStepSlr_m453B.tuX_m453B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k', P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, hi, -, -, -, -, -, -, -, -, rfl⟩ := h.write
  exact hP3.update_cur_m453B hget hi

end BorrowCheck.LLBCA

end
