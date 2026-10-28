module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport
public import BorrowCheck.LLBCA.Proofs.WriteWeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem descriptor_refl {D Δ} {Γ : LftCtx} (d : ReservedDescriptor) :
    ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d :=
  ReservedDescriptor.RelR.refl Value.CompatTransport.refl d

private theorem Write.reserved_types {D Δ} {Γ : LftCtx} {old new source target P}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hr : Read source P old) (hw : Write source P new target) (hn : P ≠ [])
    (hsa : source.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hsw : source.WeakWellFormed D Δ) :
    Option.Rel (ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ)
      D Δ Γ) source.reservedDescriptor target.reservedDescriptor := by
  cases hw with
  | base hp ht => exact (hn hp).elim
  | resLoan hv hp ht hi =>
      subst_vars
      exact .some ⟨rfl, BC.ExtSubtype.refl_ext _, .none, rfl⟩
  | cyclicResLoan hv hp ht hi =>
      subst_vars
      have hread := hr.after_child rfl
      have hsub := Value.write_subtype_back (Α := ∅) hread hi hback hsa.cyclicResLoan_child
      exact .some ⟨rfl, BC.ExtSubtype.refl_ext _,
        .some (Value.CompatTransport.of_subtypeBack hD hsw.1 hsub), rfl⟩
  | var hv hp ht hi | derefBox hv hp ht hi | derefMutBorrow hv hp ht hi
  | cyclicMutBorrow hv hp ht hi
  | virtualMutLoan hv hp ht hi | fakeMutLoan hv hp ht hi | shrLoan hv hp ht hi
  | activatedResLoan hv hp ht hi | activatedResBorrow hv hp ht hi | bot hv hp ht hi
  | ghost hv hp ht hi
  | fieldTuple hv hg hp ht hi | fieldAdt hv hg hp ht hi =>
      subst source
      subst target
      exact .none
  | ifThenElse hv hp ht hi =>
      subst source
      subst target
      exact .none

/-- Weak well-formedness of the bindings survives a write whose new value is weakly well formed
    and BC-below the value it replaces (`Write.weakWellFormed`). -/
theorem EnvWrite.weakWellFormed_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx}
    {Α : BC.LftSet} {Ω Ω' : Env} {π : Path} {old new : Value} (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hn : new.WeakWellFormed D Δ)
    (hsub : BC.Subtype D Δ.toBC Γ' Α new.toBC old.toBC) :
    ∀ q ∈ Ω'.bindings, q.2.WeakWellFormed D Δ := by
  have hold := EnvRead.weakWellFormed_of_bindings hΩw hr
  have hc : BC.Compat D old.toBC new.toBC :=
    (hsub.toCompatRec_target hD (hold.toBC hD) hold.toBC_closed).symm
  cases hw with
  | @base root out hlook hwv hΩ' =>
    subst hΩ'
    obtain ⟨⟨b, root₀⟩, hget, hval⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hval
    subst hval
    have hroot := hΩw _ (List.mem_of_getElem? hget)
    cases hr with
    | base hlook' hread =>
      have he := Option.some.inj (hlook'.symm.trans hlook)
      subst he
      exact update_forall (P := fun w => w.WeakWellFormed D Δ) hget hΩw
        (Write.weakWellFormed hD hwv hroot hn hread hc)

private theorem Option.types_right {D Δ} {Γ : LftCtx} {a : Option ReservedDescriptor} {b : ReservedDescriptor}
    (h : Option.Rel (ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ) a (some b)) :
    ∃ d, a = some d ∧ ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

private theorem Option.types_left {D Δ} {Γ : LftCtx} {a : ReservedDescriptor} {b : Option ReservedDescriptor}
    (h : Option.Rel (ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ) (some a) b) :
    ∃ d, b = some d ∧ ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ a d := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem EnvWrite.reserved_leaf_origin {D Δ} {Γ : LftCtx}
    {Ω Ω' : Env} {π_b π : Path} {old new v : Value} {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hb : EnvRead Ω π_b old)
    (hw : EnvWrite Ω π_b new Ω')
    (hnew : new.reservedDescriptor = none) (hleaf : ∀ e, new.childAt e = none)
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ v₀ d₀, EnvRead Ω π v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d := by
  rcases hw.read_cases hr with ⟨hp, hread⟩ | ⟨Q, hπ, hread⟩ |
    ⟨Q, hπ, hn, v₀, hread, hwrite⟩
  · exact ⟨v, d, hread, hv, descriptor_refl d⟩
  · cases Q with
    | nil =>
        have he := hread.det (.base rfl rfl)
        rw [he, hnew] at hv
        cases hv
    | cons e Q =>
        obtain ⟨child, hc, _⟩ := Read.cons_iff.mp hread
        rw [hleaf e] at hc
        cases hc
  · have hlocal : Read v₀ Q old := by
      rw [hπ] at hb
      obtain ⟨w, hw, hi⟩ := hb.split
      have he := hw.det hread
      subst w
      exact hi
    have hrel := hwrite.reserved_types hback hlocal hn (hΩa hread) hD
      (EnvRead.weakWellFormed_of_bindings hΩw hread)
    rw [hv] at hrel
    obtain ⟨d₀, hd₀, hrel⟩ := Option.types_right hrel
    exact ⟨v₀, d₀, hread, hd₀, hrel⟩

/-- `EnvWrite.reserved_leaf_origin` for a ghost holder of a leaf. -/
theorem EnvWrite.reserved_ghostLeaf_origin {D Δ} {Γ : LftCtx}
    {Ω Ω' : Env} {π_b π : Path} {old leaf v : Value} {ηs : List Lifetime}
    {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ (Value.ghost leaf ηs).toBC old.toBC)
    (hb : EnvRead Ω π_b old)
    (hw : EnvWrite Ω π_b (.ghost leaf ηs) Ω')
    (hnew : leaf.reservedDescriptor = none) (hleaf : ∀ e, leaf.childAt e = none)
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ v₀ d₀, EnvRead Ω π v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d := by
  rcases hw.read_cases hr with ⟨hp, hread⟩ | ⟨Q, hπ, hread⟩ |
    ⟨Q, hπ, hn, v₀, hread, hwrite⟩
  · exact ⟨v, d, hread, hv, descriptor_refl d⟩
  · cases Q with
    | nil =>
        have he := hread.det (.base rfl rfl)
        subst v
        simp [Value.reservedDescriptor] at hv
    | cons e Q =>
        obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hread
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst child
            cases Q with
            | nil =>
                have he := hi.det (.base rfl rfl)
                rw [he, hnew] at hv
                cases hv
            | cons e' Q =>
                obtain ⟨child', hc', _⟩ := Read.cons_iff.mp hi
                rw [hleaf e'] at hc'
                cases hc'
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  · have hlocal : Read v₀ Q old := by
      rw [hπ] at hb
      obtain ⟨w, hw, hi⟩ := hb.split
      have he := hw.det hread
      subst w
      exact hi
    have hrel := hwrite.reserved_types hback hlocal hn (hΩa hread) hD
      (EnvRead.weakWellFormed_of_bindings hΩw hread)
    rw [hv] at hrel
    obtain ⟨d₀, hd₀, hrel⟩ := Option.types_right hrel
    exact ⟨v₀, d₀, hread, hd₀, hrel⟩

private theorem EnvWrite.return_clear_origin {D Δ} {Γ : LftCtx} {p c}
    {Ω Ω' : Env} {π_b π : Path} {old v : Value} {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ (.deadMutBorrow none p₀ p c₀ c ηr₁ : Value).toBC old.toBC)
    (hb : EnvRead Ω π_b old)
    (hw : EnvWrite Ω π_b (.deadMutBorrow none p₀ p c₀ c ηr₁) Ω')
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ v₀ d₀, EnvRead Ω π v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d :=
  hw.reserved_leaf_origin hback hb rfl (by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr hv hΩa hD hΩw

private theorem EnvWrite.return_target_outside {D Δ} {Γ : LftCtx} {old new}
    {Ω Ω' : Env} {p q : Path} {v : Value} {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hp : EnvRead Ω p old) (hw : EnvWrite Ω p new Ω')
    (hq : EnvRead Ω q v) (hv : v.reservedDescriptor = some d)
    (hn : ¬ Path.IsPrefix p q) (hΩa : Ω.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ w d', EnvRead Ω' q w ∧ w.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d' := by
  by_cases hpre : Path.IsPrefix q p
  · obtain ⟨S, hS⟩ := hpre.2
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      exact hn ⟨hpre.1.symm, hS ▸ List.prefix_rfl⟩
    have he : p = ⟨q.pos, q.projs ++ S⟩ := by
      have hpos := hpre.1.symm
      cases p
      simp_all
    subst p
    have hqeq : (⟨q.pos, q.projs⟩ : Path) = q := by cases q; rfl
    obtain ⟨v₀, w, hr₀, hwS, hw₀⟩ := EnvWrite.split hw
    rw [hqeq] at hr₀ hw₀
    have he := hr₀.det hq
    subst v₀
    obtain ⟨mid, hm, hi⟩ := hp.split
    rw [hqeq] at hm
    have he := hm.det hq
    subst mid
    have hrel := hwS.reserved_types hback hi hne (hΩa hq) hD
      (EnvRead.weakWellFormed_of_bindings hΩw hq)
    rw [hv] at hrel
    obtain ⟨d', hd', hrel⟩ := Option.types_left hrel
    exact ⟨w, d', hw₀.read_written, hd', hrel⟩
  · exact ⟨v, d, (hw.read_disjoint ⟨hn, hpre⟩).mpr hq, hv, descriptor_refl d⟩

private theorem EnvRead.return_leaf_not_prefix {Ω : Env} {p q : Path} {leaf v : Value}
    {d : ReservedDescriptor} (hl : EnvRead Ω p leaf)
    (hleaf : ∀ e, leaf.childAt e = none) (hd : leaf.reservedDescriptor = none)
    (hr : EnvRead Ω q v) (hv : v.reservedDescriptor = some d) :
    ¬ Path.IsPrefix p q := by
  intro hp
  obtain ⟨S, hS⟩ := hp.2
  have he : q = ⟨p.pos, p.projs ++ S⟩ := by
    have hpos := hp.1.symm
    cases q
    simp_all
  subst q
  obtain ⟨w, hw, hi⟩ := hr.split
  have he : w = leaf := hw.det hl
  subst w
  cases S with
  | nil =>
      have he := hi.det (.base rfl rfl)
      subst v
      rw [hd] at hv
      cases hv
  | cons e S =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hi
      rw [hleaf e] at hc
      cases hc

/-- **Key-only reserved descriptors through a write** below the root: the stable keys and
    cycle sets of the reserved descriptor are kept (no typing component, hence no premise on the
    written value). -/
theorem Write.reserved_keys {D Δ} {Γ : LftCtx} {new source target P}
    (hw : Write source P new target) (hn : P ≠ []) :
    Option.Rel (ReservedDescriptor.RelR (fun _ _ => True) D Δ Γ)
      source.reservedDescriptor target.reservedDescriptor := by
  cases hw with
  | base hp ht => exact (hn hp).elim
  | resLoan hv hp ht hi =>
      subst_vars
      exact .some ⟨rfl, BC.ExtSubtype.refl_ext _, .none, rfl⟩
  | cyclicResLoan hv hp ht hi =>
      subst_vars
      exact .some ⟨rfl, BC.ExtSubtype.refl_ext _, .some trivial, rfl⟩
  | var hv hp ht hi | derefBox hv hp ht hi | derefMutBorrow hv hp ht hi
  | cyclicMutBorrow hv hp ht hi
  | virtualMutLoan hv hp ht hi | fakeMutLoan hv hp ht hi | shrLoan hv hp ht hi
  | activatedResLoan hv hp ht hi | activatedResBorrow hv hp ht hi | bot hv hp ht hi
  | ghost hv hp ht hi
  | fieldTuple hv hg hp ht hi | fieldAdt hv hg hp ht hi =>
      subst source
      subst target
      exact .none
  | ifThenElse hv hp ht hi =>
      subst source
      subst target
      exact .none

/-- Key-only reserved descriptor relations compose. -/
theorem ReservedDescriptor.RelR.trans_keys {D Δ} {Γ : LftCtx} {a b c : ReservedDescriptor}
    (h : ReservedDescriptor.RelR (fun _ _ => True) D Δ Γ a b)
    (h' : ReservedDescriptor.RelR (fun _ _ => True) D Δ Γ b c) :
    ReservedDescriptor.RelR (fun _ _ => True) D Δ Γ a c := by
  refine ⟨h.1.trans h'.1, .transRule h'.2.1 h.2.1, ?_, h.2.2.2.trans h'.2.2.2⟩
  have hr := h.2.2.1
  have hr' := h'.2.2.1
  generalize a.fixedCurrent = av at hr ⊢
  generalize b.fixedCurrent = bv at hr hr'
  generalize c.fixedCurrent = cv at hr' ⊢
  cases hr with
  | none => cases hr'; exact .none
  | some _ =>
      cases hr' with
      | some _ => exact .some trivial

/-- `EnvWrite.reserved_ghostLeaf_origin` for the stable keys and cycle sets only. -/
theorem EnvWrite.reserved_ghostLeaf_origin_keys {D Δ} {Γ : LftCtx}
    {Ω Ω' : Env} {π_b π : Path} {leaf v : Value} {ηs : List Lifetime}
    {d : ReservedDescriptor}
    (hw : EnvWrite Ω π_b (.ghost leaf ηs) Ω')
    (hnew : leaf.reservedDescriptor = none) (hleaf : ∀ e, leaf.childAt e = none)
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d) :
    ∃ v₀ d₀, EnvRead Ω π v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (fun _ _ => True) D Δ Γ d₀ d := by
  rcases hw.read_cases hr with ⟨hp, hread⟩ | ⟨Q, hπ, hread⟩ |
    ⟨Q, hπ, hn, v₀, hread, hwrite⟩
  · exact ⟨v, d, hread, hv, ReservedDescriptor.RelR.of_rel (fun _ => trivial) (.refl d)⟩
  · cases Q with
    | nil =>
        have he := hread.det (.base rfl rfl)
        subst v
        simp [Value.reservedDescriptor] at hv
    | cons e Q =>
        obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hread
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst child
            cases Q with
            | nil =>
                have he := hi.det (.base rfl rfl)
                rw [he, hnew] at hv
                cases hv
            | cons e' Q =>
                obtain ⟨child', hc', _⟩ := Read.cons_iff.mp hi
                rw [hleaf e'] at hc'
                cases hc'
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  · have hrel := hwrite.reserved_keys (D := D) (Δ := Δ) (Γ := Γ) hn
    rw [hv] at hrel
    generalize hd₀ : v₀.reservedDescriptor = md at hrel
    cases hrel with
    | some hrel => exact ⟨v₀, _, hread, hd₀, hrel⟩

theorem Write.reserved_types_transport {D Δ} {Γ : LftCtx} {old new source target P}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hr : Read source P old) (hw : Write source P new target) (hn : P ≠ [])
    (hsa : source.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hsw : source.WeakWellFormed D Δ) :
    Option.Rel (ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ)
      D Δ Γ) source.reservedDescriptor target.reservedDescriptor :=
  hw.reserved_types hback hr hn hsa hD hsw

theorem EnvWrite.reserved_target_outside {D Δ} {Γ : LftCtx} {old new}
    {Ω Ω' : Env} {p q : Path} {v : Value} {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hp : EnvRead Ω p old) (hw : EnvWrite Ω p new Ω')
    (hq : EnvRead Ω q v) (hv : v.reservedDescriptor = some d)
    (hn : ¬ Path.IsPrefix p q) (hΩa : Ω.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ w d', EnvRead Ω' q w ∧ w.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d' :=
  hw.return_target_outside hback hp hq hv hn hΩa hD hΩw

theorem Env.returnReservedTransport {D Δ} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {parent loan source returned : Value} {p₀ p c₀ c : BC.Value} {edge : PathElem}
    (hb : EnvRead Ω π_b parent) (hl : EnvRead Ω π_l loan)
    (hparent : parent.reservedDescriptor = none)
    (hchild : ∀ e, parent.childAt e = if e = edge then some source else none)
    (hloan : loan.reservedDescriptor = none) (hleaf : ∀ e, loan.childAt e = none)
    (hdisj : Path.Disjoint π_l π_b)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none p₀ p c₀ c ηr₃) Ω₁)
    (hwl : EnvWrite Ω₁ π_l returned Ω₂)
    (hdb : BC.Subtype D Δ.toBC Γ ∅ (.deadMutBorrow none p₀ p c₀ c ηr₃ : Value).toBC parent.toBC)
    (hdl : BC.Subtype D Δ.toBC Γ ∅ returned.toBC loan.toBC)
    (hrecords : List.Forall₂ (ReservedRecord.Rel D Δ Γ)
      source.reservedRecords returned.reservedRecords)
    (hΩa : Ω.AnnotationsWf D Δ.toBC)
    (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ)
    (hΩ₁w : ∀ q ∈ Ω₁.bindings, q.2.WeakWellFormed D Δ) (hD : D.WellFormed) :
    Env.ReservedEndpointTransport D Δ Γ Ω Ω₂ := by
  have hl₁ := (hwb.read_disjoint hdisj.symm).mpr hl
  have hc : parent.childAt edge = some source := by simp only [hchild, ite_true]
  constructor
  · intro π v d hr hv
    rcases hwl.read_cases hr with ⟨hp, hmid⟩ | ⟨Q, rfl, hnew⟩ |
      ⟨Q, hπ, hn, mid, hmid, hwrite⟩
    · obtain ⟨v₀, d₀, hr₀, hd₀, hrel⟩ := hwb.return_clear_origin hdb hb hmid hv hΩa hD hΩw
      exact ⟨π, v₀, d₀, hr₀, hd₀, hrel⟩
    · obtain ⟨Q₀, v₀, d₀, hr₀, hd₀, hrel, htrace⟩ :=
        Value.reservedRecords_origin hrecords hnew hv
      have hs₀ := hb.append (Read.cons_iff.mpr ⟨source, hc, hr₀⟩)
      exact ⟨π_b ++ (edge :: Q₀), v₀, d₀, hs₀, hd₀,
        ReservedDescriptor.RelR.of_steps_weak hD
          (fun hcur => (EnvRead.weakWellFormed_of_bindings hΩw hs₀).reservedCurrent hd₀ hcur)
          hrel⟩
    · have hlocal : Read mid Q loan := by
        rw [hπ] at hl₁
        obtain ⟨w, hw, hi⟩ := hl₁.split
        have he := hw.det hmid
        subst w
        exact hi
      have hrel := hwrite.reserved_types hdl hlocal hn (hΩ₁a hmid) hD
        (EnvRead.weakWellFormed_of_bindings hΩ₁w hmid)
      rw [hv] at hrel
      obtain ⟨d₁, hd₁, hrel₁⟩ := Option.types_right hrel
      obtain ⟨v₀, d₀, hr₀, hd₀, hrel₀⟩ := hwb.return_clear_origin hdb hb hmid hd₁ hΩa hD hΩw
      exact ⟨π, v₀, d₀, hr₀, hd₀, hrel₀.trans_types hrel₁⟩
  · intro π v d hr hv
    by_cases hp : Path.IsPrefix π_b π
    · obtain ⟨S, hS⟩ := hp.2
      have he : π = ⟨π_b.pos, π_b.projs ++ S⟩ := by
        have hpos := hp.1.symm
        cases π
        simp_all
      subst π
      obtain ⟨w, hw, hi⟩ := hr.split
      have he : w = parent := hw.det hb
      subst w
      cases S with
      | nil =>
          have he := hi.det (.base rfl rfl)
          subst v
          rw [hparent] at hv
          cases hv
      | cons e Q =>
          obtain ⟨w, hw, hread⟩ := Read.cons_iff.mp hi
          rw [hchild e] at hw
          by_cases he : e = edge
          · subst e
            simp only [ite_true, Option.some.injEq] at hw
            subst w
            obtain ⟨Q', v', d', hr', hd', hrel, htrace⟩ :=
              Value.reservedRecords_target hrecords hread hv
            exact ⟨π_l ++ Q', v', d', hwl.read_written.append hr', hd',
              ReservedDescriptor.RelR.of_steps_weak hD
                (fun hcur => (EnvRead.weakWellFormed_of_bindings hΩw hr).reservedCurrent hv hcur)
                hrel⟩
          · simp only [if_neg he, reduceCtorEq] at hw
    · obtain ⟨v₁, d₁, hr₁, hd₁, hrel₀⟩ := hwb.return_target_outside hdb hb hr hv hp hΩa hD hΩw
      have hn := hl₁.return_leaf_not_prefix hleaf hloan hr₁ hd₁
      obtain ⟨v₂, d₂, hr₂, hd₂, hrel₁⟩ := hwl.return_target_outside hdl hl₁ hr₁ hd₁ hn hΩ₁a hD hΩ₁w
      exact ⟨π, v₂, d₂, hr₂, hd₂, hrel₀.trans_types hrel₁⟩

end BorrowCheck.LLBCA

end
