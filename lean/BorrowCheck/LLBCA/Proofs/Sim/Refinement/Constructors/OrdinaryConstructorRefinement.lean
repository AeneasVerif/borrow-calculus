module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.OrdinaryObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback

@[expose] public section

namespace BorrowCheck.BC

private theorem SharedSubtype.merge_borrow_current
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Option Lifetime} {b : Lifetime}
    {source f old new : Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hl : LftLive Γ b)
    (ho : SharedSubtype D Δ Γ source (.mutBorrow (some b) f old))
    (hn : SharedSubtype D Δ Γ source (.resBorrow a new (some b) f)) :
    SharedSubtype D Δ Γ source (.mutBorrow (some b) f new) := by
  obtain ⟨c, hc, hs, rebuild⟩ := hn.resBorrow_initial_projection hw hl
  obtain ⟨β, p, c', he, hsource, hβ, hp, hcurrent⟩ := ho.mutBorrow_source_view hD hw hl
  have heq : some c' = some c := by
    simpa only [he, Value.borrowCurrent] using (accessHead_borrowCurrent source).trans hc
  cases Option.some.inj heq
  exact .transRule hsource (.mutBorrow rfl rfl hβ hp hs)

private theorem Subtype.cons_adt_components
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {n : Nat} {sargs fields args : List Value} {as : List (Option Lifetime)}
    (hD : D.WellFormed) (hw : (Value.cons T n sargs fields).WellFormed D Δ)
    (h : Subtype D Δ Γ Α (.cons T n sargs fields) (.adt T as args)) :
    ∃ Td, D.HasTypeDecl T Td ∧ as.length = Td.lifetimes.length ∧
      ∃ hlenτ : sargs.length = args.length,
        (∀ i (hi : i < sargs.length), Compat D sargs[i] args[i]) ∧
        n < Td.constructors.length ∧
        ∃ hlen : fields.length = (Td.fieldTypes n as args).length,
          ∀ i (hi : i < fields.length), Subtype D Δ Γ Α fields[i] (Td.fieldTypes n as args)[i] := by
  cases h.toTransFree hD hw with
  | consAdt hv ht hd hα hτ hcomp hn hfield hlen hi =>
      cases hv; cases ht
      subst hfield
      exact ⟨_, hd, hα, hτ, hcomp, hn, hlen, fun i hi' => (hi i hi').toSubtype⟩
  | refl he => cases he
  | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resLoan hv | resBorrow hv
  | resLoanLeft hv | resBorrowLeft hv | shrLoanSubsumed hv | box hv | tuple hv
  | mutLoanDeadLeft hv | shrLoanDeadLeft hv | adt hv | adtStruct hv | adtStructAdt hv => cases hv
  | resLoanRight ht | resBorrowRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
  | bot hv ht | mutLoanRight hv ht | mutLoanSame hv ht | shrLoanRight hv ht | cons hv ht => cases ht

theorem SourceConstructorRefines.reverse_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {old new : Value}
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) (hl : old.AllValidLifetimes Γ)
    (h : SourceConstructorRefines D Γ old new) (hs : SharedSubtype D Δ Γ old new)
    (hg : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ old) :
    Subtype D Δ Γ Α old new := by
  classical
  by_cases he : new = old
  · exact .refl he.symm
  have hnw := (hs.wellFormed_iff hD).mp hw
  cases old with
  | lit | var | bot => exact (he (h.eq_of_opaque trivial)).elim
  | box c =>
      obtain ⟨d, rfl, hc⟩ := h.box_inv
      obtain ⟨c', heq, hs'⟩ := hs.box_source (by intros; simp) (by intros; simp) (by intros; simp)
      cases heq
      have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
        rcases hg with hg | hg
        · left
          simpa only [ConstructorRefines] using hg
        · exact .inr hg.box
      exact .box rfl rfl (hc.reverse_subtype hD (Value.WellFormed.box_iff.mp hw) hl hs' hguard)
  | mutBorrow a p c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
          obtain ⟨d, rfl, hc⟩ := h.mutBorrow_inv
          obtain ⟨current, heq, hs'⟩ := hs.borrowCurrent hl.1
          simp only [Value.borrowCurrent] at heq
          cases Option.some.inj heq
          have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              exact .inl hg.2.2
            · exact .inr (hg.mutBorrow hl)
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (hc.reverse_subtype hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hl.2.2 hs' hguard)
  | shrBorrow a c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
          obtain ⟨d, rfl, hc⟩ := h.shrBorrow_inv
          obtain ⟨a', c', heq, hα, hs'⟩ := hs.shrBorrow_source hl.1
            (by intros; simp) (by intros; simp) (by intros; simp)
          cases heq
          exact .shrBorrow rfl rfl (.refl rfl) hs'
  | mutLoan a c =>
      cases a with
      | some a => exact (he (h.eq_of_opaque trivial)).elim
      | none =>
          obtain ⟨d, rfl, hc⟩ := h.mutLoan_none_inv
          have hs' : SharedSubtype D Δ Γ c d :=
            .transRule (.mutLoanRight rfl rfl (.refl rfl))
              (.transRule hs (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · left
              simpa only [ConstructorRefines] using hg
            · exact .inr (hg.mono (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          exact .mutLoan rfl rfl (.refl rfl)
            (hc.reverse_subtype hD (Value.WellFormed.mutLoan_iff.mp hw) hl.2 hs' hguard)
  | shrLoan a c =>
      obtain ⟨d, rfl, hc⟩ := h.shrLoan_inv
      have hs' : SharedSubtype D Δ Γ c d :=
        .transRule (.shrLoanRight rfl rfl (.refl rfl))
          (.transRule hs (.shrLoanLeft rfl rfl (.refl rfl)))
      have hguard : ConstructorRefines D c d ∨ AccessCoherent D Δ Γ c := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl hg.2
        · exact .inr (hg.mono (.shrLoanLeft rfl rfl (.refl rfl)))
      exact .shrLoan rfl rfl (.refl rfl)
        (hc.reverse_subtype hD (Value.WellFormed.shrLoan_iff.mp hw) hl.2 hs' hguard)
  | resLoan a p c b f =>
      cases b with
      | some b =>
          cases a with
          | none => exact (he (h.eq_of_opaque trivial)).elim
          | some a =>
              obtain ⟨d, rfl, hc⟩ := h.resLoan_some_inv
              rcases hg with hg | hg
              · exact (he (hg.eq_of_not_head (by
                  simp only [Value.ConstructorHead, Value.ObservationHead, not_false_eq_true]))).elim
              · obtain ⟨ha, hb, hp, hcurrent, hf⟩ :=
                  hs.live_reserved_current hl.1 (fun hd => hd.not_live hl.2.1)
                exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
                  (hc.reverse_subtype hD (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1
                    hl.2.2.2.1 hcurrent (.inr (hg.resLoan_current hl))) (.refl rfl)
      | none =>
          obtain ⟨d, rfl, hc⟩ := h.resLoan_none_inv
          have hp : InitialLoanPath Γ (.resLoan a p c none f) f := .resLoan rfl .empty (.refl rfl)
          have hn : SharedSubtype D Δ Γ (.resLoan a p c none f) d :=
            .transRule hs ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hnw)
          have hfw := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2
          have hchild : SharedSubtype D Δ Γ f d ∧
              (ConstructorRefines D f d ∨ AccessCoherent D Δ Γ f) := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              have hlegacy := hg.2.2.2
              exact ⟨hlegacy.project_loan_path hD hfw hl.2.2.2.2 hp hw (.refl rfl) hn,
                .inl hlegacy⟩
            · exact ⟨hp.project_coherent_view hw hl hg hn, .inr (hg.mono (hp.toShared hw))⟩
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
            (hc.reverse_subtype hD hfw hl.2.2.2.2 hchild.1 hchild.2)
  | resBorrow a p b f =>
      cases b with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some b =>
          obtain ⟨q, rfl, hc⟩ := h.resBorrow_some_inv
          obtain ⟨ha, hb, hf, hs'⟩ := hs.resBorrow_components hl.2.1
          have hguard : ConstructorRefines D p q ∨ AccessCoherent D Δ Γ p := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              exact .inl hg.2.2.2
            · cases a with
              | some a =>
                  have hlegacy := h.resBorrow_live_legacy
                  rw [ConstructorRefines] at hlegacy
                  exact .inl hlegacy.2.2.2
              | none =>
                  have hmb : AccessCoherent D Δ Γ (.mutBorrow (some b) f p) :=
                    hg.mono (.resBorrowActivate rfl rfl .empty)
                  exact .inr (hmb.mutBorrow ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩)
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (hc.reverse_subtype hD (Value.WellFormed.resBorrow_iff.mp hw).2.1 hl.2.2.1 hs' hguard)
            (.refl rfl)
  | tuple vs =>
      obtain ⟨ws, rfl, hlen, hfields⟩ := h.tuple_inv
      obtain ⟨vs', heq, hlen', hsubs⟩ := hs.tuple_source (by intros; simp) (by intros; simp) (by intros; simp)
      cases heq
      refine .tuple rfl rfl hlen ?_
      intro i hi
      have hi' : i < ws.length := by omega
      have hguard : ConstructorRefines D vs[i] ws[i] ∨ AccessCoherent D Δ Γ vs[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2 i hi' hi)
        · exact .inr (hg.tuple_field hi hl)
      exact (hfields i hi hi').reverse_subtype hD
        ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hi))
        (Values.AllValidLifetimes.getElem hl i hi) (hsubs i hi) hguard
  | cons T n args vs =>
      obtain ⟨ws, rfl, hlen, hfields⟩ := h.cons_inv
      obtain ⟨_, _, hargs, hsubs⟩ := hs.cons_components hD hw
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen ?_
      intro i hi
      have hi' : i < ws.length := by omega
      have hguard : ConstructorRefines D vs[i] ws[i] ∨ AccessCoherent D Δ Γ vs[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2.2.2.2 i hi' hi)
        · exact .inr (hg.cons_field hi hl)
      exact (hfields i hi hi').reverse_subtype hD
        ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
        (Values.AllValidLifetimes.getElem hl i hi) (hsubs.get hi hi') hguard
  | adt T as args =>
      rcases h.adt_inv with heq | ⟨n, fields, Td, heq, hT, hn, hlen, hfields⟩
      · exact (he heq).elim
      · subst new
        obtain ⟨_, Td', hT', hone, hn0, hargs, hsubs⟩ := hs.folded_cons_components hD hw
        cases hT.unique hT'
        subst n
        have hα : as.length = Td.lifetimes.length := by
          obtain ⟨⟨Td', hT', hα, hτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
          cases hT.unique hT'
          exact hα.symm
        have hnorm : SharedSubtype D Δ Γ (.adt T as args) (.cons T 0 args (Td.fieldTypes 0 as args)) :=
          .adtStruct rfl rfl hT hα hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
        have hnormLive := ((ConstructorRefines.fold (c := 0) hT (by omega)).initial_support hD hw).1 Γ hl
        refine .adtStruct rfl rfl hT hα hone rfl (fun _ _ => .refl rfl) rfl hlen ?_
        intro i hi
        have hi' : i < fields.length := by omega
        have hguard : ConstructorRefines D (Td.fieldTypes 0 as args)[i] fields[i] ∨
            AccessCoherent D Δ Γ (Td.fieldTypes 0 as args)[i] := by
          rcases hg with hg | hg
          · rw [ConstructorRefines] at hg
            obtain ⟨_, _, Td', hT', hn', hlen', hf⟩ := hg
            cases hT.unique hT'
            exact .inl (hf i hi' hi)
          · exact .inr (AccessCoherent.cons_field hi (hg.mono hnorm) hnormLive)
        exact (hfields i hi hi').reverse_subtype hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw i hi)
          (Values.AllValidLifetimes.getElem hnormLive i hi) (hsubs.get hi hi') hguard
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi')
      omega

set_option maxRecDepth 4096 in
theorem SourceConstructorRefines.refine_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {source base target : Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hlb : base.AllValidLifetimes Γ)
    (hcf : SourceConstructorRefines D Γ base target)
    (htype : Subtype D Δ Γ Α source base) (hs : SharedSubtype D Δ Γ source target)
    (hg : ConstructorRefines D base target ∨ AccessCoherent D Δ Γ source) :
    Subtype D Δ Γ Α source target := by
  classical
  by_cases he : target = base
  · subst target
    exact htype
  have hbw := (htype.wellFormed_iff hD).mp hw
  have htw := (hs.wellFormed_iff hD).mp hw
  cases htype.toTransFree hD hw with
  | refl heq =>
      subst heq
      exact hcf.reverse_subtype hD hw hl hs hg
  | box hv ht hi =>
      subst hv; subst ht
      rename_i child old
      obtain ⟨new, rfl, hc⟩ := hcf.box_inv
      obtain ⟨child', heq, hnew⟩ := hs.box_source (by intros; simp) (by intros; simp) (by intros; simp)
      cases heq
      simp only [Value.AllValidLifetimes] at hl hlb
      have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ child := by
        rcases hg with hg | hg
        · exact .inl (by simpa only [ConstructorRefines] using hg)
        · exact .inr hg.box
      exact .box rfl rfl (hc.refine_subtype hD (Value.WellFormed.box_iff.mp hw)
        hl hlb hi.toSubtype hnew hguard)
  | mutBorrow hv ht ha hp hi =>
      subst hv; subst ht
      rename_i a b p p' c old
      cases b with
      | none => exact (he (hcf.eq_of_opaque trivial)).elim
      | some b =>
          obtain ⟨new, rfl, hc⟩ := hcf.mutBorrow_inv
          obtain ⟨current, heq, hnew⟩ := hs.borrowCurrent hlb.1
          simp only [Value.borrowCurrent] at heq
          cases Option.some.inj heq
          have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              exact .inl hg.2.2
            · cases a with
              | none => exact ((LftDead.empty.leDead ha).not_live hlb.1).elim
              | some a => exact .inr (hg.mutBorrow hl)
          exact .mutBorrow rfl rfl ha hp.toSubtype
            (hc.refine_subtype hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2
              hl.2.2 hlb.2.2 hi.toSubtype hnew hguard)
  | shrBorrow hv ht ha hi =>
      subst hv; subst ht
      rename_i a b c old
      cases b with
      | none => exact (he (hcf.eq_of_opaque trivial)).elim
      | some b =>
          obtain ⟨new, rfl, hc⟩ := hcf.shrBorrow_inv
          obtain ⟨a', c', heq, hα, hnew⟩ := hs.shrBorrow_source hlb.1
            (by intros; simp) (by intros; simp) (by intros; simp)
          cases heq
          exact .shrBorrow rfl rfl ha hnew
  | mutLoan hv ht ha hi =>
      subst hv; subst ht
      rename_i a b c old
      cases b with
      | some b => exact (he (hcf.eq_of_opaque trivial)).elim
      | none =>
          obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
          have hd := LftDead.empty.leDead ha
          have hnew : SharedSubtype D Δ Γ c new :=
            .transRule (.mutLoanRight rfl rfl (.refl rfl))
              (.transRule hs (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ c := by
            rcases hg with hg | hg
            · exact .inl (by simpa only [ConstructorRefines] using hg)
            · exact .inr (hg.mono (.mutLoanDeadLeft rfl rfl hd (.refl rfl)))
          exact .mutLoan rfl rfl ha (hc.refine_subtype hD (Value.WellFormed.mutLoan_iff.mp hw)
            hl.2 hlb.2 hi.toSubtype hnew hguard)
  | shrLoan hv ht ha hi =>
      subst hv; subst ht
      rename_i a b c old
      obtain ⟨new, rfl, hc⟩ := hcf.shrLoan_inv
      have hnew : SharedSubtype D Δ Γ c new :=
        .transRule (.shrLoanRight rfl rfl (.refl rfl))
          (.transRule hs (.shrLoanLeft rfl rfl (.refl rfl)))
      have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ c := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl hg.2
        · exact .inr (hg.mono (.shrLoanLeft rfl rfl (.refl rfl)))
      exact .shrLoan rfl rfl ha (hc.refine_subtype hD (Value.WellFormed.shrLoan_iff.mp hw)
        hl.2 hlb.2 hi.toSubtype hnew hguard)
  | mutLoanDeadLeft hv ht hd hi =>
      subst hv; subst ht
      rename_i a child
      have hnew := SharedSubtype.transRule (.mutLoanRight rfl rfl (.refl rfl)) hs
      have hguard : ConstructorRefines D base target ∨ AccessCoherent D Δ Γ child := by
        rcases hg with hg | hg
        · exact .inl hg
        · exact .inr (hg.mono (.mutLoanDeadLeft rfl rfl hd (.refl rfl)))
      exact .mutLoanDeadLeft rfl rfl hd
        (hcf.refine_subtype hD (Value.WellFormed.mutLoan_iff.mp hw) hl.2 hlb hi.toSubtype hnew hguard)
  | shrLoanDeadLeft hv ht hd hi =>
      subst hv; subst ht
      rename_i a child
      have hnew := SharedSubtype.transRule (.shrLoanRight rfl rfl (.refl rfl)) hs
      have hguard : ConstructorRefines D base target ∨ AccessCoherent D Δ Γ child := by
        rcases hg with hg | hg
        · exact .inl hg
        · exact .inr (hg.mono (.shrLoanLeft rfl rfl (.refl rfl)))
      exact .shrLoanDeadLeft rfl rfl hd
        (hcf.refine_subtype hD (Value.WellFormed.shrLoan_iff.mp hw) hl.2 hlb hi.toSubtype hnew hguard)
  | shrLoanSubsumed hv ht hm ha hi =>
      subst hv; subst ht
      rename_i a b child
      have hnew := SharedSubtype.transRule (.shrLoanRight rfl rfl (.refl rfl)) hs
      have hguard : ConstructorRefines D base target ∨ AccessCoherent D Δ Γ child := by
        rcases hg with hg | hg
        · exact .inl hg
        · exact .inr (hg.mono (.shrLoanLeft rfl rfl (.refl rfl)))
      exact .shrLoanSubsumed rfl rfl hm ha
        (hcf.refine_subtype hD (Value.WellFormed.shrLoan_iff.mp hw) hl.2 hlb hi.toSubtype hnew hguard)
  | resLoanLeft hv hpc hcf₀ hf hi =>
      subst hv
      rename_i a b p c f
      have hfw := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2
      have hforward : Subtype D Δ Γ Α (.resLoan a p c b f) (.mutLoan b f) :=
        (SubtypeTF.resLoanLeft rfl hpc hcf₀ hf (.refl rfl)).toSubtype
      have hbdead : LftDead Γ b := by
        cases b with
        | none => exact .empty
        | some b =>
            have hinnerW : (Value.mutLoan (some b) f).WellFormed D Δ :=
              Value.WellFormed.mutLoan_iff.mpr hfw
            rcases hg with hg | hg
            · have hd := (hi.toSubtype.toShared hD hinnerW).constructor_mutLoan_dead
                rfl hlb (hg.head_of_ne he)
              exact hd
            · obtain ⟨depth, hdepth⟩ := hcf.sourceDepth_of_ne he
              have hinnerC : AccessCoherent D Δ Γ (.mutLoan (some b) f) :=
                hg.mono (hforward.toShared hD hw)
              have hd := (hi.toSubtype.toShared hD hinnerW).sourceDepth hD hinnerW
                ⟨hl.2.1, hl.2.2.2.2⟩ hlb hinnerC hdepth
              simp only [Value.sourceDepth, reduceCtorEq] at hd
      cases b with
      | some b => exact (hbdead.not_live hl.2.1).elim
      | none =>
          have hp : InitialLoanPath Γ (.resLoan a p c none f) f := .resLoan rfl .empty (.refl rfl)
          have hft : Subtype D Δ Γ Α f base := .trans (.mutLoanSame rfl rfl (.refl rfl)) hi.toSubtype
          have hnew : SharedSubtype D Δ Γ f target ∧
              (ConstructorRefines D base target ∨ AccessCoherent D Δ Γ f) := by
            rcases hg with hg | hg
            · exact ⟨hg.project_loan_path hD hbw hlb hp hw (hft.toShared hD hfw) hs, .inl hg⟩
            · exact ⟨hp.project_coherent_view hw hl hg hs, .inr (hg.mono (hp.toShared hw))⟩
          exact .trans (.trans hforward (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
            (hcf.refine_subtype hD hfw hl.2.2.2.2 hlb hft hnew.1 hnew.2)
  | resBorrowLeft hv hd hi =>
      subst hv
      rename_i a b p f
      have hpos : 0 < sizeOf a := by
        cases a with
        | none => simp
        | some a => simp; omega
      have hforward : Subtype D Δ Γ Α (.resBorrow a p b f) (.mutBorrow b f p) :=
        .resBorrowActivate rfl rfl hd
      have hiw := (hforward.wellFormed_iff hD).mp hw
      have hil : (Value.mutBorrow b f p).AllValidLifetimes Γ := ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩
      have hnew := SharedSubtype.transRule (.resBorrowDeadRight rfl rfl hd) hs
      have hguard : ConstructorRefines D base target ∨ AccessCoherent D Δ Γ (.mutBorrow b f p) := by
        rcases hg with hg | hg
        · exact .inl hg
        · exact .inr (hg.mono (hforward.toShared hD hw))
      exact .trans hforward (hcf.refine_subtype hD hiw hil hlb hi.toSubtype hnew hguard)
  | bot hv ht hf hcomp =>
      subst ht
      exact (he (hcf.eq_of_opaque trivial)).elim
  | mutBorrowDeadRight ht hd hf hp hcomp =>
      subst ht
      rename_i a p c
      cases a with
      | none => exact (he (hcf.eq_of_opaque trivial)).elim
      | some a => exact (hd.not_live hlb.1).elim
  | shrBorrowDeadRight ht hd hf hcomp =>
      subst ht
      rename_i a c
      cases a with
      | none => exact (he (hcf.eq_of_opaque trivial)).elim
      | some a => exact (hd.not_live hlb.1).elim
  | mutLoanRight hv ht hi hf | mutLoanSame hv ht hi =>
      subst hv; subst ht
      rename_i a old
      cases a with
      | some a => exact (he (hcf.eq_of_opaque trivial)).elim
      | none =>
          obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
          have hOld : Subtype D Δ Γ Α source old :=
            .trans htype (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
          have hnew : SharedSubtype D Δ Γ source new :=
            .transRule hs (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
          have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ source := by
            rcases hg with hg | hg
            · exact .inl (by simpa only [ConstructorRefines] using hg)
            · exact .inr hg
          exact .mutLoanSame rfl rfl (hc.refine_subtype hD hw hl hlb.2 hOld hnew hguard)
  | shrLoanRight hv ht hi =>
      subst hv; subst ht
      rename_i a old
      obtain ⟨new, rfl, hc⟩ := hcf.shrLoan_inv
      have hnew := SharedSubtype.transRule hs (.shrLoanLeft rfl rfl (.refl rfl))
      have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ source := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl hg.2
        · exact .inr hg
      exact .shrLoanRight rfl rfl (hc.refine_subtype hD hw hl hlb.2 hi.toSubtype hnew hguard)
  | resLoanRight ht hd hp hf hi =>
      subst ht
      rename_i a b p c old
      cases a with
      | some a => exact (hd.not_live hlb.1).elim
      | none =>
          cases b with
          | some b => exact (he (hcf.eq_of_opaque trivial)).elim
          | none =>
              obtain ⟨new, rfl, hc⟩ := hcf.resLoan_none_inv
              have hOld : Subtype D Δ Γ Α source old :=
                .trans hi.toSubtype (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hnew : SharedSubtype D Δ Γ source new :=
                .transRule hs ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared htw)
              have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ source := by
                rcases hg with hg | hg
                · rw [ConstructorRefines] at hg
                  exact .inl hg.2.2.2
                · exact .inr hg
              have hresult := hc.refine_subtype hD hw hl hlb.2.2.2.2 hOld hnew hguard
              have hh := Value.WellFormed.resLoan_iff.mp htw
              exact .trans (.mutLoanSame rfl rfl hresult)
                (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
  | resBorrowRight ht hi =>
      subst ht
      rename_i a b old f
      have hpos : 0 < sizeOf a := by
        cases a with
        | none => simp
        | some a => simp; omega
      cases b with
      | none => exact (he (hcf.eq_of_opaque trivial)).elim
      | some b =>
          obtain ⟨new, rfl, hc⟩ := hcf.resBorrow_some_inv
          have hnew := (hi.toSubtype.toShared hD hw).merge_borrow_current hD hw hlb.2.1 hs
          have hguard : ConstructorRefines D (.mutBorrow (some b) f old) (.mutBorrow (some b) f new) ∨
              AccessCoherent D Δ Γ source := by
            rcases hg with hg | hg
            · rw [ConstructorRefines] at hg
              left
              rw [ConstructorRefines]
              exact ⟨rfl, rfl, hg.2.2.2⟩
            · exact .inr hg
          have hOldLive : (Value.mutBorrow (some b) f old).AllValidLifetimes Γ :=
            ⟨hlb.2.1, hlb.2.2.2, hlb.2.2.1⟩
          have hresult := (SourceConstructorRefines.mutBorrow (a := b) (p := f) hc).refine_subtype hD hw hl
            hOldLive hi.toSubtype hnew hguard
          exact .trans hresult (.trans (.resBorrowDeadRight rfl rfl .empty)
            (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | resLoan hv ht ha hb hp hc hf =>
      subst hv; subst ht
      rename_i a a' b b' p p' c old f oldf
      cases b' with
      | some b' =>
          cases a' with
          | none => exact (he (hcf.eq_of_opaque trivial)).elim
          | some a' =>
              obtain ⟨new, rfl, hcurrent⟩ := hcf.resLoan_some_inv
              rcases hg with hg | hg
              · exact (he (hg.eq_of_not_head (by
                  simp only [Value.ConstructorHead, Value.ObservationHead, not_false_eq_true]))).elim
              · cases b with
                | none =>
                    obtain rfl := hg.resLoan_empty_observer hl
                    exact ((LftDead.empty.leDead ha).not_live hlb.1).elim
                | some b =>
                    have hbn : ¬ LftDead Γ (some b) := fun hd => hd.not_live hl.2.1
                    obtain ⟨ha', hb', hp', hc', hf'⟩ := hs.live_reserved_current hlb.1 hbn
                    cases a with
                    | none => exact ((LftDead.empty.leDead ha).not_live hlb.1).elim
                    | some a =>
                        exact .resLoan rfl rfl ha hb hp.toSubtype
                          (hcurrent.refine_subtype hD (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1
                            hl.2.2.2.1 hlb.2.2.2.1 hc.toSubtype hc' (.inr (hg.resLoan_current hl)))
                          hf.toSubtype
      | none =>
          have hbdead := LftDead.empty.leDead hb
          cases b with
          | some b => exact (hbdead.not_live hl.2.1).elim
          | none =>
              obtain ⟨new, rfl, hfuture⟩ := hcf.resLoan_none_inv
              have hpath : InitialLoanPath Γ (.resLoan a p c none f) f := .resLoan rfl .empty (.refl rfl)
              have hnew : SharedSubtype D Δ Γ (.resLoan a p c none f) new :=
                .transRule hs ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared htw)
              have hfw := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2
              have hchild : SharedSubtype D Δ Γ f new ∧
                  (ConstructorRefines D oldf new ∨ AccessCoherent D Δ Γ f) := by
                rcases hg with hg | hg
                · rw [ConstructorRefines] at hg
                  have hlegacy := hg.2.2.2
                  exact ⟨hlegacy.project_loan_path hD
                    (Value.WellFormed.resLoan_iff.mp hbw).2.2.2.2 hlb.2.2.2.2 hpath hw
                    (hf.toSubtype.toShared hD hfw) hnew, .inl hlegacy⟩
                · exact ⟨hpath.project_coherent_view hw hl hg hnew, .inr (hg.mono (hpath.toShared hw))⟩
              exact .resLoan rfl rfl ha hb hp.toSubtype hc.toSubtype
                (hfuture.refine_subtype hD hfw hl.2.2.2.2 hlb.2.2.2.2 hf.toSubtype hchild.1 hchild.2)
  | resBorrow hv ht ha hb hp hf =>
      subst hv; subst ht
      rename_i a a' b b' p old f f'
      cases b' with
      | none => exact (he (hcf.eq_of_opaque trivial)).elim
      | some b' =>
          obtain ⟨new, rfl, hcurrent⟩ := hcf.resBorrow_some_inv
          obtain ⟨ha', hb', hf', hnew⟩ := hs.resBorrow_components hlb.2.1
          cases b with
          | none => exact ((LftDead.empty.leDead hb).not_live hlb.2.1).elim
          | some b =>
              have hguard : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ p := by
                rcases hg with hg | hg
                · rw [ConstructorRefines] at hg
                  exact .inl hg.2.2.2
                · cases a' with
                  | some a' =>
                      have hlegacy := hcf.resBorrow_live_legacy
                      rw [ConstructorRefines] at hlegacy
                      exact .inl hlegacy.2.2.2
                  | none =>
                      have hadead := LftDead.empty.leDead ha
                      cases a with
                      | some a => exact (hadead.not_live hl.1).elim
                      | none =>
                          have hmb : AccessCoherent D Δ Γ (.mutBorrow (some b) f p) :=
                            hg.mono (.resBorrowActivate rfl rfl .empty)
                          exact .inr (hmb.mutBorrow ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩)
              exact .resBorrow rfl rfl ha hb
                (hcurrent.refine_subtype hD (Value.WellFormed.resBorrow_iff.mp hw).2.1
                  hl.2.2.1 hlb.2.2.1 hp.toSubtype hnew hguard) hf.toSubtype
  | tuple hv ht hlen hi =>
      subst hv; subst ht
      rename_i values types
      obtain ⟨new, rfl, hlen', hfields⟩ := hcf.tuple_inv
      obtain ⟨values', heq, hlenNew, hnew⟩ := hs.tuple_source
        (by intros; simp) (by intros; simp) (by intros; simp)
      cases heq
      refine .tuple rfl rfl (hlen.trans hlen') ?_
      intro i hiv
      have hit : i < types.length := by omega
      have hi' : i < new.length := by omega
      have hguard : ConstructorRefines D types[i] new[i] ∨ AccessCoherent D Δ Γ values[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2 i hi' hit)
        · exact .inr (hg.tuple_field hiv hl)
      exact (hfields i hit hi').refine_subtype hD
        ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiv))
        (Values.AllValidLifetimes.getElem hl i hiv) (Values.AllValidLifetimes.getElem hlb i hit)
        (hi i hiv).toSubtype (hnew i hiv) hguard
  | cons hv ht hlenτ hcompat hlen hi =>
      subst hv; subst ht
      rename_i T n sargs args values types
      obtain ⟨new, rfl, hlen', hfields⟩ := hcf.cons_inv
      obtain ⟨_, _, hargs, hnew⟩ := hs.cons_components hD hw
      refine .cons rfl rfl hlenτ hcompat (hlen.trans hlen') ?_
      intro i hiv
      have hit : i < types.length := by omega
      have hi' : i < new.length := by omega
      have hguard : ConstructorRefines D types[i] new[i] ∨ AccessCoherent D Δ Γ values[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2.2.2.2 i hi' hit)
        · exact .inr (hg.cons_field hiv hl)
      exact (hfields i hit hi').refine_subtype hD
        ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hiv))
        (Values.AllValidLifetimes.getElem hl i hiv) (Values.AllValidLifetimes.getElem hlb i hit)
        (hi i hiv).toSubtype (hnew.get hiv hi') hguard
  | consAdt hv ht hT hlenα hlenτ hcompat hn heq hlen hi =>
      subst hv; subst ht
      subst heq
      rename_i T Td n as sargs args values
      rcases hcf.adt_inv with heq | ⟨n', new, Td', heq, hT', hn', hlen', hfields⟩
      · exact (he heq).elim
      · subst target
        cases hT.unique hT'
        obtain ⟨_, hindex, hargs, hnew⟩ := hs.cons_components hD hw
        subst n'
        refine .cons rfl rfl hlenτ hcompat (hlen.trans hlen') ?_
        intro i hiv
        have hit : i < (Td.fieldTypes n as args).length := by omega
        have hi' : i < new.length := by omega
        have hguard : ConstructorRefines D (Td.fieldTypes n as args)[i] new[i] ∨
            AccessCoherent D Δ Γ values[i] := by
          rcases hg with hg | hg
          · rw [ConstructorRefines] at hg
            obtain ⟨_, _, Td', hT', hc', hlen'', hfield⟩ := hg
            cases hT.unique hT'
            exact .inl (hfield i hi' hit)
          · exact .inr (hg.cons_field hiv hl)
        have hfieldLive : (Td.fieldTypes n as args)[i].AllValidLifetimes Γ :=
          TypeDecl.fieldTypes_allLive hlb.1 hlb.2 _ (List.getElem_mem hit)
        exact (hfields i hit hi').refine_subtype hD
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hiv))
          (Values.AllValidLifetimes.getElem hl i hiv) hfieldLive
          (hi i hiv).toSubtype (hnew.get hiv hi') hguard
  | adtStruct hv ht hT hlenα hn hlenτ hcompat heq hlen hi =>
      subst hv; subst ht
      subst heq
      rename_i T Td as sargs args types
      obtain ⟨new, rfl, hlen', hfields⟩ := hcf.cons_inv
      obtain ⟨_, Td', hT', hone, hindex, hargs, hnew⟩ := hs.folded_cons_components hD hw
      cases hT.unique hT'
      have hnorm : SharedSubtype D Δ Γ (.adt T as sargs)
          (.cons T 0 sargs (Td.fieldTypes 0 as sargs)) :=
        .adtStruct rfl rfl hT hlenα hn rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
      have hnormLive := ((ConstructorRefines.fold (c := 0) hT (by omega)).initial_support hD hw).1 Γ hl
      refine .adtStruct rfl rfl hT hlenα hn hlenτ hcompat rfl (hlen.trans hlen') ?_
      intro i hiv
      have hit : i < types.length := by omega
      have hi' : i < new.length := by omega
      have hguard : ConstructorRefines D types[i] new[i] ∨
          AccessCoherent D Δ Γ (Td.fieldTypes 0 as sargs)[i] := by
        rcases hg with hg | hg
        · rw [ConstructorRefines] at hg
          exact .inl (hg.2.2.2.2 i hi' hit)
        · exact .inr (AccessCoherent.cons_field hiv (hg.mono hnorm) hnormLive)
      exact (hfields i hit hi').refine_subtype hD
        (TypeDecl.fieldTypes_wellFormed hD hT hw i hiv)
        (Values.AllValidLifetimes.getElem hnormLive i hiv)
        (Values.AllValidLifetimes.getElem hlb i hit) (hi i hiv).toSubtype (hnew.get hiv hi') hguard
  | adt hv ht hT hlenα hα hlenτ hτ | adtStructAdt hv ht hT hn hlenα hlenα' hlenτ hcompat hi =>
      subst hv; subst ht
      rename_i T Td as as' sargs args
      rcases hcf.adt_inv with heq | ⟨n, new, Td', heq, hT', hn', hlen', hfields⟩
      · exact (he heq).elim
      · subst target
        cases hT.unique hT'
        obtain ⟨_, Td', hT', hone, hn0, hargs, hnew⟩ := hs.folded_cons_components hD hw
        cases hT.unique hT'
        subst n
        have hαs : as.length = Td.lifetimes.length := by
          obtain ⟨⟨Td', hd, ha, hts⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
          cases hT.unique hd
          exact ha.symm
        have hfold : Subtype D Δ Γ Α (.cons T 0 sargs (Td.fieldTypes 0 as sargs)) (.adt T as sargs) :=
          (ConstructorRefines.fold (c := 0) hT (by omega)).subtype hD hw
        have hconW := (hfold.wellFormed_iff hD).mpr hw
        have hconBase := Subtype.trans hfold htype
        obtain ⟨Td', hT', hαs', hargsLen, hargsComp, hctor, hfieldsLen, hfieldTyped⟩ :=
          hconBase.cons_adt_components hD hconW
        cases hT.unique hT'
        have hexpand : Subtype D Δ Γ Α (.adt T as sargs) (.cons T 0 sargs (Td.fieldTypes 0 as sargs)) :=
          .adtStruct rfl rfl hT hαs hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
        have hnormLive := ((ConstructorRefines.fold (c := 0) hT (by omega)).initial_support hD hw).1 Γ hl
        apply Subtype.trans hexpand
        refine .cons rfl rfl hargsLen hargsComp (hfieldsLen.trans hlen') ?_
        intro i hiv
        have hit : i < (Td.fieldTypes 0 as' args).length := by omega
        have hi' : i < new.length := by omega
        have hguard : ConstructorRefines D (Td.fieldTypes 0 as' args)[i] new[i] ∨
            AccessCoherent D Δ Γ (Td.fieldTypes 0 as sargs)[i] := by
          rcases hg with hg | hg
          · rw [ConstructorRefines] at hg
            obtain ⟨_, _, Td', hT', hidx', hlen'', hfield⟩ := hg
            cases hT.unique hT'
            exact .inl (hfield i hi' hit)
          · exact .inr (AccessCoherent.cons_field hiv (hg.mono (hexpand.toShared hD hw)) hnormLive)
        have hfieldLive : (Td.fieldTypes 0 as' args)[i].AllValidLifetimes Γ :=
          TypeDecl.fieldTypes_allLive hlb.1 hlb.2 _ (List.getElem_mem hit)
        exact (hfields i hit hi').refine_subtype hD
          ((Value.WellFormed.cons_iff.mp hconW).2.2 _ (List.getElem_mem hiv))
          (Values.AllValidLifetimes.getElem hnormLive i hiv) hfieldLive
          (hfieldTyped i hiv) (hnew.get hiv hi') hguard
termination_by (sizeOf target, sizeOf source)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi')
      omega

end BorrowCheck.BC

end
