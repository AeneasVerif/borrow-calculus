module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross

@[expose] public section

/-!
# The covers across an outer ⊥-wrap along a loan spine (round 42)

Preparation of `Env.WalkOpen.walkKillCarry`'s KillCarry half (round m139A: the row
`Env.WalkOpen.walkCarry_m139A`) (`reports/bc3-w3-r41.md` §1, gap 3):
the copies along a loan-spine path (`Value.LoanSpineAlong false`) of the structural-path lemmas of
`ExitWrapCarry.lean`. `Value.forgettable_branch_lsp` also descends through the value-level loans
and conditionals the spine passes (fake mutable loans, shared loans, two-phase reserved loans,
conditionals; `BC.Forgettable.forgetHead`). A crossed two-phase reserved loan keeps its hard
initial lifetimes but not its content, so `Value.wrapAt_trackedNodes_lsp` asks that no node
strictly above the wrapped one on a forgettability-free prefix has a tracked hard initial lifetime
(`hcrossF`; the walk's consumer gets it from the frozen tracked family, `Env.WalkSpineOk`, and the
tracked-out set). Proof-only.
-/

namespace BorrowCheck.LLBCA

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

/-- `Value.forgettable_branch_ewc` along a loan spine. -/
theorem Value.forgettable_branch_lsp {G : BC.LftCtx} (hD : D.WellFormed) :
    ∀ (P : PathElems) {v v' nv u : Value} {T' : PathElems} {Α : BC.LftSet} {inside : Bool},
      v.LoanSpineAlong false P → v.WeakWellFormed D Δ → Write v P nv v' → Read v T' u →
      ¬ P <+: T' → ¬ T' <+: P → BC.Forgettable D Δ.toBC G Α inside v.toBC →
      ∃ R w, R ≠ [] ∧ R <+: T' ∧ Read v R w ∧ Read v' R w ∧
        ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w.toBC
  | [], _, _, _, _, _, _, _, _, _, _, _, hPT, _, _ => absurd (List.nil_prefix) hPT
  | _ :: _, _, _, _, _, [], _, _, _, _, _, _, _, hTP, _ => absurd (List.nil_prefix) hTP
  | e :: P, v, v', nv, u, e' :: T₀, Α, inside, hP, hwf, hw, hu, hPT, hTP, hf => by
      obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hu
      have hwfB := hwf.toBCWF
      cases hw with
      | base hp _ => cases hp
      | derefBox hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases e' with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD (.box .nil) hwfB hf
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_lsp hD P hP hwf hw'
                hcT
                (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.deref :: R, w, List.cons_ne_nil _ _, List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | derefMutBorrow hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases e' with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD (.mutBorrow .nil) hwfB hf
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ :=
                Value.forgettable_branch_lsp hD P hP hwf.2.1 hw' hcT
                  (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.deref :: R, w, List.cons_ne_nil _ _, List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | fieldTuple hv hget hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨he, rfl⟩ := hp
          obtain ⟨i, rfl⟩ : ∃ i, e = .field i := ⟨_, he⟩
          injection he with he
          subst he
          obtain ⟨x, hx, hPx⟩ := hP
          obtain rfl : x = _ := Option.some.inj (hx.symm.trans hget)
          cases e' with
          | field j' =>
              simp only [Value.childAt] at hc
              have hwfc : Value.WeakWellFormed D Δ c := Values.WeakWellFormed.get hwf hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD
                (.tuple (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩) .nil) hwfB hf
              by_cases hj : j' = i
              · subst hj
                obtain rfl : c = _ := Option.some.inj (hc.symm.trans hget)
                obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ :=
                  Value.forgettable_branch_lsp hD P hPx hwfc hw' hcT
                    (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                  (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
                refine ⟨.field j' :: R, w, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, hRT⟩, Read.cons_iff.mpr ⟨_, hc, hr⟩,
                  Read.cons_iff.mpr ⟨_, ?_, hr'⟩, hcov⟩
                simp only [Value.childAt]
                exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
              · refine ⟨[.field j'], c, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
                  Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩,
                  Read.cons_iff.mpr ⟨_, ?_, .base rfl rfl⟩, Α₁, in₁, hf₁⟩
                simp only [Value.childAt]
                rw [List.getElem?_set_ne (Ne.symm hj)]
                exact hc
          | _ => simp [Value.childAt] at hc
      | @fieldAdt _ _ _ _ _ T n cons αs? τs υs ηs ζ φ f _ _ hv hget hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases cons with
          | false => simp [Value.LoanSpineAlong] at hP
          | true =>
          obtain ⟨x, hx, hPx⟩ := hP
          obtain rfl : x = _ := Option.some.inj (hx.symm.trans hget)
          cases e' with
          | field j' =>
              simp only [Value.childAt] at hc
              have hwfc : Value.WeakWellFormed D Δ c := Values.WeakWellFormed.get hwf.2.1 hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD
                (.cons (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩) .nil) hwfB hf
              by_cases hj : j' = f
              · subst hj
                obtain rfl : c = _ := Option.some.inj (hc.symm.trans hget)
                obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_lsp hD _ hPx
                  hwfc hw' hcT (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                  (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
                refine ⟨.field j' :: R, w, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, hRT⟩, Read.cons_iff.mpr ⟨_, hc, hr⟩,
                  Read.cons_iff.mpr ⟨_, ?_, hr'⟩, hcov⟩
                simp only [Value.childAt]
                exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
              · refine ⟨[.field j'], c, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
                  Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩,
                  Read.cons_iff.mpr ⟨_, ?_, .base rfl rfl⟩, Α₁, in₁, hf₁⟩
                simp only [Value.childAt]
                rw [List.getElem?_set_ne (Ne.symm hj)]
                exact hc
          | _ => simp [Value.childAt] at hc
      | @fieldVariants _ _ _ _ _ T n τs υs V f _ _ hv hget hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨x, hx, hPx⟩ := hP
          obtain rfl : x = _ := Option.some.inj (hx.symm.trans hget)
          obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, hwfs⟩ := hwf
          have hnV : n < V.length := by
            obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hlenV
            omega
          cases e' with
          | field j' =>
              simp only [Value.childAt] at hc
              have hwfc : Value.WeakWellFormed D Δ c := Values.WeakWellFormed.get hwfs hc
              simp only [Value.toBC] at hf hwfB
              have hf₁ := BC.Forgettable.variants_fields hD hwfB hf (υs.map Value.toBC)
                (List.mem_set hnV _) c.toBC (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩)
              by_cases hj : j' = f
              · subst hj
                obtain rfl : c = _ := Option.some.inj (hc.symm.trans hget)
                obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_lsp hD _ hPx
                  hwfc hw' hcT (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                  (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
                refine ⟨.field j' :: R, w, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, hRT⟩, Read.cons_iff.mpr ⟨_, hc, hr⟩,
                  Read.cons_iff.mpr ⟨_, ?_, hr'⟩, hcov⟩
                simp only [Value.childAt]
                exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
              · refine ⟨[.field j'], c, List.cons_ne_nil _ _,
                  List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
                  Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩,
                  Read.cons_iff.mpr ⟨_, ?_, .base rfl rfl⟩, Α, inside, hf₁⟩
                simp only [Value.childAt]
                rw [List.getElem?_set_ne (Ne.symm hj)]
                exact hc
          | _ => simp [Value.childAt] at hc
      | fakeMutLoan hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases e' with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨-, hf₁, -⟩ := hf.forgetHead hD hwfB
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_lsp hD P hP
                (hwf.read (P := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)) hw' hcT
                (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.loan :: R, w, List.cons_ne_nil _ _, List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | @shrLoan _ _ _ vi _ vis ℓ α _ _ hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases e' with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hf₁ : ∃ (Α₁ : BC.LftSet) (in₁ : Bool),
                  BC.Forgettable D Δ.toBC G Α₁ in₁ vi.toBC := by
                cases vis with
                | true =>
                    simp only [Value.toBC] at hf hwfB
                    obtain ⟨-, hf₁, -⟩ := hf.forgetHead hD hwfB
                    exact ⟨_, _, hf₁⟩
                | false =>
                    simp only [Value.toBC] at hf
                    exact ⟨_, _, hf⟩
              obtain ⟨Α₁, in₁, hf₁⟩ := hf₁
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_lsp hD P hP
                (hwf.read (P := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)) hw' hcT
                (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.loan :: R, w, List.cons_ne_nil _ _, List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | @resLoan _ _ _ _ _ res vis ℓ α₀ β₀ α β τ_p τ_f τs _ _ hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases res with
          | false => simp [Value.LoanSpineAlong] at hP
          | true =>
          cases e' with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨⟨-, hf₁⟩, -⟩ := hf.forgetHead hD hwfB
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_lsp hD P hP
                (hwf.read (P := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)) hw' hcT
                (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.loan :: R, w, List.cons_ne_nil _ _, List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | @ifThenElse _ _ _ vi _ s b τ_i_0 τ _ _ hv hp hout hw' =>
          subst hv hout
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          cases e' with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hf₁ : ∃ (Α₁ : BC.LftSet) (in₁ : Bool),
                  BC.Forgettable D Δ.toBC G Α₁ in₁ vi.toBC := by
                cases b with
                | true =>
                    simp only [Value.toBC, if_true] at hf hwfB
                    exact ⟨_, _, (hf.forgetHead hD hwfB).1⟩
                | false =>
                    simp only [Value.toBC, Bool.false_eq_true, if_false] at hf hwfB
                    exact ⟨_, _, (hf.forgetHead hD hwfB).2⟩
              obtain ⟨Α₁, in₁, hf₁⟩ := hf₁
              obtain ⟨R, w, hR, hRT, hr, hr', hcov⟩ := Value.forgettable_branch_lsp hD P hP
                (hwf.read (P := [.ifThenElse]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)) hw' hcT
                (fun h' => hPT (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
                (fun h' => hTP (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)) hf₁
              exact ⟨.ifThenElse :: R, w, List.cons_ne_nil _ _,
                List.cons_prefix_cons.mpr ⟨rfl, hRT⟩,
                Read.cons_iff.mpr ⟨_, rfl, hr⟩, Read.cons_iff.mpr ⟨_, rfl, hr'⟩, hcov⟩
          | _ => simp [Value.childAt] at hc
      | var | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | bot | deadMutBorrow
      | deadShrBorrow | activatedResBorrow | activatedResLoan | cyclicResLoan =>
          simp_all [Value.LoanSpineAlong]


/-- `Value.wrapAt_trackedNodes_ewc` along a loan spine, given that no node strictly above the
    written one on a forgettability-free prefix has a tracked hard initial lifetime (`hcrossF`);
    round m191A: for any node `nd` written over `c` whose only child, at `bot`, is `c` behind a
    forgettability source, with no hard initial lifetime (the `⊥(some c)` of the outer wrap, the
    dead borrow `DMB(…, some c)` of a DEAD-RIGHT-F step). -/
theorem Value.insertAt_trackedNodes_m191A {G : BC.LftCtx} {F : Finset Lifetime} {f c nd f' : Value}
    {P : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ)
    (hP : f.LoanSpineAlong false P) (hrc : Read f P c) (hwP : Write f P nd f')
    (hkk : ∀ e c', nd.childAt e = some c' → e = .bot ∧ c' = c)
    (hhard : nd.hardInitLfts = ∅) (hsrc : ∀ T, ¬ nd.ForgetFreeAlong (.bot :: T))
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC := by
  intro T' u hu hff hob _
  rcases Write.read_back_insert hwP hkk hrc hu with ⟨rfl, rfl⟩ | ⟨T, rfl, -⟩ |
    ⟨hPT, x, hx, hxu⟩
  · obtain ⟨a, ha, -⟩ := hob
    rw [hhard] at ha
    exact absurd ha (Finset.notMem_empty a)
  · exact absurd (Value.forgetFreeAlong_append_read hff hwP.readback) (hsrc T)
  · have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e S h' => hPT ⟨e :: S, h'.symm⟩) hff
    rcases hxu with rfl | ⟨T, hT, hPe, hwx⟩
    · have hTP : ¬ T' <+: P := by
        rintro ⟨S, hS⟩
        cases S with
        | nil => exact hPT ⟨[], by simpa using hS.symm⟩
        | cons e S =>
            obtain ⟨a, ha, haF⟩ := hob
            exact hcrossF T' (e :: S) u hS.symm (List.cons_ne_nil _ _) hx hffs a ha haF
      refine ⟨hx, hffs, ?_⟩
      intro R₁ w Α inside hR hw₁ hf
      by_cases hRP : R₁ <+: P
      · obtain ⟨Pr, rfl⟩ := hRP
        obtain ⟨Tr, rfl⟩ := hR
        obtain ⟨w₀, w₀', hw₀, hwT, hwR⟩ := Write.split hwP
        obtain rfl := Read.det hw₀ hw₁
        obtain ⟨m, hm, hmT⟩ := Read.split hx
        obtain rfl := Read.det hm hw₁
        obtain ⟨R, w', -, hRT, -, hr', hcov⟩ := Value.forgettable_branch_lsp hD Pr
          (Value.LoanSpineAlong.read_suffix R₁ hP hw₁) (hwfv.read hw₁) hwT hmT
          (fun h' => hPT ((List.prefix_append_right_inj R₁).mpr h'))
          (fun h' => hTP ((List.prefix_append_right_inj R₁).mpr h')) hf
        exact ⟨R₁ ++ R, w', List.prefix_append _ _, (List.prefix_append_right_inj R₁).mpr hRT,
          hwR.readback.append hr', hcov⟩
      · have hPR : ¬ P <+: R₁ := fun h' => hPT (h'.trans hR)
        exact ⟨R₁, w, List.prefix_refl _, hR, (Write.read_disjoint_value hwP ⟨hPR, hRP⟩).mpr hw₁,
          Α, inside, hf⟩
    · exfalso
      obtain ⟨a, ha, haF⟩ := hob
      obtain ⟨e, S, rfl⟩ : ∃ e S, T = e :: S := by
        cases T with
        | nil => exact absurd rfl hT
        | cons e S => exact ⟨e, S, rfl⟩
      rw [Write.hardInitLfts_cons hwx] at ha
      exact hcrossF T' (e :: S) x hPe (List.cons_ne_nil _ _) hx hffs a ha haF

/-- `Value.insertAt_trackedNodes_m191A` for the `⊥(some c)` of an outer ⊥-wrap. -/
theorem Value.wrapAt_trackedNodes_lsp {G : BC.LftCtx} {F : Finset Lifetime} {f c f' : Value}
    {P : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ)
    (hP : f.LoanSpineAlong false P) (hrc : Read f P c) (hwP : Write f P (.bot (some c) τ_b) f')
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC :=
  Value.insertAt_trackedNodes_m191A hD hwfv hP hrc hwP
    (fun e c' he => by
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at he
          exact ⟨rfl, he.symm⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
    (by simp [Value.hardInitLfts])
    (fun _ hb => by simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb) hcrossF

/-- **`Env.RevealCarry` across the insertion of a node along a loan spine** (round m191A: the
    generalization of `Env.RevealCarry.outerWrapAt_lsp` to any node `nd` written over `c` as in
    `Value.insertAt_trackedNodes_m191A`): the covers of the tracked nodes are kept, given that the
    crossed nodes above the written one have no hard initial lifetime tracked at a depth whose
    OUTER frames contain the binding (`hcrossF`). Round m244B (`reports/bc3-wI-m241.md` cp. 2,
    `Env.RevealCarry.insertAt_lsp_m241I`): `hcrossF` is asked at `outOffset (d + 1) Ω ≤ p` only
    (was `outOffset d Ω ≤ p`, which includes the depth whose CURRENT frame holds the binding,
    where the payload does not read it, `Env.outFrames_update_of_lt`; at crate KRES that depth
    tracks the reservation's lifetime and the old premise was unsatisfiable at the family of the
    use). -/
theorem Env.RevealCarry.insertAt_lsp_m191A {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c nd f' : Value} (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f')
    (hkk : ∀ e c', nd.childAt e = some c' → e = .bot ∧ c' = c)
    (hhard : nd.hardInitLfts = ∅) (hsrc : ∀ T, ¬ nd.ForgetFreeAlong (.bot :: T))
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcrossF : ∀ (d : Nat), Env.outOffset (d + 1) Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L d) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun d F π' hF hp' _ hr' hw' hp => by
      by_cases hlt : π'.pos < (Env.outFrames^[d] Ω).curFrame.bindings.length
      · obtain ⟨_, _, hΩ⟩ := hw'
        refine hp.of_outFrames_eq ?_
        rw [hΩ]
        exact Env.outFrames_update_of_lt _ _ _ hlt
      · have hge : Env.outOffset (d + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          have := hp'
          simp only at this
          omega
        exact Env.RevealPayload.envWrite hr' hw' fun _ _ hl hrd hwr =>
          hp.fieldRewrite hk hl hrd hwr
            (Value.insertAt_trackedNodes_m191A hD hwfv hP hrc hwP hkk hhard hsrc
              fun P' S y hS hSn hy hff a ha haF =>
                hcrossF d hge P' S y hS hSn hy hff a ha (hF haF))

/-- **`Env.RevealCarry.outerWrapAt` along a loan spine** (round 42): the covers of the tracked
    nodes are kept across an outer ⊥-wrap at a loan-spine path of a folded value's field, given
    that the crossed nodes above the wrapped one have no hard initial lifetime tracked at a depth
    whose OUTER frames contain the binding (`hcrossF`, `Value.wrapAt_trackedNodes_lsp`; round
    m244B: at `outOffset (d + 1) Ω ≤ p`, see `Env.RevealCarry.insertAt_lsp_m191A`); round m191A:
    `Env.RevealCarry.insertAt_lsp_m191A` at `⊥(some c)`. -/
theorem Env.RevealCarry.outerWrapAt_lsp {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcrossF : ∀ (d : Nat), Env.outOffset (d + 1) Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read vs[k] P' y → vs[k].ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L d) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.insertAt_lsp_m191A hD hk hr hw hwfv hP hrc hwP
    (fun e c' he => by
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at he
          exact ⟨rfl, he.symm⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
    (by simp [Value.hardInitLfts])
    (fun _ hb => by simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb) hW hcrossF

end Call

end BorrowCheck.LLBCA

end
