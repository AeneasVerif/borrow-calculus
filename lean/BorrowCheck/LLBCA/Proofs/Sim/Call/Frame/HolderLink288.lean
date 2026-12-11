module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit

@[expose] public section

/-! # Holders of a live reservation along link chains (round m292A, port of m288I)

Port of `Tests/M288IHolderScratch.lean` (`reports/bc3-wI-m288.md` cp. 3, kernel-checked there).
`Value.HoldsLiveRes` looks at a child only through a *link* (`SL`, `FML`, `ite`,
`Value.IsLink_m288I`), so a write changes `HoldsLiveRes` only at the nodes reaching it through
links (`Value.LinkAlong_m288I`, `Write.holds_back_link_m288I`). The landing walk reads
`HoldsLiveRes` only in `tyResLoan`; a walk that ends at a non-link node not below the write never
reads a node reaching the write through links (link chains do not branch,
`Value.LinkAlong_m288I.read`). Hence:

* `Value.StructAtD.write_link_m288I`: `Value.StructAtD.write_tuD` with the holder condition asked
  only at the nodes the walk reads that reach the write through links;
* `Value.BelowBotD.write_link_m288I`: deep below ⊥ is kept by any write not above the path, off
  activated content, when no node at a prefix of the path reaches the write through links;
* `Value.BelowBotD.writeHolder_closed_m288I`: the former row `Env.P3DTransportOpen.writeHolder`,
  closed with one premise its users have (the node at the path is not a link);
* `Value.StructAtD.coversHolder_closed_m288I`: the promise twin (the parked field
  `Env.P3DParked_m132D.coversHolder`, closed under the same premise);
* `Value.SlotCut_m288I`, `Value.BelowBotD.outerSlotRobust_of_cut_m288I`: the row
  `Env.P3DTransportOpen.outerSlotRobust` from the cut fact (R2″) (not carried; the row is deleted
  in round m430A, a theorem of the stored `outer_nf_syn`).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Links and link chains -/

/- Round m352A: the definitions `Value.IsLink_m288I` and `Value.LinkAlong_m288I` moved verbatim to
   `Environment/OpenRowDefs352.lean` (below `Invariant.lean`, where the rows of
   `Env.P3DTransportOpen` that read them lived; deleted in round m430A). -/

theorem Value.LinkAlong_m288I.nil {v : Value} : v.LinkAlong_m288I [] := by
  simp [Value.LinkAlong_m288I]

theorem Value.LinkAlong_m288I.cons_iff {v : Value} {e : PathElem} {P : PathElems} :
    v.LinkAlong_m288I (e :: P) ↔ v.IsLink_m288I ∧ ∃ c, v.childAt e = some c ∧ c.LinkAlong_m288I P :=
  by simp [Value.LinkAlong_m288I]

/-- A link has a single child. -/
theorem Value.IsLink_m288I.childAt_unique {v c c' : Value} {e e' : PathElem}
    (hv : v.IsLink_m288I) (hc : v.childAt e = some c) (hc' : v.childAt e' = some c') :
    e' = e ∧ c' = c := by
  cases v with
  | shrLoan vis ℓ α m =>
      cases e with
      | loan =>
          cases e' with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc hc'
              exact ⟨rfl, hc'.symm.trans hc⟩
          | _ => simp [Value.childAt] at hc'
      | _ => simp [Value.childAt] at hc
  | fakeMutLoan α m =>
      cases e with
      | loan =>
          cases e' with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc hc'
              exact ⟨rfl, hc'.symm.trans hc⟩
          | _ => simp [Value.childAt] at hc'
      | _ => simp [Value.childAt] at hc
  | ifThenElse s b m τ τ' =>
      cases e with
      | ifThenElse =>
          cases e' with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc hc'
              exact ⟨rfl, hc'.symm.trans hc⟩
          | _ => simp [Value.childAt] at hc'
      | _ => simp [Value.childAt] at hc
  | _ => exact hv.elim

/-- **Link chains do not branch**: a path read from the top of a link chain either extends the
    chain or stops at a link. -/
theorem Value.LinkAlong_m288I.read {Z : PathElems} : ∀ {m s : Value} {R : PathElems},
    m.LinkAlong_m288I Z → Read m R s → Z <+: R ∨ s.IsLink_m288I := by
  induction Z with
  | nil => exact fun _ _ => .inl List.nil_prefix
  | cons e Z ih =>
      intro m s R hl hr
      obtain ⟨hm, c, hc, hl'⟩ := Value.LinkAlong_m288I.cons_iff.mp hl
      cases R with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact .inr hm
      | cons e' R =>
          obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
          obtain ⟨rfl, rfl⟩ := hm.childAt_unique hc hc'
          rcases ih hl' hr' with h | h
          · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
          · exact .inr h

/-- At a link, holding a live reservation is holding it at the child. -/
theorem Value.IsLink_m288I.holds_iff {v c : Value} {e : PathElem} (hv : v.IsLink_m288I)
    (hc : v.childAt e = some c) : v.HoldsLiveRes ↔ c.HoldsLiveRes := by
  cases v with
  | shrLoan vis ℓ α m =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Iff.rfl
      | _ => simp [Value.childAt] at hc
  | fakeMutLoan α m =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Iff.rfl
      | _ => simp [Value.childAt] at hc
  | ifThenElse s b m τ τ' =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Iff.rfl
      | _ => simp [Value.childAt] at hc
  | _ => exact hv.elim

/-- At a link, holding a live reservation after replacing the child is holding it at the new
    child. -/
theorem Value.IsLink_m288I.holds_setChild_iff {v c c' : Value} {e : PathElem}
    (hv : v.IsLink_m288I) (hc : v.childAt e = some c) :
    (v.setChildTuD e c').HoldsLiveRes ↔ c'.HoldsLiveRes := by
  cases v with
  | shrLoan vis ℓ α m =>
      cases e with
      | loan => exact Iff.rfl
      | _ => simp [Value.childAt] at hc
  | fakeMutLoan α m =>
      cases e with
      | loan => exact Iff.rfl
      | _ => simp [Value.childAt] at hc
  | ifThenElse s b m τ τ' =>
      cases e with
      | ifThenElse => exact Iff.rfl
      | _ => simp [Value.childAt] at hc
  | _ => exact hv.elim

/-- A non-link node holds a live reservation independently of its children. -/
theorem Value.holds_setChild_nonlink_m288I {v c' : Value} {e : PathElem}
    (hv : ¬ v.IsLink_m288I) (h : (v.setChildTuD e c').HoldsLiveRes) : v.HoldsLiveRes := by
  cases v with
  | shrLoan => exact absurd trivial hv
  | fakeMutLoan => exact absurd trivial hv
  | ifThenElse => exact absurd trivial hv
  | resLoan res =>
      cases res with
      | true => trivial
      | false => cases e with | _ => simp only [Value.setChildTuD, Value.HoldsLiveRes] at h
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => cases e with | _ => simp only [Value.setChildTuD, Value.HoldsLiveRes] at h
      | some u => cases e with | _ => simp only [Value.setChildTuD, Value.HoldsLiveRes] at h
  | _ => cases e with | _ => simp only [Value.setChildTuD, Value.HoldsLiveRes] at h

/-- **A write changes `HoldsLiveRes` only along its link chain** (refines
    `Write.holdsLiveRes_back`: the written node is asked to hold only when the write is reached
    from `v` through links). -/
theorem Write.holds_back_link_m288I {W : PathElems} : ∀ {v x v' : Value}, Write v W x v' →
    (x.HoldsLiveRes → ∀ n, Read v W n → v.LinkAlong_m288I W → n.HoldsLiveRes) →
    v'.HoldsLiveRes → v.HoldsLiveRes := by
  induction W with
  | nil =>
      intro v x v' hw hxH h
      obtain rfl : v' = x := by cases hw with | base _ ho => exact ho | _ => contradiction
      exact hxH h v (.base rfl rfl) Value.LinkAlong_m288I.nil
  | cons e W ih =>
      intro v x v' hw hxH h
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      by_cases hv : v.IsLink_m288I
      · refine (hv.holds_iff hc).mpr (ih hw' (fun hx n hn hl => hxH hx n
          (Read.cons_iff.mpr ⟨c, hc, hn⟩) (Value.LinkAlong_m288I.cons_iff.mpr ⟨hv, c, hc, hl⟩))
          ((hv.holds_setChild_iff hc).mp h))
      · exact Value.holds_setChild_nonlink_m288I hv h

namespace HolderLink288

theorem headKept_end_link {lt : Bool} {v x v' : Value} {W : PathElems}
    (hw : Write v W x v')
    (hxH : x.HoldsLiveRes → ∀ n, Read v W n → v.LinkAlong_m288I W → n.HoldsLiveRes)
    (hx : W = [] → Value.HeadKeptTuD lt v x) : Value.HeadKeptTuD lt v v' := by
  cases W with
  | nil =>
      obtain rfl : v' = x := by cases hw with | base _ ho => exact ho | _ => contradiction
      exact hx rfl
  | cons _ _ => exact fun _ hn h' => hn (Write.holds_back_link_m288I hw hxH h')

/-- The holder condition the refined walk transport asks: the written node holds only if the
    replaced one does, asked only when the write is reached from a node the walk reads (at a
    prefix of `P`) through links. -/
def HX (lt : Bool) (v x : Value) (W P : PathElems) : Prop :=
  lt = true → x.HoldsLiveRes → ∀ Z Z' m n, W = Z ++ Z' → Z <+: P → Read v Z m →
    m.LinkAlong_m288I Z' → Read v W n → n.HoldsLiveRes

theorem HX.shift {lt : Bool} {v c x : Value} {e : PathElem} {W P : PathElems}
    (h : HX lt v x (e :: W) (e :: P)) (hc : v.childAt e = some c) : HX lt c x W P :=
  fun hlt hx Z Z' m n hW hZ hm hl hn =>
    h hlt hx (e :: Z) Z' m n (by rw [hW]; rfl) (List.cons_prefix_cons.mpr ⟨rfl, hZ⟩)
      (Read.cons_iff.mpr ⟨c, hc, hm⟩) hl (Read.cons_iff.mpr ⟨c, hc, hn⟩)

theorem HX.top {lt : Bool} {v x : Value} {W P : PathElems} (h : HX lt v x W P)
    (hlt : lt = true) :
    x.HoldsLiveRes → ∀ n, Read v W n → v.LinkAlong_m288I W → n.HoldsLiveRes :=
  fun hx n hn hl => h hlt hx [] W v n rfl List.nil_prefix (.base rfl rfl) hl hn

end HolderLink288

open HolderLink288 in
/-- **The structural walk across a write, refined** (`Value.StructAtD.write_tuD` with the holder
    condition asked only along the link chains read by the walk). -/
theorem Value.StructAtD.write_link_m288I {lt : Bool} {v : Value} {τ : BC.Ty} {P : PathElems}
    {u : BC.Ty} (h : Value.StructAtD D lt v τ P u) {W : PathElems} {x v' : Value}
    (hw : Write v W x v') (hW : ∀ e Y, P ≠ W ++ e :: Y)
    (hx : W = P → ∀ n, Read v W n → Value.HeadKeptTuD lt n x)
    (hxH : HX lt v x W P) :
    Value.StructAtD D lt v' τ P u := by
  induction h generalizing W v' with
  | nil => exact .nil
  | tyIte hlt _ _ ih₀ ih₁ => exact .tyIte hlt (ih₀ hw hW hx hxH) (ih₁ hw hW hx hxH)
  | botBelow hlt => exact .botBelow hlt
  | tyMutLoan hlt _ ih => exact .tyMutLoan hlt (ih hw hW hx hxH)
  | tyShrLoan hlt _ ih => exact .tyShrLoan hlt (ih hw hW hx hxH)
  | tyMutLoanE _ ih => exact .tyMutLoanE (ih hw hW hx hxH)
  | tyShrLoanE _ ih => exact .tyShrLoanE (ih hw hW hx hxH)
  | @tyResLoan v₀ α τ_p τ_c β τ_f u P hlt hres _ ih =>
      refine .tyResLoan hlt ((headKept_end_link hw (hxH.top hlt) fun hW₀ => ?_) hlt hres)
        (ih hw hW hx hxH)
      subst hW₀
      cases P with
      | nil => exact hx rfl v₀ (.base rfl rfl)
      | cons e Y => exact absurd rfl (hW e Y)
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .loan P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .resLoanCur hlt (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (HX.shift hxH hcc))
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .ifThenElse P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .ite (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (HX.shift hxH hcc))
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vIte s b w τ_i_0 τ' τ u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .ifThenElse P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .vIte (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (HX.shift hxH hcc))
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      cases W with
      | nil => exact absurd rfl (hW .loan P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          obtain rfl := Value.childAt_eq_loan_tuD hl hc
          rw [hl] at hc
          cases hc
          exact .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁))
            (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
              (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
              (HX.shift hxH hcc))
  | @box w τ u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .deref P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .box (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (HX.shift hxH hcc))
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .deref P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .mutBorrow (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (HX.shift hxH hcc))
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P hlt _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .deref P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .resBorrow hlt (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (HX.shift hxH hcc))
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field i) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hji : j = i
              · subst hji
                rw [hwi] at hc
                cases hc
                exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                    (HX.shift hxH hcc))
              · exact .tuple (by rw [List.getElem?_set_ne hji]; exact hwi) hτ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @cons T n cn hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                    (HX.shift hxH hcc))
              · exact .cons (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @variants T n cn hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                    (HX.shift hxH hcc))
              · exact .variants hltV hnV (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @vField T n τsF vs VF τF k w υ u P hltV hwk hυ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                    (HX.shift hxH hcc))
              · exact .vField hltV (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @adt T n cn hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                    (HX.shift hxH hcc))
              · exact .adt hT (by rw [List.getElem?_set_ne hjk]; exact hwk) hτ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **A folded-field or activated-borrow anchor is kept by a write not above it** (the
    `Value.TypeAnchor.write_tuD` branches that do not read `HoldsLiveRes`); an activated-loan
    anchor puts the path in activated content. -/
theorem Value.TypeAnchor.write_link_m288I {root root' x v : Value} {W Q S : PathElems}
    {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hW : ¬ W <+: Q)
    (hQS : Q <+: S) (hna : ¬ root.InArlArbContent S) :
    ∃ v', root'.TypeAnchor D Q v' τ ∧ (v' = v ∨ ∃ Z, W = Q ++ Z ∧ Z ≠ [] ∧ Write v Z x v') := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  obtain ⟨v', hrQ', hv'⟩ := Write.read_not_below_tuD hw hrQ hW
  have hQ₀ : Q₀ <+: Q := by
    rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
        ⟨-, -, -, -, -, -, rfl, -⟩
    · exact List.prefix_append _ _
    · exact List.prefix_append _ _
    · exact List.prefix_append _ _
  have hW₀ : ¬ W <+: Q₀ := fun h' => hW (h'.trans hQ₀)
  have hsp' : root'.FoldedSpineAlong Q₀ :=
    Value.FoldedSpineAlong.write_tuD hsp hw fun e Y he => hW₀ ⟨e :: Y, he.symm⟩
  refine ⟨v', ⟨Q₀, hsp', hrQ', ?_⟩, hv'⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, -, -, -⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrK hW₀
    obtain ⟨vs', rfl⟩ : ∃ vs', n' = .adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨vs, rfl⟩
      · exact Write.adt_fwd_tuD hwZ hZ
    exact .inl ⟨k, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, T_d, rfl, hrn', hT, hτ⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrB hW₀
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨c, rfl⟩
      · exact Write.arb_fwd_tuD hwZ hZ
    exact .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn', hτe⟩)
  · exfalso
    obtain ⟨T, rfl⟩ := hQS
    exact hna ⟨Q₀, .loan :: T, _, by simp [List.append_assoc], hrL,
      .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩

/-- **Deep below ⊥ across ANY write not above the path, when no node the witness reads reaches
    the write through links** (`hlink`), off activated content. No holder condition. -/
theorem Value.BelowBotD.write_link_m288I {root root' x : Value} {W S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root W x root') (hW : ¬ W <+: S)
    (hna : ¬ root.InArlArbContent S)
    (hlink : ∀ Z Z' m, W = Z ++ Z' → Z <+: S → Read root Z m → m.LinkAlong_m288I Z' → False) :
    root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  have hrQ : Read root Q v := by
    obtain ⟨_, -, hrQ, -⟩ := hanc
    exact hrQ
  have hQS : Q <+: Q ++ S₁ ++ S₂ := by simp [List.append_assoc]
  have hWQ : ¬ W <+: Q := fun h' => hW (h'.trans hQS)
  obtain ⟨v', hanc', hv'⟩ := hanc.write_link_m288I hw hWQ hQS hna
  refine ⟨Q, v', τ, S₁, S₂, A, rfl, hanc', ?_⟩
  rcases hv' with rfl | ⟨Z, rfl, -, hwZ⟩
  · exact hst
  · refine hst.write_link_m288I hwZ (fun e Y he => hW ?_) (fun he _ _ => absurd ?_ hW) ?_
    · rw [he]
      simp [List.append_assoc]
    · rw [he]
      exact List.prefix_append _ _
    · intro _ _ Z₁ Z₁' m _ hZ hZ₁ hm hl _
      exact (hlink (Q ++ Z₁) Z₁' m (by rw [hZ, List.append_assoc])
        ((List.prefix_append_right_inj Q).mpr hZ₁ |>.trans (by simp [List.append_assoc]))
        (hrQ.append hm) hl).elim

/-- **No node at a prefix of a non-link subject reaches a write not above it through links.** -/
theorem Value.noLink_of_nonLink_m288I {root s : Value} {W S : PathElems} (hW : ¬ W <+: S)
    (hS : Read root S s) (hs : ¬ s.IsLink_m288I) :
    ∀ Z Z' m, W = Z ++ Z' → Z <+: S → Read root Z m → m.LinkAlong_m288I Z' → False := by
  intro Z Z' m hWZ hZ hm hl
  obtain ⟨R, rfl⟩ := hZ
  obtain ⟨m', hm', hR⟩ := Read.split hS
  obtain rfl := Read.det hm hm'
  rcases hl.read hR with ⟨T, rfl⟩ | hls
  · exact hW ⟨T, by rw [hWZ, List.append_assoc]⟩
  · exact hs hls

/-- **`Env.P3DTransportOpen.writeHolder`, closed** (round m288I, port m292A): deep below ⊥ of `S`
    is kept by any write not above `S`, off activated content, when the node at `S` (the subject:
    a mutable borrow, a landing subject or a soft slot) is not a link. No holder condition, no
    spine premise, no slot fact. -/
theorem Value.BelowBotD.writeHolder_closed_m288I {root root' x s : Value} {W S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root W x root') (hW : ¬ W <+: S)
    (hna : ¬ root.InArlArbContent S) (hS : Read root S s) (hs : ¬ s.IsLink_m288I) :
    root'.BelowBotD D S :=
  h.write_link_m288I hw hW hna (Value.noLink_of_nonLink_m288I hW hS hs)

/-- **The parked field `Env.P3DParked_m132D.coversHolder`, closed** under the same premise (the
    walk's end is not a link): `Value.StructAtD.write_link_m288I` with a vacuous holder
    condition. -/
theorem Value.StructAtD.coversHolder_closed_m288I {v v' x s : Value} {W P : PathElems}
    {τ u : BC.Ty} (h : Value.StructAtD D true v τ P u) (hw : Write v W x v') (hW : ¬ W <+: P)
    (hP : Read v P s) (hs : ¬ s.IsLink_m288I) : Value.StructAtD D true v' τ P u := by
  refine h.write_link_m288I hw (fun e Y he => hW ⟨e :: Y, he.symm⟩)
    (fun he _ _ => absurd ⟨[], by rw [he]; simp⟩ hW) ?_
  intro _ _ Z Z' m _ hWZ hZ hm hl _
  exact (Value.noLink_of_nonLink_m288I hW hP hs Z Z' m hWZ hZ hm hl).elim

/-- **The promise twin, at a non-link subject below the walk's end** (round m292A): the walk to
    `P` is kept by a write not above a non-link node at `P ++ X`. -/
theorem Value.StructAtD.coversHolder_below_m292A {v v' x s : Value} {W P X : PathElems}
    {τ u : BC.Ty} (h : Value.StructAtD D true v τ P u) (hw : Write v W x v')
    (hW : ¬ W <+: P ++ X) (hP : Read v (P ++ X) s) (hs : ¬ s.IsLink_m288I) :
    Value.StructAtD D true v' τ P u := by
  have hWP : ¬ W <+: P := fun h' => hW (h'.trans (List.prefix_append _ _))
  refine h.write_link_m288I hw (fun e Y he => hWP ⟨e :: Y, he.symm⟩)
    (fun he _ _ => absurd ⟨[], by rw [he]; simp⟩ hWP) ?_
  intro _ _ Z Z' m _ hWZ hZ hm hl _
  exact (Value.noLink_of_nonLink_m288I hW hP hs Z Z' m hWZ
    (hZ.trans (List.prefix_append _ _)) hm hl).elim

/-- `Value.BelowBotD` is closed under extension of the path. -/
theorem Value.BelowBotD.mono_m288I {root : Value} {P S : PathElems} (h : root.BelowBotD D P)
    (hPS : P <+: S) : root.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨T, rfl⟩ := hPS
  exact ⟨Q, v, τ, S₁, S₂ ++ T, A, by simp [List.append_assoc], hanc, hst⟩

/-- Proof-only: **(R2″) the cut form of (R2)** (`reports/bc3-wI-m288.md` cp. 3): the slot `W` is
    deep below `⊥` already at a prefix `P` that no link-chain ancestor-or-self of `W` precedes
    (the `⊥` sits strictly above the link chain of the slot). Not carried yet (plan OSC-1). -/
def Value.SlotCut_m288I (D : BC.DeclCtx) (root : Value) (W : PathElems) : Prop :=
  ∃ P, P <+: W ∧ root.BelowBotD D P ∧
    ∀ Z Z' m, W = Z ++ Z' → Z <+: P → Read root Z m → m.LinkAlong_m288I Z' → False

/-- **`Env.P3DTransportOpen.outerSlotRobust`, closed from (R2″)**: whatever arrives at a cut slot
    (a live reservation included), every path through it stays deep below `⊥`. Round m430A: the row
    is deleted (`Env.SimInvariant.endPromSafe_m427I`); this lemma is kept as library. -/
theorem Value.BelowBotD.outerSlotRobust_of_cut_m288I {root root' x n : Value} {W X : PathElems}
    (hcut : Value.SlotCut_m288I D root W) (hw : Write root W x root') (hn : Read root W n)
    (hna : ¬ root.InArlArbContent W) :
    root'.BelowBotD D (W ++ X) := by
  obtain ⟨P, ⟨T, rfl⟩, hbP, hlink⟩ := hcut
  have hnaP : ¬ root.InArlArbContent P := fun ⟨Q₀, R, u, hP, hru, hu⟩ =>
    hna ⟨Q₀, R ++ T, u, by rw [hP]; simp [List.append_assoc], hru, hu⟩
  have hWP : ¬ P ++ T <+: P := fun h' => by
    have hT : T = [] := by
      have := h'.length_le
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hT
    exact hlink (P ++ []) [] n (by simp) (by simp) hn Value.LinkAlong_m288I.nil
  exact (hbP.write_link_m288I hw hWP hnaP fun Z Z' m hWZ hZ hm hl =>
    hlink Z Z' m hWZ hZ hm hl).mono_m288I (by simp [List.append_assoc])

/-! ### The non-link subjects of the arrival transports -/

/-- A hard loan node is not a link. -/
theorem Value.HardLoanAt.not_link_m292A {n : Value} {a : Lifetime} (h : n.HardLoanAt [] a) :
    ¬ n.IsLink_m288I := by
  rcases h with (⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact fun h => h.elim
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact fun h => h.elim
  · obtain rfl := Read.det hr (.base rfl rfl)
    exact fun h => h.elim

/-- A soft node is not a link. -/
theorem Value.SoftNode.not_link_m292A {n : Value} {a : Lifetime} (h : n.SoftNode a) :
    ¬ n.IsLink_m288I := by
  cases n with
  | resLoan => exact fun h => h.elim
  | cyclicResLoan => exact fun h => h.elim
  | _ => exact h.elim

/-- **A landing subject is read at a non-link node.** -/
theorem Value.LandSubjectAt.nonLink_m292A {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.LandSubjectAt P a) : ∃ s, Read root P s ∧ ¬ s.IsLink_m288I := by
  obtain ⟨n, hr, hn⟩ := h.split_tuD
  refine ⟨n, hr, ?_⟩
  rcases hn with hh | hs
  · exact hh.not_link_m292A
  · obtain ⟨m, hm, hm'⟩ := Value.softLoanAt_iff.mp hs
    obtain rfl := Read.det hm (.base rfl rfl)
    exact hm'.not_link_m292A

end BorrowCheck.LLBCA

end
