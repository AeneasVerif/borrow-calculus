module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.ExtEquivCtx

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Metadata relevant to the frozen reserved pairing fields. Runtime observers
    and snapshot suffixes are deliberately not part of the stable key. -/
structure ReservedDescriptor where
  family : Nat
  loan : LoanId
  realLifetimes : List Lifetime
  base : BC.Value
  fixedCurrent : Option Value
  cycleSet : BC.LftSet
  contract : BC.Value

def ReservedDescriptor.key (d : ReservedDescriptor) :=
  (d.family, d.loan, d.realLifetimes, d.base, d.cycleSet)

/-- Lean-only: the retained contents of cyclic reserved loans are related by LLBCα subtyping
    steps in the extended context `ext(Γ)` (Subtype-CyclicReservedLoan subtypes the content in
    the context of the enclosing subtyping, which keeps its context). Indexed by the context so
    that context-indexed facts (well-formedness, views) transfer along the steps. -/
def ContentSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Value → Value → Prop :=
  Relation.ReflTransGen (fun a b => ∃ Α Λ, Subtype D Δ (.ext Γ) Α Λ a b)

theorem optionRel_refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) :
    ∀ o : Option α, Option.Rel R o o
  | none => .none
  | some a => .some (hR a)

theorem optionRel_trans {α : Type} {R : α → α → Prop}
    (hR : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {o₁ o₂ o₃ : Option α}, Option.Rel R o₁ o₂ → Option.Rel R o₂ o₃ → Option.Rel R o₁ o₃
  | _, _, _, .none, .none => .none
  | _, _, _, .some h, .some h' => .some (hR h h')

theorem optionRel_eq_none_right {α : Type} {R : α → α → Prop} {o : Option α}
    (h : Option.Rel R o none) : o = none := by
  cases h
  rfl

theorem optionRel_eq_none_left {α : Type} {R : α → α → Prop} {o : Option α}
    (h : Option.Rel R none o) : o = none := by
  cases h
  rfl

theorem optionRel_exists_right {α : Type} {R : α → α → Prop} {o : Option α} {b : α}
    (h : Option.Rel R o (some b)) : ∃ a, o = some a ∧ R a b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem optionRel_exists_left {α : Type} {R : α → α → Prop} {o : Option α} {a : α}
    (h : Option.Rel R (some a) o) : ∃ b, o = some b ∧ R a b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

/-- Lean-only reserved pairing (decision D2): the frozen keys agree, the contracts are
    compared by extended subtyping in `ext(Γ)` (regular mode), as LLBCα value subtyping
    compares them (Subtype-ReservedLoan, Subtype-ReservedBorrow and
    Subtype-CyclicReservedBorrow, in the sealed context; `BC.ExtSubtype.unseal`), and the
    retained contents of cyclic reserved loans are related by subtyping steps
    (Subtype-CyclicReservedLoan, Re-review 10). -/
def ReservedDescriptor.RelX (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (a b : ReservedDescriptor) : Prop :=
  a.key = b.key ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular b.contract a.contract ∧
    Option.Rel (ContentSteps D Δ Γ) a.fixedCurrent b.fixedCurrent

theorem ReservedDescriptor.RelX.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (d : ReservedDescriptor) : RelX D Δ Γ d d :=
  ⟨rfl, BC.ExtSubtype.refl_ext _, optionRel_refl (fun _ => .refl) _⟩

theorem ReservedDescriptor.RelX.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {a b c : ReservedDescriptor} (h : RelX D Δ Γ a b) (h' : RelX D Δ Γ b c) :
    RelX D Δ Γ a c :=
  ⟨h.1.trans h'.1, BC.ExtSubtype.trans_ext h'.2.1 h.2.1,
    optionRel_trans (R := ContentSteps D Δ Γ) (fun h₁ h₂ => Relation.ReflTransGen.trans h₁ h₂)
      h.2.2 h'.2.2⟩

def Value.reservedDescriptor : Value → Option ReservedDescriptor
  | .resLoan _ ℓ a₀ _ p _ _ b₀ _ f _ => some ⟨0, ℓ, [a₀, b₀], f, none, ∅, p⟩
  | .resBorrow _ ℓ a₀ _ p _ b₀ _ _ f => some ⟨1, ℓ, [a₀, b₀], p, none, ∅, f⟩
  | .cyclicResLoan _ ℓ Α_c b₀ _ f _ c => some ⟨2, ℓ, [b₀], f, some c, Α_c, f⟩
  | .cyclicResBorrow ℓ Α_c b₀ _ _ f p _ => some ⟨3, ℓ, [b₀], p, none, Α_c, f⟩
  | _ => none

abbrev ReservedRecord := PathElems × ReservedDescriptor

def ReservedRecord.Rel (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (a b : ReservedRecord) : Prop :=
  a.1.borrowTrace = b.1.borrowTrace ∧ ReservedDescriptor.RelX D Δ Γ a.2 b.2

def ReservedRecords.prefix (e : PathElem) (rs : List ReservedRecord) : List ReservedRecord :=
  rs.map (fun r => (e :: r.1, r.2))

mutual
def Value.reservedRecords : Value → List ReservedRecord
  | .resLoan _ ℓ a₀ _ p c _ b₀ _ f _ =>
      ([], ⟨0, ℓ, [a₀, b₀], f, none, ∅, p⟩) :: ReservedRecords.prefix .loan c.reservedRecords
  | .resBorrow _ ℓ a₀ _ p _ b₀ _ _ f => [([], ⟨1, ℓ, [a₀, b₀], p, none, ∅, f⟩)]
  | .cyclicResLoan _ ℓ Α_c b₀ _ f _ c =>
      ([], ⟨2, ℓ, [b₀], f, some c, Α_c, f⟩) :: ReservedRecords.prefix .loan c.reservedRecords
  | .cyclicResBorrow ℓ Α_c b₀ _ _ f p _ => [([], ⟨3, ℓ, [b₀], p, none, Α_c, f⟩)]
  | .var _ c => ReservedRecords.prefix .var c.reservedRecords
  | .ifThenElse _ _ c _ _ => ReservedRecords.prefix .ifThenElse c.reservedRecords
  | .box c | .mutBorrow _ _ _ _ _ c => ReservedRecords.prefix .deref c.reservedRecords
  | .cyclicMutBorrow _ _ _ _ _ _ _ c => ReservedRecords.prefix .cycle c.reservedRecords
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c
  | .activatedResLoan _ _ _ _ _ c _ | .activatedResBorrow _ _ _ _ c | .ghost c _ =>
      ReservedRecords.prefix .loan c.reservedRecords
  | .bot (some c) _ =>
      ReservedRecords.prefix .bot c.reservedRecords
  | .tuple vs | .adt _ _ _ _ _ vs _ => Values.reservedRecords 0 vs
  | _ => []

def Values.reservedRecords (offset : Nat) : List Value → List ReservedRecord
  | [] => []
  | v :: vs =>
      ReservedRecords.prefix (.field offset) v.reservedRecords ++ Values.reservedRecords (offset + 1) vs
end

private theorem ReservedRecord.Rel.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (r : ReservedRecord) : Rel D Δ Γ r r := ⟨rfl, ReservedDescriptor.RelX.refl r.2⟩

private theorem ReservedRecords.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (rs : List ReservedRecord) : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs rs := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih => exact .cons (ReservedRecord.Rel.refl r) ih

private theorem ReservedRecords.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {rs ss ts : List ReservedRecord}
    (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ss)
    (h' : List.Forall₂ (ReservedRecord.Rel D Δ Γ) ss ts) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ts := by
  induction h generalizing ts with
  | nil => cases h'; exact .nil
  | cons hr hs ih =>
      cases h' with
      | cons hr' hs' => exact .cons ⟨hr.1.trans hr'.1, hr.2.trans hr'.2⟩ (ih hs')

private theorem ReservedRecords.prefix_both {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {rs ss : List ReservedRecord} (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ss)
    (e : PathElem) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) (ReservedRecords.prefix e rs)
      (ReservedRecords.prefix e ss) := by
  induction h with
  | nil => exact .nil
  | cons hr hs ih =>
      refine .cons ⟨?_, hr.2⟩ ih
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simpa [PathElems.borrowTrace, List.filterMap_cons, PathElem.borrowTrace?] using hr.1

private theorem ReservedRecords.prefix_left {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {rs ss : List ReservedRecord} (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ss)
    {e : PathElem} (he : e.borrowTrace? = none) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) (ReservedRecords.prefix e rs) ss := by
  induction h with
  | nil => exact .nil
  | cons hr hs ih =>
      exact .cons ⟨by simpa [PathElems.borrowTrace, List.filterMap_cons, he] using hr.1, hr.2⟩ ih

private theorem ReservedRecords.prefix_right {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {rs ss : List ReservedRecord} (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ss)
    {e : PathElem} (he : e.borrowTrace? = none) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs (ReservedRecords.prefix e ss) := by
  induction h with
  | nil => exact .nil
  | cons hr hs ih =>
      exact .cons ⟨by simpa [PathElems.borrowTrace, List.filterMap_cons, he] using hr.1, hr.2⟩ ih

private theorem ReservedRecords.append {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {as bs cs ds : List ReservedRecord}
    (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) as bs)
    (h' : List.Forall₂ (ReservedRecord.Rel D Δ Γ) cs ds) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact h'
  | cons h hs ih => exact .cons h ih

private theorem Values.reservedRecords_rel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length),
      List.Forall₂ (ReservedRecord.Rel D Δ Γ) vs[i].reservedRecords ws[i].reservedRecords)
    (offset : Nat) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) (Values.reservedRecords offset vs)
      (Values.reservedRecords offset ws) := by
  induction vs generalizing ws offset with
  | nil =>
      cases ws with
      | nil => exact .nil
      | cons => simp at hlen
  | cons v vs ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          exact ReservedRecords.append (ReservedRecords.prefix_both (h 0 (by simp)) (.field offset))
            (ih (by simpa using hlen) (fun i hi => h (i + 1) (by simpa using Nat.succ_lt_succ hi)) (offset + 1))

theorem Subtype.reservedRecords {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ (.ext Γ) Α Λ v w) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords := by
  apply Subtype.rec (t := h)
    (motive := fun _ _ v w _ =>
      List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords)
  case refl => intros; subst_vars; exact ReservedRecords.refl _
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    exact ReservedRecords.trans ih₀ ih₁
  case literalValue | symbolicElim | symbolicSubtype =>
    intros; subst_vars; exact .nil
  case ifThenElse =>
    intros; subst_vars
    apply ReservedRecords.prefix_both
    assumption
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ a₀ b₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.unseal hp, .none⟩ (ReservedRecords.prefix_both ih .loan)
  case resBorrow =>
    intro Α Λ source target res res' ℓ a₀ α α' b₀ β β' p f₀ f f' ts ts' hs ht ha hb hpre hseq hf
        hres
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.unseal hf, .none⟩ .nil
  case cyclicResLoan =>
    intro Α Λ source target c c' vis vis' ℓ Α_c b₀ β β' f ts ts' hs ht hb hpre hseq hd hsub _ ih
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.refl_ext _,
      .some (Relation.ReflTransGen.single ⟨_, _, hsub⟩)⟩ (ReservedRecords.prefix_both ih .loan)
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c b₀ β β' f₀ f f' p ts ts' hs ht hb hpre hf hseq
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.unseal hf, .none⟩ .nil
  case mutBorrow =>
    intros; subst_vars
    apply ReservedRecords.prefix_both
    assumption
  case cyclicMutBorrow =>
    intros; subst_vars
    apply ReservedRecords.prefix_both
    assumption
  case deadMutBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | shrBorrow | botBotEmpty
  | fnPtr =>
    intros; subst_vars; exact .nil
  case virtualMutLoan | fakeMutLoan | shrLoan | activatedResLoan | activatedResBorrow | ghost
  | activatedResLoanLeft =>
    intros; subst_vars
    apply ReservedRecords.prefix_both
    assumption
  case box =>
    intros; subst_vars
    apply ReservedRecords.prefix_both
    assumption
  case tuple | adt =>
    intros; subst_vars
    apply Values.reservedRecords_rel
    · assumption
    · assumption
  case bot =>
    intros; subst_vars
    apply ReservedRecords.prefix_right (e := .bot) (he := rfl)
    assumption
  case botBotValue =>
    intros; subst_vars
    apply ReservedRecords.prefix_both
    assumption
  case virtualMutLoanRight | fakeMutLoanRight | shrLoanRight =>
    intros; subst_vars
    apply ReservedRecords.prefix_right (e := .loan) (he := rfl)
    assumption
  case activatedResLoanRight | activatedResBorrowRight =>
    intros; subst_vars
    exact ReservedRecords.prefix_right (ReservedRecords.refl _) (e := .loan) rfl
  case fakeMutLoanDeadLeft | shrLoanDeadLeft | activatedResBorrowLeft =>
    intros; subst_vars
    apply ReservedRecords.prefix_left (e := .loan) (he := rfl)
    assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target c a₀ α f ts vl hs hd hlen hfirst hlast hsubs htos ih
    subst hs
    have hchain : ∀ i (hi : i ≤ (f :: ts).length),
        List.Forall₂ (ReservedRecord.Rel D Δ Γ)
          (vl[0]'(by omega)).reservedRecords (vl[i]'(by omega)).reservedRecords := by
      intro i hi'
      induction i with
      | zero => exact ReservedRecords.refl _
      | succ i ih' => exact ReservedRecords.trans (ih' (by omega)) (ih i (by omega))
    have he := hchain (f :: ts).length le_rfl
    rw [hfirst, hlast] at he
    exact ReservedRecords.prefix_left he (e := .loan) rfl

private theorem Value.reservedRecords_root_mem {v : Value} {d : ReservedDescriptor}
    (h : v.reservedDescriptor = some d) : ([], d) ∈ v.reservedRecords := by
  cases v with
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      cases h
      exact List.mem_cons_self
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResLoan | ghost
  | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => cases h

private theorem Values.reservedRecords_mem {vs : List Value} {i : Nat} {v : Value}
    {P : PathElems} {d : ReservedDescriptor}
    (hg : vs[i]? = some v) (hm : (P, d) ∈ v.reservedRecords) (offset : Nat) :
    (.field (offset + i) :: P, d) ∈ Values.reservedRecords offset vs := by
  induction vs generalizing i offset with
  | nil => simp at hg
  | cons a vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst a
          exact List.mem_append_left _ (List.mem_map.mpr ⟨(P, d), hm, by simp⟩)
      | succ i =>
          have ht := List.mem_append_right
            (ReservedRecords.prefix (.field offset) a.reservedRecords) (ih hg (offset + 1))
          simpa only [Values.reservedRecords, Nat.add_assoc, Nat.add_comm 1 i] using ht

theorem Read.reservedRecords_mem {v w : Value} {P : PathElems} {d : ReservedDescriptor}
    (hr : Read v P w) (hd : w.reservedDescriptor = some d) :
    (P, d) ∈ v.reservedRecords := by
  induction hr with
  | base hp hv =>
      subst hp; subst hv
      exact Value.reservedRecords_root_mem hd
  | resLoan hv hp hi ih | cyclicResLoan hv hp hi ih =>
      subst hv; subst hp
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ih hd, rfl⟩)
  | var hv hp hi ih | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih
  | cyclicMutBorrow hv hp hi ih
  | virtualMutLoan hv hp hi ih | fakeMutLoan hv hp hi ih | shrLoan hv hp hi ih
  | activatedResLoan hv hp hi ih | ghost hv hp hi ih | activatedResBorrow hv hp hi ih | bot hv hp hi ih
  | ifThenElse hv hp hi ih =>
      subst hv; subst hp
      exact List.mem_map.mpr ⟨_, ih hd, rfl⟩
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih =>
      subst hv; subst hp
      simpa only [Value.reservedRecords, Nat.zero_add] using Values.reservedRecords_mem hg (ih hd) 0

private theorem Values.reservedRecords_mem_inv {vs : List Value} {offset : Nat}
    {P : PathElems} {d : ReservedDescriptor}
    (h : (P, d) ∈ Values.reservedRecords offset vs) :
    ∃ i v Q, vs[i]? = some v ∧ P = .field (offset + i) :: Q ∧ (Q, d) ∈ v.reservedRecords := by
  induction vs generalizing offset with
  | nil => cases h
  | cons v vs ih =>
      rcases List.mem_append.mp h with h | h
      · obtain ⟨⟨Q, d'⟩, hm, he⟩ := List.mem_map.mp h
        cases he
        exact ⟨0, v, Q, rfl, by simp, hm⟩
      · obtain ⟨i, w, Q, hg, hp, hm⟩ := ih h
        exact ⟨i + 1, w, Q, hg, by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hp, hm⟩

private theorem ReservedRecords.prefix_read {v c : Value} {e : PathElem}
    (hwrap : ∀ {P w}, Read c P w → Read v (e :: P) w)
    (hc : ∀ {P d}, (P, d) ∈ c.reservedRecords →
      ∃ w, Read c P w ∧ w.reservedDescriptor = some d)
    {P : PathElems} {d : ReservedDescriptor}
    (hm : (P, d) ∈ ReservedRecords.prefix e c.reservedRecords) :
    ∃ w, Read v P w ∧ w.reservedDescriptor = some d := by
  obtain ⟨⟨Q, d'⟩, hinner, he⟩ := List.mem_map.mp hm
  cases he
  obtain ⟨w, hr, hd⟩ := hc hinner
  exact ⟨w, hwrap hr, hd⟩

theorem Value.reservedRecords_read {v : Value} {P : PathElems} {d : ReservedDescriptor}
    (hm : (P, d) ∈ v.reservedRecords) :
    ∃ w, Read v P w ∧ w.reservedDescriptor = some d := by
  induction hn : sizeOf v using Nat.strong_induction_on generalizing v P d with
  | h n ih =>
      cases v with
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          rcases List.mem_cons.mp hm with he | hm
          · cases he
            exact ⟨_, .base rfl rfl, rfl⟩
          · exact ReservedRecords.prefix_read (fun hr => .resLoan rfl rfl hr)
              (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
          rcases List.mem_cons.mp hm with he | hm
          · cases he
            exact ⟨_, .base rfl rfl, rfl⟩
          · exact ReservedRecords.prefix_read (fun hr => .cyclicResLoan rfl rfl hr)
              (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | resBorrow | cyclicResBorrow =>
          have he := List.mem_singleton.mp hm
          cases he
          exact ⟨_, .base rfl rfl, rfl⟩
      | var x c =>
          exact ReservedRecords.prefix_read (fun hr => .var rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | ifThenElse s b c τ_i_0 τ =>
          exact ReservedRecords.prefix_read (fun hr => .ifThenElse rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | box c =>
          exact ReservedRecords.prefix_read (fun hr => .derefBox rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | mutBorrow ℓ a₀ α p₀ p c =>
          exact ReservedRecords.prefix_read (fun hr => .derefMutBorrow rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 t c =>
          exact ReservedRecords.prefix_read (fun hr => .cyclicMutBorrow rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | virtualMutLoan a₀ α c f ts =>
          exact ReservedRecords.prefix_read (fun hr => .virtualMutLoan rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | fakeMutLoan α c =>
          exact ReservedRecords.prefix_read (fun hr => .fakeMutLoan rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | shrLoan vis ℓ α c =>
          exact ReservedRecords.prefix_read (fun hr => .shrLoan rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | activatedResLoan α p t β f c =>
          exact ReservedRecords.prefix_read (fun hr => .activatedResLoan rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | ghost c =>
          exact ReservedRecords.prefix_read (fun hr => .ghost rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | activatedResBorrow α p β f c =>
          exact ReservedRecords.prefix_read (fun hr => .activatedResBorrow rfl rfl hr)
            (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | deadMutBorrow α τ_p_0 p τ_c_0 t => cases hm
      | deadShrBorrow α τ₀ t => cases hm
      | bot inner t =>
          cases inner with
          | none => cases hm
          | some c =>
              exact ReservedRecords.prefix_read (fun hr => .bot rfl rfl hr)
                (fun hm => ih (sizeOf c) (by simp at hn; omega) (v := c) hm rfl) hm
      | tuple vs =>
          obtain ⟨i, c, Q, hg, rfl, hentry⟩ := Values.reservedRecords_mem_inv hm
          have hsz := List.sizeOf_lt_of_mem (List.mem_of_getElem? hg)
          obtain ⟨w, hr, hd⟩ := ih (sizeOf c) (by simp at hn; omega) (v := c) hentry rfl
          exact ⟨w, .fieldTuple rfl hg (by simp) hr, hd⟩
      | adt T n cons αs ts vs =>
          obtain ⟨i, c, Q, hg, rfl, hentry⟩ := Values.reservedRecords_mem_inv hm
          have hsz := List.sizeOf_lt_of_mem (List.mem_of_getElem? hg)
          obtain ⟨w, hr, hd⟩ := ih (sizeOf c) (by simp at hn; omega) (v := c) hentry rfl
          exact ⟨w, .fieldAdt rfl hg (by simp) hr, hd⟩
      | lit | mutLoan | cyclicMutLoan | shrBorrow | fnPtr => cases hm

def ReservedRecords.PathUnique (rs : List ReservedRecord) : Prop :=
  rs.Pairwise (fun a b => a.1 ≠ b.1)

private theorem ReservedRecords.PathUnique.prefix {rs : List ReservedRecord}
    (h : PathUnique rs) (e : PathElem) : PathUnique (ReservedRecords.prefix e rs) := by
  induction h with
  | nil => exact .nil
  | @cons a rs hhead htail ih =>
      refine .cons ?_ ih
      intro b hb he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      exact hhead r hr (List.cons.inj he).2

private theorem ReservedRecords.PathUnique.cons_prefix {rs : List ReservedRecord}
    (h : PathUnique rs) (e : PathElem) (d : ReservedDescriptor) :
    PathUnique (([], d) :: ReservedRecords.prefix e rs) := by
  refine .cons ?_ (h.prefix e)
  intro b hb he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  cases he

private theorem Values.reservedRecords_pathUnique {vs : List Value}
    (h : ∀ v ∈ vs, ReservedRecords.PathUnique v.reservedRecords) (offset : Nat) :
    ReservedRecords.PathUnique (Values.reservedRecords offset vs) := by
  induction vs generalizing offset with
  | nil => exact .nil
  | cons v vs ih =>
      apply List.pairwise_append.mpr
      refine ⟨(h v List.mem_cons_self).prefix (.field offset),
        ih (fun w hw => h w (List.mem_cons_of_mem v hw)) (offset + 1), ?_⟩
      intro r hr s hs he
      obtain ⟨⟨P, d⟩, hm, rfl⟩ := List.mem_map.mp hr
      rcases s with ⟨S, d'⟩
      obtain ⟨i, w, Q, hg, hS, hm'⟩ := Values.reservedRecords_mem_inv hs
      dsimp only at he
      rw [hS] at he
      injection he with hf hp
      injection hf with hi
      omega

theorem Value.reservedRecords_pathUnique (v : Value) :
    ReservedRecords.PathUnique v.reservedRecords := by
  apply Value.rec
    (motive_1 := fun v => ReservedRecords.PathUnique v.reservedRecords)
    (motive_2 := fun vs => ∀ v ∈ vs, ReservedRecords.PathUnique v.reservedRecords)
    (motive_3 := fun ov => ∀ v, ov = some v → ReservedRecords.PathUnique v.reservedRecords)
    (t := v)
  case resLoan =>
    intro res ℓ a₀ α p c vis b₀ β f ts ih
    exact ih.cons_prefix .loan _
  case cyclicResLoan =>
    intro vis ℓ _ b₀ β f ts c ih
    exact ih.cons_prefix .loan _
  case resBorrow | cyclicResBorrow =>
    intros
    exact .cons (by intro r hr; cases hr) .nil
  case lit | mutLoan | cyclicMutLoan | shrBorrow | fnPtr => intros; exact .nil
  case ifThenElse =>
    intro s b c τ_i_0 τ ih
    exact ih.prefix .ifThenElse
  case var =>
    intro x c ih
    exact ih.prefix .var
  case box =>
    intro c ih
    exact ih.prefix .deref
  case mutBorrow =>
    intro ℓ a₀ α p₀ p c ih
    exact ih.prefix .deref
  case cyclicMutBorrow =>
    intro ℓ _ α p₀ p t₀ t c ih
    exact ih.prefix .cycle
  case virtualMutLoan =>
    intro a₀ α c f ts ih
    exact ih.prefix .loan
  case fakeMutLoan =>
    intro α c ih
    exact ih.prefix .loan
  case shrLoan =>
    intro vis ℓ α c ih
    exact ih.prefix .loan
  case activatedResLoan =>
    intro α p t β f c _ ih
    exact ih.prefix .loan
  case activatedResBorrow =>
    intro α p β f c ih
    exact ih.prefix .loan
  case ghost =>
    intro c _ ih
    exact ih.prefix .loan
  case deadMutBorrow =>
    intro α p₀ p t₀ t _
    exact .nil
  case deadShrBorrow =>
    intro α t₀ t
    exact .nil
  case bot =>
    intro ov t ih
    cases ov with
    | none => exact .nil
    | some c => exact (ih c rfl).prefix .bot
  case tuple => intro vs ih; exact Values.reservedRecords_pathUnique ih 0
  case adt => intro T n cons αs ts vs ηs ih; exact Values.reservedRecords_pathUnique ih 0
  case nil => simp
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case none => simp
  case some => intro v ih w he; cases he; exact ih

theorem Value.reservedRecords_index_eq {v : Value} {i j : Nat}
    {hi : i < v.reservedRecords.length} {hj : j < v.reservedRecords.length}
    (h : (v.reservedRecords[i]'hi).1 = (v.reservedRecords[j]'hj).1) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (v.reservedRecords_pathUnique.rel_get_of_lt
      (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hlt) h
  · exact (v.reservedRecords_pathUnique.rel_get_of_lt
      (a := ⟨j, hj⟩) (b := ⟨i, hi⟩) hgt) h.symm

theorem ReservedDescriptor.eq_of_key {d : ReservedDescriptor} {family : Nat} {ℓ : LoanId}
    {ls : List Lifetime} {base : BC.Value} {fixed : Option Value} {cs : BC.LftSet}
    (h : d.key = (family, ℓ, ls, base, cs)) (hfix : d.fixedCurrent = fixed) :
    d = ⟨family, ℓ, ls, base, fixed, cs, d.contract⟩ := by
  cases d with
  | mk k id reals τ current cycle bound =>
      simp only [ReservedDescriptor.key, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      cases hfix
      rfl

theorem Value.reservedDescriptor_resLoan {v : Value} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {p f : BC.Value} {cs : BC.LftSet}
    (h : v.reservedDescriptor = some ⟨0, ℓ, [a₀, b₀], f, none, cs, p⟩) :
    ∃ res α c vis β ts, v = .resLoan res ℓ a₀ α p c vis b₀ β f ts := by
  cases v with
  | resLoan =>
      cases h
      exact ⟨_, _, _, _, _, _, rfl⟩
  | resBorrow | cyclicResLoan | cyclicResBorrow => simp [Value.reservedDescriptor] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResLoan | ghost
  | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => cases h

theorem Value.reservedDescriptor_resBorrow {v : Value} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {p f : BC.Value} {cs : BC.LftSet}
    (h : v.reservedDescriptor = some ⟨1, ℓ, [a₀, b₀], p, none, cs, f⟩) :
    ∃ res α ts β f₀, v = .resBorrow res ℓ a₀ α p ts b₀ β f₀ f := by
  cases v with
  | resBorrow =>
      cases h
      exact ⟨_, _, _, _, _, rfl⟩
  | resLoan | cyclicResLoan | cyclicResBorrow => simp [Value.reservedDescriptor] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResLoan | ghost
  | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => cases h

theorem Value.reservedDescriptor_cyclicResLoan {v : Value} {ℓ : LoanId} {b₀ : Lifetime}
    {f : BC.Value} {c : Value} {bound : BC.Value}
    (h : v.reservedDescriptor = some ⟨2, ℓ, [b₀], f, some c, Α_c, bound⟩) :
    ∃ vis β ts, v = .cyclicResLoan vis ℓ Α_c b₀ β f ts c ∧ bound = f := by
  cases v with
  | cyclicResLoan =>
      cases h
      exact ⟨_, _, _, rfl, rfl⟩
  | resLoan | resBorrow | cyclicResBorrow => simp [Value.reservedDescriptor] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResLoan | ghost
  | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => cases h

theorem Value.reservedDescriptor_cyclicResBorrow {v : Value} {ℓ : LoanId} {b₀ : Lifetime}
    {p f : BC.Value}
    (h : v.reservedDescriptor = some ⟨3, ℓ, [b₀], p, none, Α_c, f⟩) :
    ∃ β ts f₀, v = .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts := by
  cases v with
  | cyclicResBorrow =>
      cases h
      exact ⟨_, _, _, rfl⟩
  | resLoan | resBorrow | cyclicResLoan => simp [Value.reservedDescriptor] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResLoan | ghost
  | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => cases h

theorem Value.reservedRecords_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w node : Value} {P : PathElems}
    {d : ReservedDescriptor}
    (hs : List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords)
    (hr : Read w P node) (hd : node.reservedDescriptor = some d) :
    ∃ Q source d₀, Read v Q source ∧ source.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelX D Δ Γ d₀ d ∧ Q.borrowTrace = P.borrowTrace := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hr.reservedRecords_mem hd)
  have hi₀ : i < v.reservedRecords.length := by rw [hs.length_eq]; exact hi
  have hp := hs.get hi₀ hi
  simp only [List.get_eq_getElem] at hp
  rw [he] at hp
  obtain ⟨source, hr₀, hd₀⟩ := Value.reservedRecords_read
    (v := v) (P := v.reservedRecords[i].1) (d := v.reservedRecords[i].2)
    (List.getElem_mem hi₀)
  exact ⟨_, source, _, hr₀, hd₀, hp.2, hp.1⟩

theorem Value.reservedRecords_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w node : Value} {P : PathElems}
    {d : ReservedDescriptor}
    (hs : List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords)
    (hr : Read v P node) (hd : node.reservedDescriptor = some d) :
    ∃ Q target d₁, Read w Q target ∧ target.reservedDescriptor = some d₁ ∧
      ReservedDescriptor.RelX D Δ Γ d d₁ ∧ P.borrowTrace = Q.borrowTrace := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hr.reservedRecords_mem hd)
  have hi₁ : i < w.reservedRecords.length := by rw [← hs.length_eq]; exact hi
  have hp := hs.get hi hi₁
  simp only [List.get_eq_getElem] at hp
  rw [he] at hp
  obtain ⟨target, hr₁, hd₁⟩ := Value.reservedRecords_read
    (v := w) (P := w.reservedRecords[i].1) (d := w.reservedRecords[i].2)
    (List.getElem_mem hi₁)
  exact ⟨_, target, _, hr₁, hd₁, hp.2, hp.1⟩

theorem Subtype.reserved_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w node : Value} {P : PathElems}
    {d : ReservedDescriptor} (h : Subtype D Δ (.ext Γ) Α Λ v w)
    (hr : Read w P node) (hd : node.reservedDescriptor = some d) :
    ∃ Q source d₀, Read v Q source ∧ source.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelX D Δ Γ d₀ d ∧ Q.borrowTrace = P.borrowTrace :=
  Value.reservedRecords_origin h.reservedRecords hr hd

theorem Subtype.reserved_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w node : Value} {P : PathElems}
    {d : ReservedDescriptor} (h : Subtype D Δ (.ext Γ) Α Λ v w)
    (hr : Read v P node) (hd : node.reservedDescriptor = some d) :
    ∃ Q target d₁, Read w Q target ∧ target.reservedDescriptor = some d₁ ∧
      ReservedDescriptor.RelX D Δ Γ d d₁ ∧ P.borrowTrace = Q.borrowTrace :=
  Value.reservedRecords_target h.reservedRecords hr hd

/-- Lookup-wise coupling of the proof-only reserved occurrence lists. -/
def Env.ReservedRecordsRel (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ i, Option.Rel (fun v w =>
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords) (Ω.lookup i) (Ω'.lookup i)

theorem Env.ReservedRecordsRel.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω') {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) :
    ∃ w, Ω'.lookup i = some w ∧
      List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords := by
  have hr := h i
  rw [hl] at hr
  cases he : Ω'.lookup i with
  | none => rw [he] at hr; cases hr
  | some w =>
      rw [he] at hr
      cases hr with
      | some hr => exact ⟨w, rfl, hr⟩

theorem Env.ReservedRecordsRel.lookup_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω') {i : Nat} {w : Value}
    (hl : Ω'.lookup i = some w) :
    ∃ v, Ω.lookup i = some v ∧
      List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords := by
  have hr := h i
  rw [hl] at hr
  cases he : Ω.lookup i with
  | none => rw [he] at hr; cases hr
  | some v =>
      rw [he] at hr
      cases hr with
      | some hr => exact ⟨v, rfl, hr⟩

theorem Env.ReservedRecordsRel.origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω') {π : Path} {v : Value}
    {d : ReservedDescriptor} (hr : EnvRead Ω' π v) (hd : v.reservedDescriptor = some d) :
    ∃ ρ source d₀, EnvRead Ω ρ source ∧ source.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelX D Δ Γ d₀ d ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  cases hr with
  | base hl hi =>
      obtain ⟨root, hl₀, hs⟩ := h.lookup_back hl
      obtain ⟨Q, source, d₀, hr₀, hd₀, hrel, ht⟩ := Value.reservedRecords_origin hs hi hd
      exact ⟨⟨π.pos, Q⟩, source, d₀, .base hl₀ hr₀, hd₀, hrel, rfl, ht⟩

theorem Env.ReservedRecordsRel.target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω') {π : Path} {v : Value}
    {d : ReservedDescriptor} (hr : EnvRead Ω π v) (hd : v.reservedDescriptor = some d) :
    ∃ ρ target d₁, EnvRead Ω' ρ target ∧ target.reservedDescriptor = some d₁ ∧
      ReservedDescriptor.RelX D Δ Γ d d₁ ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  cases hr with
  | base hl hi =>
      obtain ⟨root, hl₁, hs⟩ := h.lookup hl
      obtain ⟨Q, target, d₁, hr₁, hd₁, hrel, ht⟩ := Value.reservedRecords_target hs hi hd
      exact ⟨⟨π.pos, Q⟩, target, d₁, .base hl₁ hr₁, hd₁, hrel, rfl, ht⟩

def ReservedDescriptor.Side (loanSide : Bool) (d : ReservedDescriptor) : Prop :=
  if loanSide then d.family = 0 ∨ d.family = 2 else d.family = 1 ∨ d.family = 3

def Value.reservedSideId (loanSide : Bool) (v : Value) : Option LoanId :=
  if loanSide then v.loanId else v.mutBorrowId

theorem ReservedDescriptor.RelX.loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {a b : ReservedDescriptor} (h : RelX D Δ Γ a b) : a.loan = b.loan :=
  congrArg (fun k => k.2.1) h.1

theorem ReservedDescriptor.RelX.side {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {a b : ReservedDescriptor} (h : RelX D Δ Γ a b) {loanSide : Bool}
    (hb : b.Side loanSide) : a.Side loanSide := by
  have he : a.family = b.family := congrArg Prod.fst h.1
  simpa only [ReservedDescriptor.Side, ← he] using hb

theorem Value.reservedDescriptor_sideId {v : Value} {d : ReservedDescriptor} {loanSide : Bool}
    (hd : v.reservedDescriptor = some d) (hs : d.Side loanSide) :
    v.reservedSideId loanSide = some d.loan := by
  cases v with
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      cases hd
      cases loanSide with
      | false | true =>
          simp [ReservedDescriptor.Side, Value.reservedSideId, Value.loanId, Value.mutBorrowId] at hs ⊢
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResLoan | ghost
  | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => cases hd

/-- Source uniqueness and order-preserving occurrence transport suffice;
    the target's uniqueness is the conclusion, not a premise. -/
theorem Env.ReservedRecordsRel.unique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω') (loanSide : Bool)
    (huniq : ∀ {π ρ v w ℓ}, EnvRead Ω π v → EnvRead Ω ρ w →
      v.reservedSideId loanSide = some ℓ → w.reservedSideId loanSide = some ℓ → ρ = π)
    {π ρ : Path} {v w : Value} {d e : ReservedDescriptor}
    (hv : EnvRead Ω' π v) (hw : EnvRead Ω' ρ w)
    (hd : v.reservedDescriptor = some d) (he : w.reservedDescriptor = some e)
    (hdside : d.Side loanSide) (heside : e.Side loanSide) (hid : d.loan = e.loan) :
    ρ = π := by
  obtain ⟨j, P⟩ := π
  obtain ⟨k, Q⟩ := ρ
  cases hv with
  | @base target₁ hl₁ hr₁ =>
      cases hw with
      | @base target₂ hl₂ hr₂ =>
          obtain ⟨source₁, hs₁, hrel₁⟩ := h.lookup_back hl₁
          obtain ⟨source₂, hs₂, hrel₂⟩ := h.lookup_back hl₂
          obtain ⟨i₁, hi₁, he₁⟩ := List.mem_iff_getElem.mp (hr₁.reservedRecords_mem hd)
          obtain ⟨i₂, hi₂, he₂⟩ := List.mem_iff_getElem.mp (hr₂.reservedRecords_mem he)
          have hi₀₁ : i₁ < source₁.reservedRecords.length := by rw [hrel₁.length_eq]; exact hi₁
          have hi₀₂ : i₂ < source₂.reservedRecords.length := by rw [hrel₂.length_eq]; exact hi₂
          have hp₁ := hrel₁.get hi₀₁ hi₁
          have hp₂ := hrel₂.get hi₀₂ hi₂
          simp only [List.get_eq_getElem] at hp₁ hp₂
          rw [he₁] at hp₁
          rw [he₂] at hp₂
          obtain ⟨s₁, hr₀₁, hd₀₁⟩ := Value.reservedRecords_read (v := source₁)
            (P := source₁.reservedRecords[i₁].1) (d := source₁.reservedRecords[i₁].2)
            (List.getElem_mem hi₀₁)
          obtain ⟨s₂, hr₀₂, hd₀₂⟩ := Value.reservedRecords_read (v := source₂)
            (P := source₂.reservedRecords[i₂].1) (d := source₂.reservedRecords[i₂].2)
            (List.getElem_mem hi₀₂)
          have hid₁ := (Value.reservedDescriptor_sideId hd₀₁ (hp₁.2.side hdside)).trans
            (congrArg some hp₁.2.loan)
          have hid₂ := (Value.reservedDescriptor_sideId hd₀₂ (hp₂.2.side heside)).trans
            (congrArg some (hp₂.2.loan.trans hid.symm))
          have hpaths := huniq (.base (π := ⟨j, source₁.reservedRecords[i₁].1⟩) hs₁ hr₀₁)
            (.base (π := ⟨k, source₂.reservedRecords[i₂].1⟩) hs₂ hr₀₂) hid₁ hid₂
          have hpos : k = j := congrArg Path.pos hpaths
          subst k
          have hsource : source₂ = source₁ := Option.some.inj (hs₂.symm.trans hs₁)
          subst source₂
          have htarget : target₂ = target₁ := Option.some.inj (hl₂.symm.trans hl₁)
          subst target₂
          have hindex : i₂ = i₁ := Value.reservedRecords_index_eq (congrArg Path.projs hpaths)
          subst i₂
          have hprojs : Q = P := congrArg Prod.fst (he₂.symm.trans he₁)
          subst Q
          rfl

theorem Env.ReservedRecordsRel.resLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω' π (.resLoan res ℓ a₀ α p c vis b₀ β f ts)) :
    ∃ ρ res₀ vis₀ α₀ p₀ c₀ β₀ ts₀, EnvRead Ω ρ (.resLoan res₀ ℓ a₀ α₀ p₀ c₀ vis₀ b₀ β₀ f ts₀) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p p₀ ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.key = (0, ℓ, [a₀, b₀], f, ∅) := hrel.1
  rw [d.eq_of_key hk (optionRel_eq_none_right hrel.2.2)] at hd
  obtain ⟨r, a, w, visₜ, b, ss, rfl⟩ := Value.reservedDescriptor_resLoan hd
  exact ⟨ρ, r, visₜ, a, d.contract, w, b, ss, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRel.resLoan_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ a₀ α p c vis b₀ β f ts)) :
    ∃ ρ res₁ vis₁ α₁ p₁ c₁ β₁ ts₁, EnvRead Ω' ρ (.resLoan res₁ ℓ a₀ α₁ p₁ c₁ vis₁ b₀ β₁ f ts₁) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p₁ p ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.key = (0, ℓ, [a₀, b₀], f, ∅) := hrel.1.symm
  rw [d.eq_of_key hk (optionRel_eq_none_left hrel.2.2)] at hd
  obtain ⟨r, a, w, visₜ, b, ss, rfl⟩ := Value.reservedDescriptor_resLoan hd
  exact ⟨ρ, r, visₜ, a, d.contract, w, b, ss, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRel.resBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {res : Bool} {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p g f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω' π (.resBorrow res ℓ a₀ α p ts b₀ β g f)) :
    ∃ ρ res₀ α₀ ts₀ β₀ g₀ f₀, EnvRead Ω ρ (.resBorrow res₀ ℓ a₀ α₀ p ts₀ b₀ β₀ g₀ f₀) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f f₀ ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.key = (1, ℓ, [a₀, b₀], p, ∅) := hrel.1
  rw [d.eq_of_key hk (optionRel_eq_none_right hrel.2.2)] at hd
  obtain ⟨r, a, ss, b, g', rfl⟩ := Value.reservedDescriptor_resBorrow hd
  exact ⟨ρ, r, a, ss, b, g', d.contract, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRel.resBorrow_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {res : Bool} {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p g f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res ℓ a₀ α p ts b₀ β g f)) :
    ∃ ρ res₁ α₁ ts₁ β₁ g₁ f₁, EnvRead Ω' ρ (.resBorrow res₁ ℓ a₀ α₁ p ts₁ b₀ β₁ g₁ f₁) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f₁ f ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.key = (1, ℓ, [a₀, b₀], p, ∅) := hrel.1.symm
  rw [d.eq_of_key hk (optionRel_eq_none_left hrel.2.2)] at hd
  obtain ⟨r, a, ss, b, g', rfl⟩ := Value.reservedDescriptor_resBorrow hd
  exact ⟨ρ, r, a, ss, b, g', d.contract, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRel.cyclicResLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ ρ vis₀ β₀ ts₀ c₀, EnvRead Ω ρ (.cyclicResLoan vis₀ ℓ Α_c b₀ β₀ f ts₀ c₀) ∧
      ContentSteps D Δ Γ c₀ c ∧
      ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.key = (2, ℓ, [b₀], f, Α_c) := hrel.1
  obtain ⟨c₀, hc₀, hsteps⟩ := optionRel_exists_right hrel.2.2
  rw [d.eq_of_key hk hc₀] at hd
  obtain ⟨v, b, ss, rfl, hb⟩ := Value.reservedDescriptor_cyclicResLoan hd
  exact ⟨ρ, v, b, ss, c₀, hs, hsteps, hp, ht⟩

theorem Env.ReservedRecordsRel.cyclicResLoan_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ ρ vis₁ β₁ ts₁ c₁, EnvRead Ω' ρ (.cyclicResLoan vis₁ ℓ Α_c b₀ β₁ f ts₁ c₁) ∧
      ContentSteps D Δ Γ c c₁ ∧
      ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.key = (2, ℓ, [b₀], f, Α_c) := hrel.1.symm
  obtain ⟨c₁, hc₁, hsteps⟩ := optionRel_exists_left hrel.2.2
  rw [d.eq_of_key hk hc₁] at hd
  obtain ⟨v, b, ss, rfl, hb⟩ := Value.reservedDescriptor_cyclicResLoan hd
  exact ⟨ρ, v, b, ss, c₁, hs, hsteps, hp, ht⟩

theorem Env.ReservedRecordsRel.cyclicResBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {g f p : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω' π (.cyclicResBorrow ℓ Α_c b₀ β g f p ts)) :
    ∃ ρ β₀ ts₀ g₀ f₀, EnvRead Ω ρ (.cyclicResBorrow ℓ Α_c b₀ β₀ g₀ f₀ p ts₀) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f f₀ ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.key = (3, ℓ, [b₀], p, Α_c) := hrel.1
  rw [d.eq_of_key hk (optionRel_eq_none_right hrel.2.2)] at hd
  obtain ⟨b, ss, g', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd
  exact ⟨ρ, b, ss, g', d.contract, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRel.cyclicResBorrow_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {g f p : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β g f p ts)) :
    ∃ ρ β₁ ts₁ g₁ f₁, EnvRead Ω' ρ (.cyclicResBorrow ℓ Α_c b₀ β₁ g₁ f₁ p ts₁) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f₁ f ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.key = (3, ℓ, [b₀], p, Α_c) := hrel.1.symm
  rw [d.eq_of_key hk (optionRel_eq_none_left hrel.2.2)] at hd
  obtain ⟨b, ss, g', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd
  exact ⟨ρ, b, ss, g', d.contract, hs, hrel.2.1, hp, ht⟩

theorem ReservedRecords.rel_refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (rs : List ReservedRecord) : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs rs :=
  ReservedRecords.refl rs

theorem ReservedRecords.rel_trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {rs ss ts : List ReservedRecord}
    (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ss)
    (h' : List.Forall₂ (ReservedRecord.Rel D Δ Γ) ss ts) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ts :=
  ReservedRecords.trans h h'

theorem ReservedRecords.rel_prefix {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {rs ss : List ReservedRecord}
    (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ss) (e : PathElem) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ)
      (ReservedRecords.prefix e rs) (ReservedRecords.prefix e ss) :=
  ReservedRecords.prefix_both h e

end BorrowCheck.LLBCA

end
