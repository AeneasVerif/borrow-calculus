module

public import BorrowCheck.LLBCA.Proofs.Typing.ReservedTransport

@[expose] public section

namespace BorrowCheck.LLBCA

def ReservedDescriptor.stableKey (d : ReservedDescriptor) :=
  (d.family, d.loan, d.realLifetimes, d.base)

/-- Reserved endpoint correspondence for physical transformations. Unlike
    ordinary subtype, a transformation may change the retained CRL current. The
    stored cyclic set is kept, so paired endpoints keep sharing it. -/
def ReservedDescriptor.RelR (R : Value → Value → Prop)
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (a b : ReservedDescriptor) : Prop :=
  a.stableKey = b.stableKey ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular b.contract a.contract ∧
    Option.Rel R a.fixedCurrent b.fixedCurrent ∧ a.cycleSet = b.cycleSet

def ReservedRecord.RelR (R : Value → Value → Prop)
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (a b : ReservedRecord) : Prop :=
  a.1.borrowTrace = b.1.borrowTrace ∧ ReservedDescriptor.RelR R D Δ Γ a.2 b.2

def Value.ReservedRecordsR (R : Value → Value → Prop)
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v w : Value) : Prop :=
  List.Forall₂ (ReservedRecord.RelR R D Δ Γ) v.reservedRecords w.reservedRecords

theorem ReservedDescriptor.RelR.of_rel {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a b : ReservedDescriptor}
    (hR : ∀ {v w}, ContentSteps D Δ Γ v w → R v w) (h : ReservedDescriptor.RelX D Δ Γ a b) :
    ReservedDescriptor.RelR R D Δ Γ a b := by
  have hk := h.1
  have hc := h.2.2
  cases a with
  | mk af al ar ab ac acs ap =>
      cases b with
      | mk bf bl br bb bc bcs bp =>
          simp only [ReservedDescriptor.key, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hk
          refine ⟨rfl, h.2.1, ?_, rfl⟩
          cases hc with
          | none => exact .none
          | some hs => exact .some (hR hs)

theorem ReservedDescriptor.RelR.refl {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (hrefl : ∀ v, R v v)
    (d : ReservedDescriptor) : ReservedDescriptor.RelR R D Δ Γ d d :=
  ⟨rfl, BC.ExtSubtype.refl_ext _, optionRel_refl hrefl _, rfl⟩

theorem Value.ReservedRecordsR.of_subtype {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v w : Value} (hR : ∀ {v w}, ContentSteps D Δ Γ v w → R v w)
    (h : Subtype D Δ (.ext Γ) Α Λ v w) :
    Value.ReservedRecordsR R D Δ Γ v w := by
  have hs := h.reservedRecords
  exact hs.imp (fun _ _ h => ⟨h.1, ReservedDescriptor.RelR.of_rel hR h.2⟩)

theorem Value.ReservedRecordsR.refl {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (hrefl : ∀ v, R v v) (v : Value) :
    Value.ReservedRecordsR R D Δ Γ v v := by
  unfold Value.ReservedRecordsR
  induction v.reservedRecords with
  | nil => exact .nil
  | cons r rs ih => exact .cons ⟨rfl, ReservedDescriptor.RelR.refl hrefl r.2⟩ ih

theorem Value.ReservedRecordsR.trans {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w u : Value}
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (h : Value.ReservedRecordsR R D Δ Γ v w)
    (h' : Value.ReservedRecordsR R D Δ Γ w u) :
    Value.ReservedRecordsR R D Δ Γ v u := by
  have relTrans : ∀ {a b c}, ReservedRecord.RelR R D Δ Γ a b →
      ReservedRecord.RelR R D Δ Γ b c → ReservedRecord.RelR R D Δ Γ a c := by
    intro a b c ha hb
    refine ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, BC.ExtSubtype.trans_ext hb.2.2.1 ha.2.2.1,
      ?_, ha.2.2.2.2.trans hb.2.2.2.2⟩
    have h₀ := ha.2.2.2.1
    have h₁ := hb.2.2.2.1
    generalize a.2.fixedCurrent = ac at h₀ ⊢
    generalize b.2.fixedCurrent = bc at h₀ h₁
    generalize c.2.fixedCurrent = cc at h₁ ⊢
    cases h₀ with
    | none => cases h₁; exact .none
    | some h₀ => cases h₁ with | some h₁ => exact .some (htrans h₀ h₁)
  have chain : ∀ {as bs cs : List ReservedRecord},
      List.Forall₂ (ReservedRecord.RelR R D Δ Γ) as bs →
      List.Forall₂ (ReservedRecord.RelR R D Δ Γ) bs cs →
      List.Forall₂ (ReservedRecord.RelR R D Δ Γ) as cs := by
    intro as bs cs hab
    induction hab generalizing cs with
    | nil => intro hbc; cases hbc; exact .nil
    | cons hab hs ih =>
        intro hbc
        cases hbc with
        | cons hbc ht => exact .cons (relTrans hab hbc) (ih ht)
  exact chain h h'

theorem ReservedDescriptor.RelR.map {R S : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a b : ReservedDescriptor}
    (h : ReservedDescriptor.RelR R D Δ Γ a b) (hm : ∀ {v w}, R v w → S v w) :
    ReservedDescriptor.RelR S D Δ Γ a b := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  have hr := h.2.2.1
  generalize a.fixedCurrent = ac at hr ⊢
  generalize b.fixedCurrent = bc at hr ⊢
  cases hr with
  | none => exact .none
  | some hr => exact .some (hm hr)

theorem Value.ReservedRecordsR.map {R S : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w : Value}
    (h : Value.ReservedRecordsR R D Δ Γ v w) (hm : ∀ {v w}, R v w → S v w) :
    Value.ReservedRecordsR S D Δ Γ v w := by
  exact h.imp (fun _ _ h => ⟨h.1, h.2.map hm⟩)

theorem ReservedRecords.relR_prefix {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {rs ss : List ReservedRecord}
    (h : List.Forall₂ (ReservedRecord.RelR R D Δ Γ) rs ss) (e : PathElem) :
    List.Forall₂ (ReservedRecord.RelR R D Δ Γ) (ReservedRecords.prefix e rs) (ReservedRecords.prefix e ss) := by
  induction h with
  | nil => exact .nil
  | cons h hs ih =>
      refine .cons ⟨?_, h.2⟩ ih
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse =>
          simpa [PathElems.borrowTrace, List.filterMap_cons, PathElem.borrowTrace?] using h.1

theorem Value.ReservedRecordsR.wrap {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w source target : Value} {e : PathElem}
    (h : Value.ReservedRecordsR R D Δ Γ v w)
    (hs : source.reservedRecords = ReservedRecords.prefix e v.reservedRecords)
    (ht : target.reservedRecords = ReservedRecords.prefix e w.reservedRecords) :
    Value.ReservedRecordsR R D Δ Γ source target := by
  unfold Value.ReservedRecordsR
  rw [hs, ht]
  exact ReservedRecords.relR_prefix h e

theorem ReservedRecords.relR_append {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {as bs cs ds : List ReservedRecord}
    (h : List.Forall₂ (ReservedRecord.RelR R D Δ Γ) as bs)
    (h' : List.Forall₂ (ReservedRecord.RelR R D Δ Γ) cs ds) :
    List.Forall₂ (ReservedRecord.RelR R D Δ Γ) (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact h'
  | cons h hs ih => exact .cons h ih

theorem ReservedRecords.relR_prefix_left {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {rs ss : List ReservedRecord} {e : PathElem}
    (h : List.Forall₂ (ReservedRecord.RelR R D Δ Γ) rs ss) (he : e.borrowTrace? = none) :
    List.Forall₂ (ReservedRecord.RelR R D Δ Γ) (ReservedRecords.prefix e rs) ss := by
  induction h with
  | nil => exact .nil
  | cons h hs ih =>
      exact .cons ⟨by simpa [PathElems.borrowTrace, List.filterMap_cons, he] using h.1, h.2⟩ ih

theorem ReservedRecords.relR_prefix_right {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {rs ss : List ReservedRecord} {e : PathElem}
    (h : List.Forall₂ (ReservedRecord.RelR R D Δ Γ) rs ss) (he : e.borrowTrace? = none) :
    List.Forall₂ (ReservedRecord.RelR R D Δ Γ) rs (ReservedRecords.prefix e ss) := by
  induction h with
  | nil => exact .nil
  | cons h hs ih =>
      exact .cons ⟨by simpa [PathElems.borrowTrace, List.filterMap_cons, he] using h.1, h.2⟩ ih

theorem Values.reservedRecords_relR {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), Value.ReservedRecordsR R D Δ Γ vs[i] ws[i]) (offset : Nat) :
    List.Forall₂ (ReservedRecord.RelR R D Δ Γ) (Values.reservedRecords offset vs)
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
          exact ReservedRecords.relR_append (ReservedRecords.relR_prefix (h 0 (by simp)) (.field offset))
            (ih (by simpa using hlen) (fun i hi => h (i + 1) (by simpa using Nat.succ_lt_succ hi)) (offset + 1))

/-- `Subtype.reservedRecords` for any relation `R` of the retained contents containing the
    subtyping steps in the context of the subtyping (e.g. the steps in that context only). -/
theorem Subtype.reservedRecordsR {R : Value → Value → Prop} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} (hR : ∀ {Α Λ a b}, Subtype D Δ Γ Α Λ a b → R a b)
    (hrefl : ∀ v, R v v) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ Γ Α Λ v w) : Value.ReservedRecordsR R D Δ Γ.ctx v w := by
  unfold Value.ReservedRecordsR
  apply Subtype.rec (t := h)
    (motive := fun _ _ v w _ =>
      List.Forall₂ (ReservedRecord.RelR R D Δ Γ.ctx) v.reservedRecords w.reservedRecords)
  case refl => intros; subst_vars; exact Value.ReservedRecordsR.refl hrefl _
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    exact Value.ReservedRecordsR.trans htrans ih₀ ih₁
  case literalValue | symbolicElim | symbolicSubtype =>
    intros; subst_vars; exact .nil
  case ifThenElse =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix
    assumption
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ a₀ b₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.unseal hp, .none, rfl⟩
      (ReservedRecords.relR_prefix ih .loan)
  case resBorrow =>
    intro Α Λ source target res res' ℓ a₀ α α' b₀ β β' p f₀ f f' ts ts' hs ht ha hb hpre hseq hf
        hres
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.unseal hf, .none, rfl⟩ .nil
  case cyclicResLoan =>
    intro Α Λ source target c c' vis vis' ℓ Α_c b₀ β β' f ts ts' hs ht hb hpre hseq hd hsub _ ih
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.refl_ext _, .some (hR hsub), rfl⟩
      (ReservedRecords.relR_prefix ih .loan)
  case cyclicResBorrow =>
    intro Α Λ source target ℓ Α_c b₀ β β' f₀ f f' p ts ts' hs ht hb hpre hf hseq
    subst hs; subst ht
    exact .cons ⟨rfl, rfl, BC.ExtSubtype.unseal hf, .none, rfl⟩ .nil
  case mutBorrow =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix
    assumption
  case cyclicMutBorrow =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix
    assumption
  case deadMutBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | shrBorrow | botBotEmpty
  | fnPtr =>
    intros; subst_vars; exact .nil
  case virtualMutLoan | fakeMutLoan | shrLoan | activatedResLoan | activatedResBorrow | ghost
  | activatedResLoanLeft =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix
    assumption
  case box =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix
    assumption
  case tuple | adt =>
    intros; subst_vars
    apply Values.reservedRecords_relR
    · assumption
    · assumption
  case bot =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix_right (e := .bot) (he := rfl)
    assumption
  case botBotValue =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix
    assumption
  case virtualMutLoanRight | fakeMutLoanRight | shrLoanRight =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix_right (e := .loan) (he := rfl)
    assumption
  case activatedResLoanRight | activatedResBorrowRight =>
    intros; subst_vars
    exact ReservedRecords.relR_prefix_right (Value.ReservedRecordsR.refl hrefl _) (e := .loan) rfl
  case fakeMutLoanDeadLeft | shrLoanDeadLeft | activatedResBorrowLeft =>
    intros; subst_vars
    apply ReservedRecords.relR_prefix_left (e := .loan) (he := rfl)
    assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target c a₀ α f ts vl hs hd hlen hfirst hlast hsubs htos ih
    subst hs
    have hchain : ∀ i (hi : i ≤ (f :: ts).length),
        List.Forall₂ (ReservedRecord.RelR R D Δ Γ.ctx)
          (vl[0]'(by omega)).reservedRecords (vl[i]'(by omega)).reservedRecords := by
      intro i hi'
      induction i with
      | zero => exact Value.ReservedRecordsR.refl hrefl _
      | succ i ih' => exact Value.ReservedRecordsR.trans htrans (ih' (by omega)) (ih i (by omega))
    have he := hchain (f :: ts).length le_rfl
    rw [hfirst, hlast] at he
    exact ReservedRecords.relR_prefix_left he (e := .loan) rfl

def Env.ReservedRecordsRelR (R : Value → Value → Prop)
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ i, Option.Rel (Value.ReservedRecordsR R D Δ Γ) (Ω.lookup i) (Ω'.lookup i)

theorem Env.ReservedRecordsRelR.lookup {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω') {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) :
    ∃ w, Ω'.lookup i = some w ∧ Value.ReservedRecordsR R D Δ Γ v w := by
  have hr := h i
  rw [hl] at hr
  cases he : Ω'.lookup i with
  | none => rw [he] at hr; cases hr
  | some w =>
      rw [he] at hr
      cases hr with
      | some hr => exact ⟨w, rfl, hr⟩

theorem Env.ReservedRecordsRelR.lookup_back {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω') {i : Nat} {w : Value}
    (hl : Ω'.lookup i = some w) :
    ∃ v, Ω.lookup i = some v ∧ Value.ReservedRecordsR R D Δ Γ v w := by
  have hr := h i
  rw [hl] at hr
  cases he : Ω.lookup i with
  | none => rw [he] at hr; cases hr
  | some v =>
      rw [he] at hr
      cases hr with
      | some hr => exact ⟨v, rfl, hr⟩

theorem Value.ReservedRecordsR.origin {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w node : Value} {P : PathElems} {d : ReservedDescriptor}
    (hs : Value.ReservedRecordsR R D Δ Γ v w)
    (hr : Read w P node) (hd : node.reservedDescriptor = some d) :
    ∃ Q source d₀, Read v Q source ∧ source.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR R D Δ Γ d₀ d ∧ Q.borrowTrace = P.borrowTrace := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hr.reservedRecords_mem hd)
  have hi₀ : i < v.reservedRecords.length := by rw [hs.length_eq]; exact hi
  have hp := hs.get hi₀ hi
  simp only [List.get_eq_getElem] at hp
  rw [he] at hp
  obtain ⟨source, hr₀, hd₀⟩ := Value.reservedRecords_read
    (v := v) (P := v.reservedRecords[i].1) (d := v.reservedRecords[i].2) (List.getElem_mem hi₀)
  exact ⟨_, source, _, hr₀, hd₀, hp.2, hp.1⟩

theorem Value.ReservedRecordsR.target {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w node : Value} {P : PathElems} {d : ReservedDescriptor}
    (hs : Value.ReservedRecordsR R D Δ Γ v w)
    (hr : Read v P node) (hd : node.reservedDescriptor = some d) :
    ∃ Q target d₁, Read w Q target ∧ target.reservedDescriptor = some d₁ ∧
      ReservedDescriptor.RelR R D Δ Γ d d₁ ∧ P.borrowTrace = Q.borrowTrace := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hr.reservedRecords_mem hd)
  have hi₁ : i < w.reservedRecords.length := by rw [← hs.length_eq]; exact hi
  have hp := hs.get hi hi₁
  simp only [List.get_eq_getElem] at hp
  rw [he] at hp
  obtain ⟨target, hr₁, hd₁⟩ := Value.reservedRecords_read
    (v := w) (P := w.reservedRecords[i].1) (d := w.reservedRecords[i].2) (List.getElem_mem hi₁)
  exact ⟨_, target, _, hr₁, hd₁, hp.2, hp.1⟩

theorem Env.ReservedRecordsRelR.origin {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω') {π : Path} {v : Value}
    {d : ReservedDescriptor} (hr : EnvRead Ω' π v) (hd : v.reservedDescriptor = some d) :
    ∃ ρ source d₀, EnvRead Ω ρ source ∧ source.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR R D Δ Γ d₀ d ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  cases hr with
  | base hl hi =>
      obtain ⟨root, hl₀, hs⟩ := h.lookup_back hl
      obtain ⟨Q, source, d₀, hr₀, hd₀, hrel, ht⟩ := hs.origin hi hd
      exact ⟨⟨π.pos, Q⟩, source, d₀, .base hl₀ hr₀, hd₀, hrel, rfl, ht⟩

theorem Env.ReservedRecordsRelR.target {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω') {π : Path} {v : Value}
    {d : ReservedDescriptor} (hr : EnvRead Ω π v) (hd : v.reservedDescriptor = some d) :
    ∃ ρ target d₁, EnvRead Ω' ρ target ∧ target.reservedDescriptor = some d₁ ∧
      ReservedDescriptor.RelR R D Δ Γ d d₁ ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  cases hr with
  | base hl hi =>
      obtain ⟨root, hl₁, hs⟩ := h.lookup hl
      obtain ⟨Q, target, d₁, hr₁, hd₁, hrel, ht⟩ := hs.target hi hd
      exact ⟨⟨π.pos, Q⟩, target, d₁, .base hl₁ hr₁, hd₁, hrel, rfl, ht⟩

theorem ReservedDescriptor.RelR.loan {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a b : ReservedDescriptor}
    (h : RelR R D Δ Γ a b) : a.loan = b.loan := congrArg (fun k => k.2.1) h.1

theorem ReservedDescriptor.RelR.side {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a b : ReservedDescriptor}
    (h : RelR R D Δ Γ a b) {loanSide : Bool} (hb : b.Side loanSide) : a.Side loanSide := by
  have he : a.family = b.family := congrArg Prod.fst h.1
  simpa only [ReservedDescriptor.Side, ← he] using hb

theorem ReservedDescriptor.eq_of_stableKey {d : ReservedDescriptor} {family : Nat} {ℓ : LoanId}
    {ls : List Lifetime} {base : BC.Value}
    (h : d.stableKey = (family, ℓ, ls, base)) :
    d = ⟨family, ℓ, ls, base, d.fixedCurrent, d.cycleSet, d.contract⟩ := by
  cases d with
  | mk k id reals τ current cycle bound =>
      simp only [ReservedDescriptor.stableKey, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl

theorem Env.ReservedRecordsRelR.unique {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω') (loanSide : Bool)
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

private theorem Option.rel_none_right {R : α → β → Prop} {x : Option α}
    (h : Option.Rel R x none) : x = none := by cases h; rfl

private theorem Option.rel_none_left {R : α → β → Prop} {y : Option β}
    (h : Option.Rel R none y) : y = none := by cases h; rfl

private theorem Option.rel_some_right {R : α → β → Prop} {x : Option α} {y : β}
    (h : Option.Rel R x (some y)) : ∃ a, x = some a ∧ R a y := by
  cases h with
  | some hr => exact ⟨_, rfl, hr⟩

private theorem Option.rel_some_left {R : α → β → Prop} {x : α} {y : Option β}
    (h : Option.Rel R (some x) y) : ∃ b, y = some b ∧ R x b := by
  cases h with
  | some hr => exact ⟨_, rfl, hr⟩

theorem Env.ReservedRecordsRelR.resLoan_origin {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω' π (.resLoan res ℓ a₀ α p c vis b₀ β f ts)) :
    ∃ ρ res₀ vis₀ α₀ p₀ c₀ β₀ ts₀, EnvRead Ω ρ (.resLoan res₀ ℓ a₀ α₀ p₀ c₀ vis₀ b₀ β₀ f ts₀) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p p₀ ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.stableKey = (0, ℓ, [a₀, b₀], f) := hrel.1
  have hnone := Option.rel_none_right hrel.2.2.1
  rw [d.eq_of_stableKey hk, hnone] at hd
  obtain ⟨r, a, w, visₜ, b, ss, rfl⟩ := Value.reservedDescriptor_resLoan hd
  exact ⟨ρ, r, visₜ, a, d.contract, w, b, ss, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRelR.resLoan_target {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ a₀ α p c vis b₀ β f ts)) :
    ∃ ρ res₁ vis₁ α₁ p₁ c₁ β₁ ts₁, EnvRead Ω' ρ (.resLoan res₁ ℓ a₀ α₁ p₁ c₁ vis₁ b₀ β₁ f ts₁) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p₁ p ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.stableKey = (0, ℓ, [a₀, b₀], f) := hrel.1.symm
  have hnone := Option.rel_none_left hrel.2.2.1
  rw [d.eq_of_stableKey hk, hnone] at hd
  obtain ⟨r, a, w, visₜ, b, ss, rfl⟩ := Value.reservedDescriptor_resLoan hd
  exact ⟨ρ, r, visₜ, a, d.contract, w, b, ss, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRelR.resBorrow_origin {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {res : Bool} {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p g f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω' π (.resBorrow res ℓ a₀ α p ts b₀ β g f)) :
    ∃ ρ res₀ α₀ ts₀ β₀ g₀ f₀, EnvRead Ω ρ (.resBorrow res₀ ℓ a₀ α₀ p ts₀ b₀ β₀ g₀ f₀) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f f₀ ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.stableKey = (1, ℓ, [a₀, b₀], p) := hrel.1
  have hnone := Option.rel_none_right hrel.2.2.1
  rw [d.eq_of_stableKey hk, hnone] at hd
  obtain ⟨r, a, ss, b, g', rfl⟩ := Value.reservedDescriptor_resBorrow hd
  exact ⟨ρ, r, a, ss, b, g', d.contract, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRelR.resBorrow_target {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {res : Bool} {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p g f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res ℓ a₀ α p ts b₀ β g f)) :
    ∃ ρ res₁ α₁ ts₁ β₁ g₁ f₁, EnvRead Ω' ρ (.resBorrow res₁ ℓ a₀ α₁ p ts₁ b₀ β₁ g₁ f₁) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f₁ f ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.stableKey = (1, ℓ, [a₀, b₀], p) := hrel.1.symm
  have hnone := Option.rel_none_left hrel.2.2.1
  rw [d.eq_of_stableKey hk, hnone] at hd
  obtain ⟨r, a, ss, b, g', rfl⟩ := Value.reservedDescriptor_resBorrow hd
  exact ⟨ρ, r, a, ss, b, g', d.contract, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRelR.cyclicResLoan_origin {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ ρ vis₀ β₀ ts₀ c₀, EnvRead Ω ρ (.cyclicResLoan vis₀ ℓ Α_c b₀ β₀ f ts₀ c₀) ∧
      R c₀ c ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.stableKey = (2, ℓ, [b₀], f) := hrel.1
  have hcs : d.cycleSet = Α_c := hrel.2.2.2
  obtain ⟨c₀, hcur, hR⟩ := Option.rel_some_right hrel.2.2.1
  rw [d.eq_of_stableKey hk, hcur, hcs] at hd
  obtain ⟨v, b, ss, rfl, hb⟩ := Value.reservedDescriptor_cyclicResLoan hd
  exact ⟨ρ, v, b, ss, c₀, hs, hR, hp, ht⟩

theorem Env.ReservedRecordsRelR.cyclicResLoan_target {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hr : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ ρ vis₁ β₁ ts₁ c₁, EnvRead Ω' ρ (.cyclicResLoan vis₁ ℓ Α_c b₀ β₁ f ts₁ c₁) ∧
      R c c₁ ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.stableKey = (2, ℓ, [b₀], f) := hrel.1.symm
  have hcs : d.cycleSet = Α_c := hrel.2.2.2.symm
  obtain ⟨c₁, hcur, hR⟩ := Option.rel_some_left hrel.2.2.1
  rw [d.eq_of_stableKey hk, hcur, hcs] at hd
  obtain ⟨v, b, ss, rfl, hb⟩ := Value.reservedDescriptor_cyclicResLoan hd
  exact ⟨ρ, v, b, ss, c₁, hs, hR, hp, ht⟩

theorem Env.ReservedRecordsRelR.cyclicResBorrow_origin {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {b₀ : Lifetime} {β : Option Lifetime}
    {g f p : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω' π (.cyclicResBorrow ℓ Α_c b₀ β g f p ts)) :
    ∃ ρ β₀ ts₀ g₀ f₀, EnvRead Ω ρ (.cyclicResBorrow ℓ Α_c b₀ β₀ g₀ f₀ p ts₀) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f f₀ ∧ ρ.pos = π.pos ∧ ρ.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d, hs, hd, hrel, hp, ht⟩ := h.origin hr rfl
  have hk : d.stableKey = (3, ℓ, [b₀], p) := hrel.1
  have hcs : d.cycleSet = Α_c := hrel.2.2.2
  have hnone := Option.rel_none_right hrel.2.2.1
  rw [d.eq_of_stableKey hk, hnone, hcs] at hd
  obtain ⟨b, ss, g', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd
  exact ⟨ρ, b, ss, g', d.contract, hs, hrel.2.1, hp, ht⟩

theorem Env.ReservedRecordsRelR.cyclicResBorrow_target {R : Value → Value → Prop}
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {b₀ : Lifetime} {β : Option Lifetime}
    {g f p : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β g f p ts)) :
    ∃ ρ β₁ ts₁ g₁ f₁, EnvRead Ω' ρ (.cyclicResBorrow ℓ Α_c b₀ β₁ g₁ f₁ p ts₁) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f₁ f ∧ ρ.pos = π.pos ∧ π.projs.borrowTrace = ρ.projs.borrowTrace := by
  obtain ⟨ρ, target, d, hs, hd, hrel, hp, ht⟩ := h.target hr rfl
  have hk : d.stableKey = (3, ℓ, [b₀], p) := hrel.1.symm
  have hcs : d.cycleSet = Α_c := hrel.2.2.2.symm
  have hnone := Option.rel_none_left hrel.2.2.1
  rw [d.eq_of_stableKey hk, hnone, hcs] at hd
  obtain ⟨b, ss, g', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd
  exact ⟨ρ, b, ss, g', d.contract, hs, hrel.2.1, hp, ht⟩

end BorrowCheck.LLBCA

end
