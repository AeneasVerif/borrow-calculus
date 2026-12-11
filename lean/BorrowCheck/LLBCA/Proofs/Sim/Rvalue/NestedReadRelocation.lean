module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The source heads which a nonempty proof-side `MutRead` can cross. -/
def Value.mutableSpineHead : Value → Bool
  | .box .. | .mutBorrow .. | .bot .. | .tuple .. | .adt .. | .fakeMutLoan .. => true
  | .resLoan res .. => res
  | _ => false

theorem MutRead.ancestor_head {root current witness : Value} {P Q : PathElems}
    (hcut : MutRead root P current) (hr : Read root Q witness)
    (hp : Q <+: P) (hne : Q ≠ P) : witness.mutableSpineHead = true := by
  rcases ancestor_descendable hcut hr hp hne with
    ⟨c, rfl⟩ | ⟨ℓ, a₀, a, p₀, p, c, rfl⟩ | ⟨c, t, rfl⟩ | ⟨cs, rfl⟩ |
    ⟨T, n, cons, as, ts, cs, _, _, _, rfl⟩ | ⟨a, c, rfl⟩ |
    ⟨ℓ, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem Write.mutableSpineHead_eq {v w new : Value} {P : PathElems}
    (h : Write v P new w) (hne : P ≠ []) :
    v.mutableSpineHead = w.mutableSpineHead := by
  cases h with
  | base hp hw => exact (hne hp).elim
  | var hv hp hw hi | derefBox hv hp hw hi | derefMutBorrow hv hp hw hi | pinnedMutBorrow hv hp hw hi
  | cyclicMutBorrow hv hp hw hi | virtualMutLoan hv hp hw hi
  | fakeMutLoan hv hp hw hi | shrLoan hv hp hw hi | bot hv hp hw hi | deadMutBorrow hv hp hw hi | deadShrBorrow hv hp hw hi
  | resLoan hv hp hw hi | cyclicResLoan hv hp hw hi
  | activatedResLoan hv hp hw hi | activatedResBorrow hv hp hw hi =>
      subst hv; subst hw
      rfl
  | fieldTuple hv hg hp hw hi | fieldAdt hv hg hp hw hi | fieldVariants hv hg hp hw hi =>
      subst hv; subst hw
      rfl
  | ifThenElse hv hp hw hi =>
      subst hv; subst hw
      rfl

/-- Physical path correspondence for inserting one retained `loan` child.
The outside alternative excludes the moved region, making it functional. -/
inductive NestedPath (cut source target : PathElems) : Prop where
  | outside : ¬ cut <+: source → target = source → NestedPath cut source target
  | inside : ∀ {Q}, source = cut ++ Q → target = cut ++ (.loan :: Q) →
      NestedPath cut source target

theorem NestedPath.functional {cut source target target' : PathElems}
    (h : NestedPath cut source target) (h' : NestedPath cut source target') :
    target = target' := by
  cases h with
  | outside hn he =>
      cases h' with
      | outside hn' he' => exact he.trans he'.symm
      | inside hs ht => exact (hn (hs ▸ List.prefix_append cut _)).elim
  | inside hs ht =>
      cases h' with
      | outside hn he => exact (hn (hs ▸ List.prefix_append cut _)).elim
      | inside hs' ht' =>
          have he := List.append_cancel_left (hs.symm.trans hs')
          subst he
          exact ht.trans ht'.symm

theorem MutRead.nest_stable_read {root out current new witness : Value}
    {P Q : PathElems} (hcut : MutRead root P current)
    (hwrite : Write root P new out) (hchild : new.childAt .loan = some current)
    (hstable : witness.mutableSpineHead = false) (hr : Read root Q witness) :
    ∃ R, NestedPath P Q R ∧ Read out R witness := by
  classical
  by_cases hp : P <+: Q
  · obtain ⟨S, rfl⟩ := hp
    obtain ⟨mid, hleft, hright⟩ := hr.split
    have he := hleft.det hcut.toRead
    subst mid
    refine ⟨P ++ (.loan :: S), .inside rfl rfl, ?_⟩
    exact hwrite.readback.append (Read.cons_iff.mpr ⟨current, hchild, hright⟩)
  · by_cases hq : Q <+: P
    · have hne : Q ≠ P := by
        rintro rfl
        exact hp List.prefix_rfl
      have hh := hcut.ancestor_head hr hq hne
      rw [hstable] at hh
      cases hh
    · exact ⟨Q, .outside hp rfl, (hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hr⟩

theorem MutRead.nest_stable_origin {root out current new witness : Value}
    {P R : PathElems} (hcut : MutRead root P current)
    (hwrite : Write root P new out)
    (honly : ∀ e c, new.childAt e = some c → e = .loan ∧ c = current)
    (hne : witness ≠ new) (hstable : witness.mutableSpineHead = false)
    (hr : Read out R witness) :
    ∃ Q, NestedPath P Q R ∧ Read root Q witness := by
  rcases write_read_cases hwrite hr with ⟨hdisj, hold⟩ |
    ⟨S, rfl, hnew⟩ | ⟨S, hp, hS, old, hold, hw⟩
  · exact ⟨R, .outside hdisj.1 rfl, hold⟩
  · cases S with
    | nil =>
        have he := hnew.det (.base rfl rfl)
        exact (hne he).elim
    | cons e S =>
        obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hnew
        obtain ⟨rfl, rfl⟩ := honly e c hc
        exact ⟨P ++ S, .inside rfl rfl, hcut.toRead.append hi⟩
  · have hpre : R <+: P := ⟨S, hp.symm⟩
    have hnot : R ≠ P := by
      intro he
      have hlen := congrArg List.length hp
      simp only [he, List.length_append] at hlen
      have hs : S = [] := List.length_eq_zero_iff.mp (by omega)
      exact hS hs
    have hh := hcut.ancestor_head hold hpre hnot
    rw [hw.mutableSpineHead_eq hS, hstable] at hh
    cases hh

theorem MutRead.nest_stable_origin_or_new {root out current new witness : Value}
    {P R : PathElems} (hcut : MutRead root P current)
    (hwrite : Write root P new out)
    (honly : ∀ e c, new.childAt e = some c → e = .loan ∧ c = current)
    (hstable : witness.mutableSpineHead = false) (hr : Read out R witness) :
    (∃ Q, NestedPath P Q R ∧ Read root Q witness) ∨ (R = P ∧ witness = new) := by
  rcases write_read_cases hwrite hr with ⟨hdisj, hold⟩ |
    ⟨S, rfl, hnew⟩ | ⟨S, hp, hS, old, hold, hw⟩
  · exact Or.inl ⟨R, .outside hdisj.1 rfl, hold⟩
  · cases S with
    | nil => exact Or.inr ⟨by simp, hnew.det (.base rfl rfl)⟩
    | cons e S =>
        obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hnew
        obtain ⟨rfl, rfl⟩ := honly e c hc
        exact Or.inl ⟨P ++ S, .inside rfl rfl, hcut.toRead.append hi⟩
  · have hpre : R <+: P := ⟨S, hp.symm⟩
    have hnot : R ≠ P := by
      intro he
      have hlen := congrArg List.length hp
      simp only [he, List.length_append] at hlen
      exact hS (List.length_eq_zero_iff.mp (by omega))
    have hh := hcut.ancestor_head hold hpre hnot
    rw [hw.mutableSpineHead_eq hS, hstable] at hh
    cases hh

private theorem Write.nested_mutBorrow_source {source new : Value} {P : PathElems}
    {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hw : Write source P new (.mutBorrow ℓ a₀ a p₀ p c)) (hne : P ≠ []) :
    ∃ c₀, source = .mutBorrow ℓ a₀ a p₀ p c₀ := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | derefMutBorrow hv hp ho hi =>
      injection ho
      subst_vars
      exact ⟨_, rfl⟩
  | var hv hp ho hi | derefBox hv hp ho hi
  | cyclicMutBorrow hv hp ho hi | pinnedMutBorrow hv hp ho hi | virtualMutLoan hv hp ho hi
  | fakeMutLoan hv hp ho hi | shrLoan hv hp ho hi | bot hv hp ho hi | deadMutBorrow hv hp ho hi | deadShrBorrow hv hp ho hi 
  | resLoan hv hp ho hi | cyclicResLoan hv hp ho hi
  | activatedResLoan hv hp ho hi | activatedResBorrow hv hp ho hi => cases ho
  | fieldTuple hv hg hp ho hi | fieldAdt hv hg hp ho hi | fieldVariants hv hg hp ho hi => cases ho
  | ifThenElse hv hp ho hi => cases ho

private theorem Write.nested_mutBorrow_target {target new : Value} {P : PathElems}
    {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hw : Write (.mutBorrow ℓ a₀ a p₀ p c) P new target) (hne : P ≠ []) :
    ∃ c₁, target = .mutBorrow ℓ a₀ a p₀ p c₁ := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | derefMutBorrow hv hp ho hi =>
      injection hv
      subst_vars
      exact ⟨_, rfl⟩
  | var hv hp ho hi | derefBox hv hp ho hi
  | cyclicMutBorrow hv hp ho hi | pinnedMutBorrow hv hp ho hi | virtualMutLoan hv hp ho hi
  | fakeMutLoan hv hp ho hi | shrLoan hv hp ho hi | bot hv hp ho hi | deadMutBorrow hv hp ho hi | deadShrBorrow hv hp ho hi 
  | resLoan hv hp ho hi | cyclicResLoan hv hp ho hi
  | activatedResLoan hv hp ho hi | activatedResBorrow hv hp ho hi => cases hv
  | fieldTuple hv hg hp ho hi | fieldAdt hv hg hp ho hi | fieldVariants hv hg hp ho hi => cases hv
  | ifThenElse hv hp ho hi => cases hv

theorem MutRead.nest_mutBorrow_read {root out current new : Value}
    {P Q : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
    {p₀ p : BC.Ty} {c : Value} (hcut : MutRead root P current)
    (hwrite : Write root P new out) (hchild : new.childAt .loan = some current)
    (hr : Read root Q (.mutBorrow ℓ a₀ a p₀ p c)) :
    ∃ R c', NestedPath P Q R ∧ Read out R (.mutBorrow ℓ a₀ a p₀ p c') := by
  classical
  by_cases hp : P <+: Q
  · obtain ⟨S, rfl⟩ := hp
    obtain ⟨mid, hleft, hright⟩ := hr.split
    have he := hleft.det hcut.toRead
    subst mid
    exact ⟨P ++ (.loan :: S), c, .inside rfl rfl,
      hwrite.readback.append (Read.cons_iff.mpr ⟨current, hchild, hright⟩)⟩
  · by_cases hq : Q <+: P
    · obtain ⟨S, rfl⟩ := hq
      have hS : S ≠ [] := by
        rintro rfl
        exact hp (by simp)
      obtain ⟨old, middle, hold, hinner, houter⟩ := hwrite.split
      have he := hold.det hr
      subst old
      obtain ⟨c', rfl⟩ := hinner.nested_mutBorrow_target hS
      exact ⟨Q, c', .outside hp rfl, houter.readback⟩
    · exact ⟨Q, c, .outside hp rfl, (hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hr⟩

theorem MutRead.nest_mutBorrow_origin {root out current new : Value}
    {P R : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
    {p₀ p : BC.Ty} {c : Value} (hcut : MutRead root P current)
    (hwrite : Write root P new out) (hchild : new.childAt .loan = some current)
    (honly : ∀ e c, new.childAt e = some c → e = .loan ∧ c = current)
    (hr : Read out R (.mutBorrow ℓ a₀ a p₀ p c)) :
    ∃ Q c', NestedPath P Q R ∧ Read root Q (.mutBorrow ℓ a₀ a p₀ p c') := by
  rcases write_read_cases hwrite hr with ⟨hdisj, hold⟩ |
    ⟨S, rfl, hnew⟩ | ⟨S, hp, hS, old, hold, hw⟩
  · exact ⟨R, c, .outside hdisj.1 rfl, hold⟩
  · cases S with
    | nil =>
        have he := hnew.det (.base rfl rfl)
        rw [← he] at hchild
        simp [Value.childAt] at hchild
    | cons e S =>
        obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hnew
        obtain ⟨rfl, rfl⟩ := honly e child hc
        exact ⟨P ++ S, c, .inside rfl rfl, hcut.toRead.append hi⟩
  · have hnot : ¬ P <+: R := by
      intro he
      have hlen := he.length_le
      rw [hp, List.length_append] at hlen
      exact hS (List.length_eq_zero_iff.mp (by omega))
    obtain ⟨c', rfl⟩ := hw.nested_mutBorrow_source hS
    exact ⟨R, c', .outside hnot rfl, hold⟩

private theorem Write.nested_resLoan_source {source new : Value} {P : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hw : Write source P new (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) (hne : P ≠ []) :
    ∃ c₀, source = .resLoan res ℓ a₀ a p c₀ vis b₀ b f ts := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | resLoan hv hp ho hi =>
      cases ho
      exact ⟨_, hv⟩
  | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | virtualMutLoan hv hp ho
  | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho | deadMutBorrow hv hp ho | deadShrBorrow hv hp ho | cyclicResLoan hv hp ho
  | activatedResLoan hv hp ho | activatedResBorrow hv hp ho | fieldTuple hv hg hp ho
  | fieldAdt hv hg hp ho | fieldVariants hv hg hp ho | ifThenElse hv hp ho => cases ho

private theorem Write.nested_resLoan_target {target new : Value} {P : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hw : Write (.resLoan res ℓ a₀ a p c vis b₀ b f ts) P new target) (hne : P ≠ []) :
    ∃ c₁, target = .resLoan res ℓ a₀ a p c₁ vis b₀ b f ts := by
  cases hw with
  | base hp ho => exact (hne hp).elim
  | resLoan hv hp ho hi =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv 
  | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | fieldTuple hv
  | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

theorem MutRead.nest_resLoan_read {root out current new : Value} {P Q : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hcut : MutRead root P current) (hwrite : Write root P new out)
    (hchild : new.childAt .loan = some current)
    (hr : Read root Q (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
    ∃ R c', NestedPath P Q R ∧ Read out R (.resLoan res ℓ a₀ a p c' vis b₀ b f ts) := by
  classical
  by_cases hp : P <+: Q
  · obtain ⟨S, rfl⟩ := hp
    obtain ⟨mid, hleft, hright⟩ := hr.split
    cases hleft.det hcut.toRead
    exact ⟨P ++ (.loan :: S), c, .inside rfl rfl,
      hwrite.readback.append (Read.cons_iff.mpr ⟨current, hchild, hright⟩)⟩
  · by_cases hq : Q <+: P
    · obtain ⟨S, rfl⟩ := hq
      have hS : S ≠ [] := by rintro rfl; exact hp (by simp)
      obtain ⟨old, middle, hold, hinner, houter⟩ := hwrite.split
      cases hold.det hr
      obtain ⟨c', rfl⟩ := hinner.nested_resLoan_target hS
      exact ⟨Q, c', .outside hp rfl, houter.readback⟩
    · exact ⟨Q, c, .outside hp rfl, (hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hr⟩

theorem MutRead.nest_resLoan_origin {root out current new : Value} {P R : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hcut : MutRead root P current) (hwrite : Write root P new out)
    (honly : ∀ e c, new.childAt e = some c → e = .loan ∧ c = current)
    (hr : Read out R (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
    (∃ Q c', NestedPath P Q R ∧ Read root Q (.resLoan res ℓ a₀ a p c' vis b₀ b f ts)) ∨
      (R = P ∧ Value.resLoan res ℓ a₀ a p c vis b₀ b f ts = new) := by
  rcases write_read_cases hwrite hr with ⟨hdisj, hold⟩ |
    ⟨S, rfl, hnew⟩ | ⟨S, hp, hS, old, hold, hw⟩
  · exact .inl ⟨R, c, .outside hdisj.1 rfl, hold⟩
  · cases S with
    | nil => exact .inr ⟨by simp, hnew.det (.base rfl rfl)⟩
    | cons e S =>
        obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hnew
        obtain ⟨rfl, rfl⟩ := honly e child hc
        exact .inl ⟨P ++ S, c, .inside rfl rfl, hcut.toRead.append hi⟩
  · have hnot : ¬ P <+: R := by
      intro he
      have hlen := he.length_le
      rw [hp, List.length_append] at hlen
      exact hS (List.length_eq_zero_iff.mp (by omega))
    obtain ⟨c', rfl⟩ := hw.nested_resLoan_source hS
    exact .inl ⟨R, c', .outside hnot rfl, hold⟩

def Env.NestedPath (i : Nat) (cut : PathElems) (source target : Path) : Prop :=
  source.pos = target.pos ∧
    (source.pos = i → BorrowCheck.LLBCA.NestedPath cut source.projs target.projs) ∧
    (source.pos ≠ i → source.projs = target.projs)

theorem Env.NestedPath.at {i : Nat} {cut P Q : PathElems} (h : BorrowCheck.LLBCA.NestedPath cut P Q) :
    Env.NestedPath i cut ⟨i, P⟩ ⟨i, Q⟩ :=
  ⟨rfl, fun _ => h, fun hn => (hn rfl).elim⟩

theorem Env.NestedPath.away {i : Nat} {cut : PathElems} (π : Path) (hi : π.pos ≠ i) :
    Env.NestedPath i cut π π :=
  ⟨rfl, fun he => (hi he).elim, fun _ => rfl⟩

theorem Env.NestedPath.functional {i : Nat} {cut : PathElems} {source target target' : Path}
    (h : Env.NestedPath i cut source target) (h' : Env.NestedPath i cut source target') :
    target = target' := by
  have hpos := h.1.symm.trans h'.1
  have hprojs : target.projs = target'.projs := by
    by_cases hi : source.pos = i
    · exact (h.2.1 hi).functional (h'.2.1 hi)
    · exact (h.2.2 hi).symm.trans (h'.2.2 hi)
  cases target
  cases target'
  cases hpos
  cases hprojs
  rfl

/-- The source path is not a strict ancestor of the cut `⟨i, cut⟩`. -/
def Env.NotAboveCut (i : Nat) (cut : PathElems) (source : Path) : Prop :=
  ¬ (source.pos = i ∧ source.projs <+: cut ∧ source.projs ≠ cut)

theorem Env.NestedPath.injective {i : Nat} {cut : PathElems} {source source' target : Path}
    (h : Env.NestedPath i cut source target) (h' : Env.NestedPath i cut source' target) :
    source = source' := by
  have hpos : source.pos = source'.pos := h.1.trans h'.1.symm
  have hprojs : source.projs = source'.projs := by
    by_cases hi : source.pos = i
    · have hc := h.2.1 hi
      have hc' := h'.2.1 (hpos ▸ hi)
      cases hc with
      | outside hn he =>
          cases hc' with
          | outside hn' he' => exact he.symm.trans he'
          | inside hs ht =>
              exfalso
              apply hn
              rw [← he, ht]
              exact List.prefix_append _ _
      | inside hs ht =>
          cases hc' with
          | outside hn' he' =>
              exfalso
              apply hn'
              rw [← he', ht]
              exact List.prefix_append _ _
          | inside hs' ht' =>
              have he := List.cons_injective (List.append_cancel_left (ht.symm.trans ht'))
              subst he
              exact hs.trans hs'.symm
    · exact (h.2.2 hi).trans (h'.2.2 (hpos ▸ hi)).symm
  cases source
  cases source'
  cases hpos
  cases hprojs
  rfl

theorem Env.NestedPath.append {i : Nat} {cut : PathElems} {source target : Path}
    (h : Env.NestedPath i cut source target ∧ Env.NotAboveCut i cut source) (e : PathElem) :
    Env.NestedPath i cut (source ++ [e]) (target ++ [e]) ∧
      Env.NotAboveCut i cut (source ++ [e]) := by
  obtain ⟨⟨hpos, hin, hout⟩, hna⟩ := h
  refine ⟨⟨by simpa using hpos, fun hi => ?_, fun hi => ?_⟩, fun ⟨hi, hp, hne⟩ => ?_⟩
  · simp only [Path.append_pos, Path.append_projs] at hi ⊢
    cases hin hi with
    | outside hn he =>
        refine .outside (fun hc => ?_) (by rw [he])
        rcases List.prefix_concat_iff.mp hc with hc | hc
        · exact hna ⟨hi, hc ▸ List.prefix_append _ _, by
            intro he'
            have := congrArg List.length hc
            rw [he', List.length_append] at this
            simp at this⟩
        · exact hn hc
    | inside hs ht => exact .inside (by rw [hs, List.append_assoc]) (by rw [ht]; simp)
  · simp only [Path.append_pos, Path.append_projs] at hi ⊢
    rw [hout hi]
  · simp only [Path.append_pos, Path.append_projs] at hi hp hne
    exact hna ⟨hi, (List.prefix_append _ _).trans hp, fun he => by
      rw [he] at hp
      have := hp.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega⟩

/-- A stable head read in the source is never a strict ancestor of a mutable cut. -/
theorem Env.NotAboveCut.of_stable {Ω : Env} {i : Nat} {P : PathElems}
    {root current witness : Value} {π : Path}
    (hl : Ω.lookup i = some root) (hc : MutRead root P current)
    (hstable : witness.mutableSpineHead = false) (hr : EnvRead Ω π witness) :
    Env.NotAboveCut i P π := by
  rintro ⟨hi, hp, hne⟩
  cases hr with
  | base hlook hread =>
      rw [hi, hl] at hlook
      cases hlook
      have hh := hc.ancestor_head hread hp hne
      rw [hstable] at hh
      cases hh

theorem EnvWrite.nest_stable_read {Ω Ω' : Env} {i : Nat} {P : PathElems}
    {root current new witness : Value} {π : Path}
    (hl : Ω.lookup i = some root) (hc : MutRead root P current)
    (hw : EnvWrite Ω ⟨i, P⟩ new Ω') (hchild : new.childAt .loan = some current)
    (hstable : witness.mutableSpineHead = false) (hr : EnvRead Ω π witness) :
    ∃ ρ, Env.NestedPath i P π ρ ∧ EnvRead Ω' ρ witness := by
  cases hw with
  | @base old out hlook hwrite he =>
      have heq := Option.some.inj (hlook.symm.trans hl)
      subst old
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : π.pos = i
          · rw [hi, hl] at hlook'
            cases hlook'
            obtain ⟨Q, hQ, hread'⟩ := hc.nest_stable_read hwrite hchild hstable hread
            refine ⟨⟨i, Q⟩, ?_, .base (Env.lookup_update_self hl) hread'⟩
            exact ⟨hi, fun _ => hQ, fun hn => (hn hi).elim⟩
          · refine ⟨π, .away π hi, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem EnvWrite.nest_stable_origin {Ω Ω' : Env} {i : Nat} {P : PathElems}
    {root current new witness : Value} {ρ : Path}
    (hl : Ω.lookup i = some root) (hc : MutRead root P current)
    (hw : EnvWrite Ω ⟨i, P⟩ new Ω')
    (honly : ∀ e c, new.childAt e = some c → e = .loan ∧ c = current)
    (hstable : witness.mutableSpineHead = false) (hr : EnvRead Ω' ρ witness) :
    (∃ π, Env.NestedPath i P π ρ ∧ EnvRead Ω π witness) ∨
      (ρ = ⟨i, P⟩ ∧ witness = new) := by
  cases hw with
  | @base old out hlook hwrite he =>
      have heq := Option.some.inj (hlook.symm.trans hl)
      subst old
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : ρ.pos = i
          · rw [hi, Env.lookup_update_self hl] at hlook'
            cases hlook'
            rcases hc.nest_stable_origin_or_new hwrite honly hstable hread with
              ⟨Q, hQ, hread'⟩ | ⟨hQ, hv⟩
            · refine Or.inl ⟨⟨i, Q⟩, ?_, .base hl hread'⟩
              exact ⟨hi.symm, fun _ => hQ, fun hn => (hn rfl).elim⟩
            · refine Or.inr ⟨?_, hv⟩
              cases ρ
              cases hi
              cases hQ
              rfl
          · refine Or.inl ⟨ρ, .away ρ hi, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem EnvWrite.nest_mutBorrow_read {Ω Ω' : Env} {i : Nat} {P : PathElems}
    {root current new : Value} {π : Path} {ℓ : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hl : Ω.lookup i = some root) (hc : MutRead root P current)
    (hw : EnvWrite Ω ⟨i, P⟩ new Ω') (hchild : new.childAt .loan = some current)
    (hr : EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c)) :
    ∃ ρ c', Env.NestedPath i P π ρ ∧ EnvRead Ω' ρ (.mutBorrow ℓ a₀ a p₀ p c') := by
  cases hw with
  | @base old out hlook hwrite he =>
      have heq := Option.some.inj (hlook.symm.trans hl)
      subst old
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : π.pos = i
          · rw [hi, hl] at hlook'
            cases hlook'
            obtain ⟨Q, c', hQ, hread'⟩ := hc.nest_mutBorrow_read hwrite hchild hread
            refine ⟨⟨i, Q⟩, c', ?_, .base (Env.lookup_update_self hl) hread'⟩
            exact ⟨hi, fun _ => hQ, fun hn => (hn hi).elim⟩
          · refine ⟨π, c, .away π hi, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem EnvWrite.nest_mutBorrow_origin {Ω Ω' : Env} {i : Nat} {P : PathElems}
    {root current new : Value} {ρ : Path} {ℓ : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hl : Ω.lookup i = some root) (hc : MutRead root P current)
    (hw : EnvWrite Ω ⟨i, P⟩ new Ω') (hchild : new.childAt .loan = some current)
    (honly : ∀ e c, new.childAt e = some c → e = .loan ∧ c = current)
    (hr : EnvRead Ω' ρ (.mutBorrow ℓ a₀ a p₀ p c)) :
    ∃ π c', Env.NestedPath i P π ρ ∧ EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c') := by
  cases hw with
  | @base old out hlook hwrite he =>
      have heq := Option.some.inj (hlook.symm.trans hl)
      subst old
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : ρ.pos = i
          · rw [hi, Env.lookup_update_self hl] at hlook'
            cases hlook'
            obtain ⟨Q, c', hQ, hread'⟩ := hc.nest_mutBorrow_origin hwrite hchild honly hread
            refine ⟨⟨i, Q⟩, c', ?_, .base hl hread'⟩
            exact ⟨hi.symm, fun _ => hQ, fun hn => (hn rfl).elim⟩
          · refine ⟨ρ, c, .away ρ hi, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem EnvWrite.nest_resLoan_read {Ω Ω' : Env} {i : Nat} {P : PathElems}
    {root current new : Value} {π : Path}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hl : Ω.lookup i = some root) (hc : MutRead root P current)
    (hw : EnvWrite Ω ⟨i, P⟩ new Ω') (hchild : new.childAt .loan = some current)
    (hr : EnvRead Ω π (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
    ∃ ρ c', Env.NestedPath i P π ρ ∧ EnvRead Ω' ρ (.resLoan res ℓ a₀ a p c' vis b₀ b f ts) := by
  cases hw with
  | @base old out hlook hwrite he =>
      cases Option.some.inj (hlook.symm.trans hl)
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : π.pos = i
          · rw [hi, hl] at hlook'
            cases hlook'
            obtain ⟨Q, c', hQ, hread'⟩ := hc.nest_resLoan_read hwrite hchild hread
            exact ⟨⟨i, Q⟩, c', ⟨hi, fun _ => hQ, fun hn => (hn hi).elim⟩,
              .base (Env.lookup_update_self hl) hread'⟩
          · refine ⟨π, c, .away π hi, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem EnvWrite.nest_resLoan_origin {Ω Ω' : Env} {i : Nat} {P : PathElems}
    {root current new : Value} {ρ : Path}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hl : Ω.lookup i = some root) (hc : MutRead root P current)
    (hw : EnvWrite Ω ⟨i, P⟩ new Ω')
    (honly : ∀ e c, new.childAt e = some c → e = .loan ∧ c = current)
    (hr : EnvRead Ω' ρ (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
    (∃ π c', Env.NestedPath i P π ρ ∧ EnvRead Ω π (.resLoan res ℓ a₀ a p c' vis b₀ b f ts)) ∨
      (ρ = ⟨i, P⟩ ∧ Value.resLoan res ℓ a₀ a p c vis b₀ b f ts = new) := by
  cases hw with
  | @base old out hlook hwrite he =>
      cases Option.some.inj (hlook.symm.trans hl)
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          by_cases hi : ρ.pos = i
          · rw [hi, Env.lookup_update_self hl] at hlook'
            cases hlook'
            rcases hc.nest_resLoan_origin hwrite honly hread with
              ⟨Q, c', hQ, hread'⟩ | ⟨hQ, hv⟩
            · exact .inl ⟨⟨i, Q⟩, c', ⟨hi.symm, fun _ => hQ, fun hn => (hn rfl).elim⟩,
                .base hl hread'⟩
            · refine .inr ⟨?_, hv⟩
              cases ρ
              cases hi
              cases hQ
              rfl
          · refine .inl ⟨ρ, c, .away ρ hi, .base ?_ hread⟩
            simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

/-- Shared-link transport needs actual matching lookup endpoints, not a
globally append-preserving function on every physical path. -/
theorem PlaceEval.mapEnvExists {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hloan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) → ∃ ρ, EnvRead Ω' ρ (.shrLoan vis ℓ α v))
    (hcyclic : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {p₀ p c₀ c : BC.Ty} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c v) →
        ∃ ρ, EnvRead Ω' ρ (.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c v))
    (hreserved : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {f : BC.Ty} {ts : List BC.Ty} {v : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β f ts v) →
        ∃ ρ, EnvRead Ω' ρ (.cyclicResLoan vis ℓ Α_c β₀ β f ts v))
    {π π' : Path} {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k out π') (pre : Path) :
    ∃ ρ, PlaceEval Γ Ω' pre v P k out ρ := by
  induction hp generalizing pre with
  | ifThenElse hv hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.ifThenElse])
      exact ⟨ρ, .ifThenElse hv hr⟩
  | base hP hv => exact ⟨pre, .base hP hv⟩
  | derefBox hv hP hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.deref])
      exact ⟨ρ, .derefBox hv hP hr⟩
  | derefMutBorrow hv hP hk hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.deref])
      exact ⟨ρ, .derefMutBorrow hv hP hk hr⟩
  | derefPinnedMutBorrow hv hP hk hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.deref])
      exact ⟨ρ, .derefPinnedMutBorrow hv hP hk hr⟩
  | derefMutBorrowDerefCapa hv hP hk hl hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.deref])
      exact ⟨ρ, .derefMutBorrowDerefCapa hv hP hk hl hr⟩
  | derefShrBorrow hv hlookup hk hi ih =>
      obtain ⟨ρ_l, hl⟩ := hloan hlookup
      obtain ⟨ρ, hr⟩ := ih (ρ_l ++ [PathElem.loan])
      exact ⟨ρ, .derefShrBorrow hv hl hk hr⟩
  | enterSharedLoan hv hk hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.loan])
      exact ⟨ρ, .enterSharedLoan hv hk hr⟩
  | enterVirtualMutLoan hv hk hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.loan])
      exact ⟨ρ, .enterVirtualMutLoan hv hk hr⟩
  | enterFakeMutLoan hv hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.loan])
      exact ⟨ρ, .enterFakeMutLoan hv hr⟩
  | enterReservedLoan hv hk hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.loan])
      exact ⟨ρ, .enterReservedLoan hv hk hr⟩
  | enterActivatedResLoan hv hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.loan])
      exact ⟨ρ, .enterActivatedResLoan hv hr⟩
  | enterActivatedResBorrow hv hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.loan])
      exact ⟨ρ, .enterActivatedResBorrow hv hr⟩
  | cyclicMutLoan hv hlookup hi ih =>
      obtain ⟨ρ_b, hb⟩ := hcyclic hlookup
      obtain ⟨ρ, hr⟩ := ih (ρ_b ++ [PathElem.cycle])
      exact ⟨ρ, .cyclicMutLoan hv hb hr⟩
  | cyclicResBorrow hv hP hk hlookup hi ih =>
      obtain ⟨ρ_l, hl⟩ := hreserved hlookup
      obtain ⟨ρ, hr⟩ := ih (ρ_l ++ [PathElem.loan])
      exact ⟨ρ, .cyclicResBorrow hv hP hk hl hr⟩
  | enterVirtualBottom hv hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.bot])
      exact ⟨ρ, .enterVirtualBottom hv hr⟩
  | enterDeadMutBorrow hv hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.bot])
      exact ⟨ρ, .enterDeadMutBorrow hv hr⟩
  | enterDeadShrBorrow hv hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.bot])
      exact ⟨ρ, .enterDeadShrBorrow hv hr⟩
  | fieldTuple hv hg hP hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.field _])
      exact ⟨ρ, .fieldTuple hv hg hP hr⟩
  | fieldAdt hv hg hP hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.field _])
      exact ⟨ρ, .fieldAdt hv hg hP hr⟩
  | fieldVariants hv hg hP hi ih =>
      obtain ⟨ρ, hr⟩ := ih (pre ++ [PathElem.field _])
      exact ⟨ρ, .fieldVariants hv hg hP hr⟩

end BorrowCheck.LLBCA

end
