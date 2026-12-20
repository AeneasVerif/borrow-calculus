module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsLinks

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Ξ : BC.LftCtx) (vs : List Value) :
    Values.endHardShrBorrows Ξ vs =
      vs.map (Value.endHardShrBorrows Ξ) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

inductive DirectShrEnvEnd
    (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  | kill : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftDead Γ (some α₀) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω' →
      DirectShrEnvEnd Γ Ω Ω'

def ShrEnvEnd (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectShrEnvEnd Γ) Ω Ω'

private theorem DirectShrEnvEnd.toDirect {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectShrEnvEnd Γ Ω Ω') :
    DirectReorgEnd D Δ Γ Ω Ω' := by
  cases h with
  | kill hread hdead hwrite =>
      exact .shrBorrowKill hread hdead hwrite

private theorem ShrEnvEnd.toReorgEnd {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : ShrEnvEnd Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih =>
      exact .tail ih hlast.toDirect

inductive DirectShrValueEnd
    (Γ : BC.LftCtx)
    (source target : Value) : Prop where
  | step : ∀ {Q : PathElems} {old new : Value},
      Read source Q old →
      Write source Q new target →
      (∀ {Ω Ω' : Env} {π : Path},
        EnvRead Ω π old →
        EnvWrite Ω π new Ω' →
        DirectShrEnvEnd Γ Ω Ω') →
      DirectShrValueEnd Γ source target

def ShrValueEnd (Γ : BC.LftCtx)
    (source target : Value) : Prop :=
  Relation.ReflTransGen (DirectShrValueEnd Γ) source target

private theorem ShrValueEnd.wrap
    {Γ : BC.LftCtx}
    {source target : Value}
    (hsteps : ShrValueEnd Γ source target)
    (wrap : Value → Value)
    (readWrap : ∀ {v r Q},
      Read v Q r → Read (wrap v) (e :: Q) r)
    (writeWrap : ∀ {v out new Q},
      Write v Q new out →
      Write (wrap v) (e :: Q) new (wrap out)) :
    ShrValueEnd Γ (wrap source) (wrap target) := by
  induction hsteps with
  | refl =>
      exact .refl
  | tail hprefix hlast ih =>
      cases hlast with
      | step hread hwrite hdirect =>
          exact .tail ih (.step
            (readWrap hread) (writeWrap hwrite) hdirect)

private theorem ShrValueEnd.box
    {Γ : BC.LftCtx}
    {source target : Value}
    (h : ShrValueEnd Γ source target) :
    ShrValueEnd Γ (.box source) (.box target) :=
  h.wrap Value.box
    (fun hread => .derefBox rfl rfl hread)
    (fun hwrite => .derefBox rfl rfl rfl hwrite)

private theorem ShrValueEnd.var
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (name : String) :
    ShrValueEnd Γ
      (.var name source) (.var name target) :=
  h.wrap (Value.var name)
    (fun hread => .var rfl rfl hread)
    (fun hwrite => .var rfl rfl rfl hwrite)

private theorem ShrValueEnd.mutBorrow
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) :
    ShrValueEnd Γ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p source)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) :=
  h.wrap (fun v => .mutBorrow ℓ α₀ α τ_p_0 τ_p v)
    (fun hread => .derefMutBorrow rfl rfl hread)
    (fun hwrite => .derefMutBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.cyclicMutBorrow
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (ℓ : LoanId) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) :
    ShrValueEnd Γ
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source)
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) :=
  h.wrap (fun v => .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)
    (fun hread => .cyclicMutBorrow rfl rfl hread)
    (fun hwrite => .cyclicMutBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.virtualMutLoan
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (α₀ α : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty) :
    ShrValueEnd Γ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) :=
  h.wrap (fun v => .virtualMutLoan α₀ α v τ_f τs)
    (fun hread => .virtualMutLoan rfl rfl hread)
    (fun hwrite => .virtualMutLoan rfl rfl rfl hwrite)

private theorem ShrValueEnd.fakeMutLoan
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (α : Option Lifetime) :
    ShrValueEnd Γ
      (.fakeMutLoan α source) (.fakeMutLoan α target) :=
  h.wrap (Value.fakeMutLoan α)
    (fun hread => .fakeMutLoan rfl rfl hread)
    (fun hwrite => .fakeMutLoan rfl rfl rfl hwrite)

private theorem ShrValueEnd.shrLoan
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) :
    ShrValueEnd Γ
      (.shrLoan vis ℓ α source) (.shrLoan vis ℓ α target) :=
  h.wrap (Value.shrLoan vis ℓ α)
    (fun hread => .shrLoan rfl rfl hread)
    (fun hwrite => .shrLoan rfl rfl rfl hwrite)

private theorem ShrValueEnd.bot
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (τ : BC.Ty) :
    ShrValueEnd Γ
      (.bot (some source) τ) (.bot (some target) τ) :=
  h.wrap (fun v => .bot (some v) τ)
    (fun hread => .bot rfl rfl hread)
    (fun hwrite => .bot rfl rfl rfl hwrite)

private theorem ShrValueEnd.deadMutBorrow
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (α : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) :
    ShrValueEnd Γ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some source))
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some target)) :=
  h.wrap (fun v => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v))
    (fun hread => .deadMutBorrow rfl rfl hread)
    (fun hwrite => .deadMutBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.deadShrBorrow
    {Γ : BC.LftCtx}
    {source target : Value} (h : ShrValueEnd Γ source target)
    (α : Option Lifetime) (τ₀ τ : BC.Ty) :
    ShrValueEnd Γ
      (.deadShrBorrow α τ₀ τ (some source)) (.deadShrBorrow α τ₀ τ (some target)) :=
  h.wrap (fun v => .deadShrBorrow α τ₀ τ (some v))
    (fun hread => .deadShrBorrow rfl rfl hread)
    (fun hwrite => .deadShrBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.tuple
    {Γ : BC.LftCtx}
    {source target : Value} {vs : List Value} {i : Nat}
    (h : ShrValueEnd Γ source target)
    (hlookup : vs[i]? = some source) :
    ShrValueEnd Γ
      (.tuple vs) (.tuple (vs.set i target)) := by
  obtain ⟨hi, hget⟩ :=
    List.getElem?_eq_some_iff.mp hlookup
  have hwrapped :=
    h.wrap (e := .field i) (fun v => .tuple (vs.set i v))
      (fun {v r Q} hread =>
        Read.fieldTuple rfl
          (List.getElem?_eq_some_iff.mpr ⟨by simpa using hi, by
            rw [List.getElem_set]
            simp⟩)
          rfl hread)
      (fun {v out new Q} hwrite =>
        Write.fieldTuple rfl
          (List.getElem?_eq_some_iff.mpr ⟨by simpa using hi, by
            rw [List.getElem_set]
            simp⟩)
          rfl (by simp) hwrite)
  have hself : vs.set i source = vs := by
    rw [← hget]
    exact _root_.List.set_getElem_self hi
  simpa only [hself] using hwrapped

private theorem ShrValueEnd.adt
    {Γ : BC.LftCtx}
    {source target : Value} {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {υs : List Value} {i : Nat}
    (h : ShrValueEnd Γ source target)
    (hlookup : υs[i]? = some source) :
    ShrValueEnd Γ
      (.adt T n? cons αs τs υs ηs ζ φ)
      (.adt T n? cons αs τs (υs.set i target) ηs ζ φ) := by
  obtain ⟨hi, hget⟩ :=
    List.getElem?_eq_some_iff.mp hlookup
  have hwrapped :=
    h.wrap (e := .field i)
      (fun v => .adt T n? cons αs τs (υs.set i v) ηs ζ φ)
      (fun {v r Q} hread =>
        Read.fieldAdt rfl
          (List.getElem?_eq_some_iff.mpr ⟨by simpa using hi, by
            rw [List.getElem_set]
            simp⟩)
          rfl hread)
      (fun {v out new Q} hwrite =>
        Write.fieldAdt rfl
          (List.getElem?_eq_some_iff.mpr ⟨by simpa using hi, by
            rw [List.getElem_set]
            simp⟩)
          rfl (by simp) hwrite)
  have hself : υs.set i source = υs := by
    rw [← hget]
    exact _root_.List.set_getElem_self hi
  simpa only [hself] using hwrapped

private theorem ShrValueEnd.variants
    {Γ : BC.LftCtx}
    {source target : Value} {T : String} {n : Nat} {τs : List BC.Ty}
    {υs : List Value} {V : List (Option (List BC.Ty))} {i : Nat}
    (h : ShrValueEnd Γ source target)
    (hlookup : υs[i]? = some source) :
    ShrValueEnd Γ
      (.variants T n τs υs V)
      (.variants T n τs (υs.set i target) V) := by
  obtain ⟨hi, hget⟩ :=
    List.getElem?_eq_some_iff.mp hlookup
  have hwrapped :=
    h.wrap (e := .field i)
      (fun v => .variants T n τs (υs.set i v) V)
      (fun {v r Q} hread =>
        Read.fieldVariants rfl
          (List.getElem?_eq_some_iff.mpr ⟨by simpa using hi, by
            rw [List.getElem_set]
            simp⟩)
          rfl hread)
      (fun {v out new Q} hwrite =>
        Write.fieldVariants rfl
          (List.getElem?_eq_some_iff.mpr ⟨by simpa using hi, by
            rw [List.getElem_set]
            simp⟩)
          rfl (by simp) hwrite)
  have hself : υs.set i source = υs := by
    rw [← hget]
    exact _root_.List.set_getElem_self hi
  simpa only [hself] using hwrapped

/-- Rewrites every component of a value's list of children, one `ShrValueEnd`
    step at a time. `mk` rebuilds the enclosing value from its children and
    `hstep` is the corresponding single-child congruence rule (`ShrValueEnd.tuple`
    for tuples, `ShrValueEnd.adt` for ADTs). -/
private theorem ShrValueEnd.list_map_aux
    {Γ : BC.LftCtx}
    (f : Value → Value) (mk : List Value → Value)
    (hstep : ∀ {vs : List Value} {i : Nat} {src tgt : Value},
      ShrValueEnd Γ src tgt → vs[i]? = some src →
      ShrValueEnd Γ (mk vs) (mk (vs.set i tgt))) :
    ∀ (pre values : List Value),
      (∀ i (hi : i < values.length),
        ShrValueEnd Γ values[i] (f values[i])) →
      ShrValueEnd Γ
        (mk (pre ++ values))
        (mk (pre ++ values.map f)) := by
  intro pre values hcomponents
  induction values generalizing pre with
  | nil =>
      change Relation.ReflTransGen
        (DirectShrValueEnd Γ)
        (mk (pre ++ [])) (mk (pre ++ []))
      exact .refl
  | cons head tail ih =>
      have hhead :
          ShrValueEnd Γ head (f head) := by
        have hzero := hcomponents 0 (by simp)
        rw [List.getElem_cons_zero] at hzero
        exact hzero
      have hlookup :
          (pre ++ head :: tail)[pre.length]? =
            some head := by
        simp
      have hfirst := hstep hhead hlookup
      have hset :
          (pre ++ head :: tail).set pre.length (f head) =
            (pre ++ [f head]) ++ tail := by
        simp
      rw [hset] at hfirst
      have htail :
          ShrValueEnd Γ
            (mk ((pre ++ [f head]) ++ tail))
            (mk ((pre ++ [f head]) ++ tail.map f)) :=
        ih (pre ++ [f head]) (fun i hi => by
          have hcomponent :=
            hcomponents (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hcomponent
          exact hcomponent)
      apply Relation.ReflTransGen.trans hfirst
      simpa [ShrValueEnd, List.append_assoc] using htail

private theorem ShrValueEnd.tuple_map_aux
    {Γ : BC.LftCtx}
    (f : Value → Value) :
    ∀ (pre values : List Value),
      (∀ i (hi : i < values.length),
        ShrValueEnd Γ values[i] (f values[i])) →
      ShrValueEnd Γ
        (.tuple (pre ++ values))
        (.tuple (pre ++ values.map f)) :=
  ShrValueEnd.list_map_aux f Value.tuple
    (fun h hlookup => h.tuple hlookup)

private theorem ShrValueEnd.adt_map_aux
    {Γ : BC.LftCtx}
    (f : Value → Value) {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} :
    ∀ (pre values : List Value) {ηs ζ φ},
      (∀ i (hi : i < values.length),
        ShrValueEnd Γ values[i] (f values[i])) →
      ShrValueEnd Γ
        (.adt T n? cons αs τs (pre ++ values) ηs ζ φ)
        (.adt T n? cons αs τs (pre ++ values.map f) ηs ζ φ) :=
  fun pre values ηs ζ φ => ShrValueEnd.list_map_aux f
    (fun vs => Value.adt T n? cons αs τs vs ηs ζ φ) (fun h hlookup => h.adt hlookup) pre values

private theorem ShrValueEnd.variants_map_aux
    {Γ : BC.LftCtx}
    (f : Value → Value) {T : String} {n : Nat} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} :
    ∀ (pre values : List Value),
      (∀ i (hi : i < values.length),
        ShrValueEnd Γ values[i] (f values[i])) →
      ShrValueEnd Γ
        (.variants T n τs (pre ++ values) V)
        (.variants T n τs (pre ++ values.map f) V) :=
  ShrValueEnd.list_map_aux f (fun vs => Value.variants T n τs vs V)
    (fun h hlookup => h.variants hlookup)

private theorem Value.endHardShrBorrows_steps
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α)) :
    ∀ v : Value,
      ShrValueEnd Γ v (v.endHardShrBorrows Ξ) := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | resBorrow | cyclicResBorrow | fnPtr => exact .refl
    | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
        have hc := ih (sizeOf c) (by simp at hsize; omega) c rfl
        simpa only [Value.endHardShrBorrows] using hc.wrap
          (fun w => Value.resLoan res ℓ α₀ α p w vis β₀ β f ts)
          (fun hr => .resLoan rfl rfl hr) (fun hw => .resLoan rfl rfl rfl hw)
    | activatedResLoan α p c β f v =>
        have hv := ih (sizeOf v) (by simp at hsize; omega) v rfl
        simpa only [Value.endHardShrBorrows] using hv.wrap
          (fun w => Value.activatedResLoan α p c β f w)
          (fun hr => .activatedResLoan rfl rfl hr) (fun hw => .activatedResLoan rfl rfl rfl hw)
    | activatedResBorrow α p β f v =>
        have hv := ih (sizeOf v) (by simp at hsize; omega) v rfl
        simpa only [Value.endHardShrBorrows] using hv.wrap
          (fun w => Value.activatedResBorrow α p β f w)
          (fun hr => .activatedResBorrow rfl rfl hr) (fun hw => .activatedResBorrow rfl rfl rfl hw)
    | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
        have hc := ih (sizeOf c) (by simp at hsize; omega) c rfl
        simpa only [Value.endHardShrBorrows] using hc.wrap
          (fun w => Value.cyclicResLoan vis ℓ Α_c β₀ β f ts w)
          (fun hr => .cyclicResLoan rfl rfl hr) (fun hw => .cyclicResLoan rfl rfl rfl hw)
    | lit | mutLoan | cyclicMutLoan =>
        exact .refl
    | ifThenElse s b inner τ_i_0 τ =>
        have hi := ih (sizeOf inner) (by simp at hsize; omega) inner rfl
        exact hi.wrap (fun w => .ifThenElse s b w τ_i_0 τ)
          (fun hr => .ifThenElse rfl rfl hr)
          (fun hw => .ifThenElse rfl rfl rfl hw)
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
        exact (ih (sizeOf current) (by
          simp at hsize ⊢
          omega) current rfl).cyclicMutBorrow ℓ β τ_p_0 τ_p τ_c_0 τ_c
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current =>
        have hc := ih (sizeOf current) (by simp at hsize ⊢; omega) current rfl
        simpa only [Value.endHardShrBorrows] using hc.wrap
          (fun w => Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w)
          (fun hr => .pinnedMutBorrow rfl rfl hr) (fun hw => .pinnedMutBorrow rfl rfl rfl hw)
    | var name inner =>
        exact (ih (sizeOf inner) (by
          simp only [Value.var.sizeOf_spec] at hsize
          omega) inner rfl).var name
    | tuple vs =>
        have hcomponents : ∀ i (hi : i < vs.length),
            ShrValueEnd Γ vs[i]
              (vs[i].endHardShrBorrows Ξ) := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) vs[i] rfl
        simpa only [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map,
          List.nil_append] using
          ShrValueEnd.tuple_map_aux
            (Value.endHardShrBorrows Ξ) [] vs hcomponents
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        exact (ih (sizeOf current) (by
          simp at hsize ⊢
          omega) current rfl).mutBorrow ℓ α₀ α τ_p_0 τ_p
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        cases inner with
        | none => exact .refl
        | some inner =>
            exact (ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) inner rfl).deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c
    | virtualMutLoan α₀ α inner τ_f τs =>
        exact (ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) inner rfl).virtualMutLoan α₀ α τ_f τs
    | fakeMutLoan α inner =>
        exact (ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) inner rfl).fakeMutLoan α
    | shrLoan vis ℓ α inner =>
        exact (ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) inner rfl).shrLoan vis ℓ α
    | shrBorrow ℓ α₀ τ₀ α τ =>
        by_cases! hmem : ¬ BC.LftLive Ξ α₀
        · have hstep : DirectShrValueEnd Γ
              (.shrBorrow ℓ α₀ τ₀ α τ)
              (.deadShrBorrow none τ₀ τ none) :=
            .step (.base rfl rfl) (.base rfl rfl)
              (fun hread hwrite =>
                .kill hread (hdead α₀ hmem) hwrite)
          simp only [Value.endHardShrBorrows, hmem, not_false_eq_true, ↓reduceIte]
          exact Relation.ReflTransGen.single hstep
        · simp only [Value.endHardShrBorrows, hmem, not_true_eq_false, ↓reduceIte]
          exact .refl
    | deadShrBorrow α τ₀ τ inner =>
        cases inner with
        | none => exact .refl
        | some inner =>
            exact (ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) inner rfl).deadShrBorrow α τ₀ τ
    | box inner =>
        exact (ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) inner rfl).box
    | bot inner τ =>
        cases inner with
        | none => exact .refl
        | some inner =>
            exact (ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) inner rfl).bot τ
    | adt T n? cons αs τs vs =>
        have hcomponents : ∀ i (hi : i < vs.length),
            ShrValueEnd Γ vs[i]
              (vs[i].endHardShrBorrows Ξ) := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) vs[i] rfl
        simpa only [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map,
          List.nil_append] using
          ShrValueEnd.adt_map_aux
            (T := T) (n? := n?) (cons := cons) (αs := αs) (τs := τs)
            (Value.endHardShrBorrows Ξ) [] vs hcomponents
    | variants T n τs vs V =>
        have hcomponents : ∀ i (hi : i < vs.length),
            ShrValueEnd Γ vs[i]
              (vs[i].endHardShrBorrows Ξ) := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) vs[i] rfl
        simpa only [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map,
          List.nil_append] using
          ShrValueEnd.variants_map_aux
            (T := T) (n := n) (τs := τs) (V := V)
            (Value.endHardShrBorrows Ξ) [] vs hcomponents

private theorem DirectShrValueEnd.lift
    {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} {source target : Value}
    (hroot : EnvRead Ω π source)
    (hstep : DirectShrValueEnd Γ source target) :
    ∃ Ω',
      DirectShrEnvEnd Γ Ω Ω' ∧
      EnvRead Ω' π target := by
  cases hstep with
  | @step Q old new hread hwrite hdirect =>
      obtain ⟨Ω', hrootWrite⟩ :=
        hroot.write_exists (new := target)
      have hwrite' : EnvWrite Ω (π ++ Q) new Ω' := by
        exact EnvWrite.append hroot hwrite hrootWrite
      exact ⟨Ω', hdirect (hroot.append hread) hwrite',
        hrootWrite.read_written⟩

private theorem ShrValueEnd.lift
    {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} {source target : Value}
    (hroot : EnvRead Ω π source)
    (hsteps : ShrValueEnd Γ source target) :
    ∃ Ω',
      ShrEnvEnd Γ Ω Ω' ∧
      EnvRead Ω' π target := by
  induction hsteps generalizing Ω with
  | refl =>
      exact ⟨Ω, .refl, hroot⟩
  | tail hprefix hlast ih =>
      obtain ⟨Ω₁, hsteps₁, hroot₁⟩ := ih hroot
      obtain ⟨Ω', hlast', hroot'⟩ := hlast.lift hroot₁
      exact ⟨Ω', .tail hsteps₁ hlast', hroot'⟩

private theorem List.set_eq_self_of_getElem?
    {α : Type} {xs : List α} {i : Nat} {a : α}
    (hget : xs[i]? = some a) :
    xs.set i a = xs := by
  induction xs generalizing i with
  | nil =>
      simp at hget
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst x
          rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          rw [ih hget]

private theorem Env.updateElems_self :
    ∀ (elems : List EnvElem) (i : Nat) (v : Value),
      (Env.mk elems ∅).lookup i = some v →
      Env.updateElems elems i v = elems
  | [], _, _, _ => rfl
  | .frame :: t, i, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons .frame)
        (Env.updateElems_self t i v (by simpa using h))
  | .binding b w :: t, 0, v, h => by
      simp only [Env.lookup, Env.bindings_cons_binding,
        List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at h
      subst h
      rfl
  | .binding b w :: t, i + 1, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons (.binding b w))
        (Env.updateElems_self t i v (by simpa using h))

private theorem Env.update_self
    {Ω : Env} {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) :
    Ω.update i v = Ω := by
  cases Ω with
  | mk elems U =>
      exact congrArg (fun es => Env.mk es U) (Env.updateElems_self elems i v hlook)

private theorem DirectShrValueEnd.liftHead
    {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {source target : Value}
    (hlook : Ω.lookup i = some source)
    (hstep : DirectShrValueEnd Γ source target) :
    DirectShrEnvEnd Γ Ω (Ω.update i target) := by
  cases hstep with
  | @step Q old new hread hwrite hdirect =>
      have hreadEnv : EnvRead Ω ⟨i, Q⟩ old :=
        .base hlook hread
      have hwriteEnv :
          EnvWrite Ω ⟨i, Q⟩ new (Ω.update i target) :=
        .base hlook hwrite rfl
      exact hdirect hreadEnv hwriteEnv

private theorem ShrValueEnd.liftHead
    {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {source target : Value}
    (hlook : Ω.lookup i = some source)
    (hsteps : ShrValueEnd Γ source target) :
    ShrEnvEnd Γ Ω (Ω.update i target) := by
  induction hsteps generalizing Ω with
  | refl =>
      rw [Env.update_self hlook]
      exact .refl
  | @tail b c hprefix hlast ih =>
      have hprefixSteps := ih hlook
      have hlookMid :
          (Ω.update i b).lookup i = some b :=
        Env.lookup_update_self (t' := b) hlook
      have hlastStep := hlast.liftHead hlookMid
      rw [Env.update_override] at hlastStep
      exact .tail hprefixSteps hlastStep

def Env.consBinding
    (p : Binder × Value) (Ω : Env) : Env :=
  ⟨.binding p.1 p.2 :: Ω.elems, Ω.upConstraints⟩

private theorem EnvRead.consBinding
    {p : Binder × Value} {Ω : Env}
    {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    EnvRead (Env.consBinding p Ω)
      ⟨π.pos + 1, π.projs⟩ v := by
  cases hread with
  | base hlook hinner =>
      exact .base (by
        simpa [Env.consBinding, Env.lookup] using hlook) hinner

private theorem EnvWrite.consBinding
    {p : Binder × Value} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (hwrite : EnvWrite Ω π new Ω') :
    EnvWrite (Env.consBinding p Ω)
      ⟨π.pos + 1, π.projs⟩ new
      (Env.consBinding p Ω') := by
  cases hwrite with
  | @base source target hlook hwrite hΩ =>
      subst Ω'
      exact .base (by
        simpa [Env.consBinding, Env.lookup] using hlook)
        hwrite rfl

private theorem DirectShrEnvEnd.consBinding
    {Γ : BC.LftCtx}
    {p : Binder × Value} {Ω Ω' : Env}
    (hstep : DirectShrEnvEnd Γ Ω Ω') :
    DirectShrEnvEnd Γ
      (Env.consBinding p Ω) (Env.consBinding p Ω') := by
  cases hstep with
  | kill hread hdead hwrite =>
      exact .kill hread.consBinding hdead hwrite.consBinding

private theorem ShrEnvEnd.consBinding
    {Γ : BC.LftCtx}
    {p : Binder × Value} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd Γ Ω Ω') :
    ShrEnvEnd Γ
      (Env.consBinding p Ω) (Env.consBinding p Ω') := by
  induction hsteps with
  | refl => exact .refl
  | tail hprefix hlast ih =>
      exact .tail ih hlast.consBinding

/-! Pushing a `Frame` shifts no position, so the reorganization steps transport
    unchanged. -/

private theorem EnvRead.pushFrame {Ω : Env} {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    EnvRead Ω.pushFrame π v := by
  cases hread with
  | base hlook hinner =>
      exact .base (by
        simpa [Env.pushFrame, Env.lookup] using hlook) hinner

private theorem EnvWrite.pushFrame {Ω Ω' : Env} {π : Path} {new : Value}
    (hwrite : EnvWrite Ω π new Ω') :
    EnvWrite Ω.pushFrame π new Ω'.pushFrame := by
  cases hwrite with
  | @base source target hlook hwrite hΩ =>
      subst Ω'
      exact .base (by
        simpa [Env.pushFrame, Env.lookup] using hlook) hwrite rfl

private theorem DirectShrEnvEnd.pushFrame
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : DirectShrEnvEnd Γ Ω Ω') :
    DirectShrEnvEnd Γ Ω.pushFrame Ω'.pushFrame := by
  cases hstep with
  | kill hread hdead hwrite =>
      exact .kill hread.pushFrame hdead hwrite.pushFrame

private theorem ShrEnvEnd.pushFrame
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd Γ Ω Ω') :
    ShrEnvEnd Γ Ω.pushFrame Ω'.pushFrame := by
  induction hsteps with
  | refl => exact .refl
  | tail hprefix hlast ih =>
      exact .tail ih hlast.pushFrame

theorem Env.endHardShrBorrows_shr
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α)) :
    ∀ Ω : Env,
      ShrEnvEnd Γ Ω (Ω.endHardShrBorrows Ξ) := by
  intro Ω
  cases Ω with
  | mk elems U =>
    induction elems with
    | nil =>
        exact .refl
    | cons e tail ih =>
        let tailEnv : Env := ⟨tail, U⟩
        cases e with
        | frame =>
            have : ShrEnvEnd Γ tailEnv.pushFrame
                (tailEnv.endHardShrBorrows Ξ).pushFrame :=
              (ih : ShrEnvEnd Γ tailEnv
                (tailEnv.endHardShrBorrows Ξ)).pushFrame
            simpa [Env.pushFrame, Env.endHardShrBorrows, tailEnv] using this
        | binding binder value =>
            have hhead :=
              Value.endHardShrBorrows_steps hdead value
            have hlook :
                (Env.consBinding (binder, value) tailEnv).lookup 0 =
                  some value := by
              simp [Env.consBinding, Env.lookup, tailEnv]
            have hheadSteps :=
              hhead.liftHead hlook
            have htailSteps :=
              (ih : ShrEnvEnd Γ tailEnv
                (tailEnv.endHardShrBorrows Ξ)).consBinding
                (p := (binder, value.endHardShrBorrows Ξ))
            have hbatch : ShrEnvEnd Γ
                (Env.consBinding (binder, value) tailEnv)
                (Env.consBinding
                  (binder, value.endHardShrBorrows Ξ)
                  (tailEnv.endHardShrBorrows Ξ)) :=
              hheadSteps.trans htailSteps
            simpa [Env.consBinding, Env.endHardShrBorrows, tailEnv]
              using hbatch

theorem Env.endHardShrBorrows_reorg {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ξ : BC.LftCtx}
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Γ (some α))
    (Ω : Env) :
    ReorgEnd D Δ Γ Ω (Ω.endHardShrBorrows Ξ) :=
  (Env.endHardShrBorrows_shr hdead Ω).toReorgEnd

end BorrowCheck.LLBCA

end
