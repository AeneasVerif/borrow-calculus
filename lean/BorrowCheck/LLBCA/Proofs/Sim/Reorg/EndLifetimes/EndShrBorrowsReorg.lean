module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsEnv

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Alpha : Finset Lifetime) (vs : List Value) :
    Values.endHardShrBorrows Alpha vs =
      vs.map (Value.endHardShrBorrows Alpha) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

inductive DirectShrEnvEnd
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop where
  | kill : ∀ {π : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      BC.LftDead Γ (some α₀) →
      EnvWrite Ω π (.deadShrBorrow none τ none) Ω' →
      DirectShrEnvEnd Γ Alpha Ω Ω'

def ShrEnvEnd (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectShrEnvEnd Γ Alpha) Ω Ω'

private theorem DirectShrEnvEnd.toDirect {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} (h : DirectShrEnvEnd Γ Alpha Ω Ω') :
    DirectReorgEnd D Δ Γ Alpha Ω Ω' := by
  cases h with
  | kill hread hdead hwrite =>
      exact .shrBorrowKill hread hdead hwrite

private theorem ShrEnvEnd.toReorgEnd {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} (h : ShrEnvEnd Γ Alpha Ω Ω') :
    ReorgEnd D Δ Γ Alpha Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih =>
      exact .tail ih hlast.toDirect

inductive DirectShrValueEnd
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (source target : Value) : Prop where
  | step : ∀ {Q : PathElems} {old new : Value},
      Read source Q old →
      Write source Q new target →
      (∀ {Ω Ω' : Env} {π : Path},
        EnvRead Ω π old →
        EnvWrite Ω π new Ω' →
        DirectShrEnvEnd Γ Alpha Ω Ω') →
      DirectShrValueEnd Γ Alpha source target

def ShrValueEnd (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (source target : Value) : Prop :=
  Relation.ReflTransGen (DirectShrValueEnd Γ Alpha) source target

private theorem ShrValueEnd.wrap
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value}
    (hsteps : ShrValueEnd Γ Alpha source target)
    (wrap : Value → Value)
    (readWrap : ∀ {v r Q},
      Read v Q r → Read (wrap v) (e :: Q) r)
    (writeWrap : ∀ {v out new Q},
      Write v Q new out →
      Write (wrap v) (e :: Q) new (wrap out)) :
    ShrValueEnd Γ Alpha (wrap source) (wrap target) := by
  induction hsteps with
  | refl =>
      exact .refl
  | tail hprefix hlast ih =>
      cases hlast with
      | step hread hwrite hdirect =>
          exact .tail ih (.step
            (readWrap hread) (writeWrap hwrite) hdirect)

private theorem ShrValueEnd.box
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value}
    (h : ShrValueEnd Γ Alpha source target) :
    ShrValueEnd Γ Alpha (.box source) (.box target) :=
  h.wrap Value.box
    (fun hread => .derefBox rfl rfl hread)
    (fun hwrite => .derefBox rfl rfl rfl hwrite)

private theorem ShrValueEnd.var
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (name : String) :
    ShrValueEnd Γ Alpha
      (.var name source) (.var name target) :=
  h.wrap (Value.var name)
    (fun hread => .var rfl rfl hread)
    (fun hwrite => .var rfl rfl rfl hwrite)

private theorem ShrValueEnd.mutBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Value) :
    ShrValueEnd Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p source)
      (.mutBorrow ℓ α₀ α τ_p target) :=
  h.wrap (fun v => .mutBorrow ℓ α₀ α τ_p v)
    (fun hread => .derefMutBorrow rfl rfl hread)
    (fun hwrite => .derefMutBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.deadMutBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value) :
    ShrValueEnd Γ Alpha
      (.deadMutBorrow α τ_p τ_c (some source))
      (.deadMutBorrow α τ_p τ_c (some target)) :=
  h.wrap (fun v => .deadMutBorrow α τ_p τ_c (some v))
    (fun hread => .deadMutBorrow rfl rfl hread)
    (fun hwrite => .deadMutBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.cyclicMutBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (ℓ : LoanId) (β : Option Lifetime) (τ_p τ_c : BC.Value) :
    ShrValueEnd Γ Alpha
      (.cyclicMutBorrow ℓ β τ_p τ_c source)
      (.cyclicMutBorrow ℓ β τ_p τ_c target) :=
  h.wrap (fun v => .cyclicMutBorrow ℓ β τ_p τ_c v)
    (fun hread => .cyclicMutBorrow rfl rfl hread)
    (fun hwrite => .cyclicMutBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.deadShrBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (α : Option Lifetime) (τ : BC.Value) :
    ShrValueEnd Γ Alpha
      (.deadShrBorrow α τ (some source))
      (.deadShrBorrow α τ (some target)) :=
  h.wrap (fun v => .deadShrBorrow α τ (some v))
    (fun hread => .deadShrBorrow rfl rfl hread)
    (fun hwrite => .deadShrBorrow rfl rfl rfl hwrite)

private theorem ShrValueEnd.virtualMutLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ShrValueEnd Γ Alpha
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) :=
  h.wrap (fun v => .virtualMutLoan α₀ α v τ_f τs)
    (fun hread => .virtualMutLoan rfl rfl hread)
    (fun hwrite => .virtualMutLoan rfl rfl rfl hwrite)

private theorem ShrValueEnd.fakeMutLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (α : Option Lifetime) :
    ShrValueEnd Γ Alpha
      (.fakeMutLoan α source) (.fakeMutLoan α target) :=
  h.wrap (Value.fakeMutLoan α)
    (fun hread => .fakeMutLoan rfl rfl hread)
    (fun hwrite => .fakeMutLoan rfl rfl rfl hwrite)

private theorem ShrValueEnd.shrLoan
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) :
    ShrValueEnd Γ Alpha
      (.shrLoan vis ℓ α source) (.shrLoan vis ℓ α target) :=
  h.wrap (Value.shrLoan vis ℓ α)
    (fun hread => .shrLoan rfl rfl hread)
    (fun hwrite => .shrLoan rfl rfl rfl hwrite)

private theorem ShrValueEnd.bot
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} (h : ShrValueEnd Γ Alpha source target)
    (τ : BC.Value) :
    ShrValueEnd Γ Alpha
      (.bot (some source) τ) (.bot (some target) τ) :=
  h.wrap (fun v => .bot (some v) τ)
    (fun hread => .bot rfl rfl hread)
    (fun hwrite => .bot rfl rfl rfl hwrite)

private theorem ShrValueEnd.tuple
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} {vs : List Value} {i : Nat}
    (h : ShrValueEnd Γ Alpha source target)
    (hlookup : vs[i]? = some source) :
    ShrValueEnd Γ Alpha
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
    exact List.set_getElem_self vs i hi
  simpa only [hself] using hwrapped

private theorem ShrValueEnd.adt
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : Value} {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {υs : List Value} {i : Nat}
    (h : ShrValueEnd Γ Alpha source target)
    (hlookup : υs[i]? = some source) :
    ShrValueEnd Γ Alpha
      (.adt T n? cons αs τs υs)
      (.adt T n? cons αs τs (υs.set i target)) := by
  obtain ⟨hi, hget⟩ :=
    List.getElem?_eq_some_iff.mp hlookup
  have hwrapped :=
    h.wrap (e := .field i)
      (fun v => .adt T n? cons αs τs (υs.set i v))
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
    exact List.set_getElem_self υs i hi
  simpa only [hself] using hwrapped

/-- Rewrites every component of a value's list of children, one `ShrValueEnd`
    step at a time. `mk` rebuilds the enclosing value from its children and
    `hstep` is the corresponding single-child congruence rule (`ShrValueEnd.tuple`
    for tuples, `ShrValueEnd.adt` for ADTs). -/
private theorem ShrValueEnd.list_map_aux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (f : Value → Value) (mk : List Value → Value)
    (hstep : ∀ {vs : List Value} {i : Nat} {src tgt : Value},
      ShrValueEnd Γ Alpha src tgt → vs[i]? = some src →
      ShrValueEnd Γ Alpha (mk vs) (mk (vs.set i tgt))) :
    ∀ (pre values : List Value),
      (∀ i (hi : i < values.length),
        ShrValueEnd Γ Alpha values[i] (f values[i])) →
      ShrValueEnd Γ Alpha
        (mk (pre ++ values))
        (mk (pre ++ values.map f)) := by
  intro pre values hcomponents
  induction values generalizing pre with
  | nil =>
      change Relation.ReflTransGen
        (DirectShrValueEnd Γ Alpha)
        (mk (pre ++ [])) (mk (pre ++ []))
      exact .refl
  | cons head tail ih =>
      have hhead :
          ShrValueEnd Γ Alpha head (f head) := by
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
          ShrValueEnd Γ Alpha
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (f : Value → Value) :
    ∀ (pre values : List Value),
      (∀ i (hi : i < values.length),
        ShrValueEnd Γ Alpha values[i] (f values[i])) →
      ShrValueEnd Γ Alpha
        (.tuple (pre ++ values))
        (.tuple (pre ++ values.map f)) :=
  ShrValueEnd.list_map_aux f Value.tuple
    (fun h hlookup => h.tuple hlookup)

private theorem ShrValueEnd.adt_map_aux
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (f : Value → Value) {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value} :
    ∀ (pre values : List Value),
      (∀ i (hi : i < values.length),
        ShrValueEnd Γ Alpha values[i] (f values[i])) →
      ShrValueEnd Γ Alpha
        (.adt T n? cons αs τs (pre ++ values))
        (.adt T n? cons αs τs (pre ++ values.map f)) :=
  ShrValueEnd.list_map_aux f (Value.adt T n? cons αs τs)
    (fun h hlookup => h.adt hlookup)

private theorem Value.endHardShrBorrows_steps
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ (some α)) :
    ∀ v : Value,
      ShrValueEnd Γ Alpha v (v.endHardShrBorrows Alpha) := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit | mutLoan | cyclicMutLoan =>
        exact .refl
    | cyclicMutBorrow ℓ β τ_p τ_c current =>
        exact (ih (sizeOf current) (by
          simp at hsize ⊢
          omega) current rfl).cyclicMutBorrow ℓ β τ_p τ_c
    | var name inner =>
        exact (ih (sizeOf inner) (by
          simp only [Value.var.sizeOf_spec] at hsize
          omega) inner rfl).var name
    | tuple vs =>
        have hcomponents : ∀ i (hi : i < vs.length),
            ShrValueEnd Γ Alpha vs[i]
              (vs[i].endHardShrBorrows Alpha) := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) vs[i] rfl
        simpa only [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map,
          List.nil_append] using
          ShrValueEnd.tuple_map_aux
            (Value.endHardShrBorrows Alpha) [] vs hcomponents
    | mutBorrow ℓ α₀ α τ_p current =>
        exact (ih (sizeOf current) (by
          simp at hsize ⊢
          omega) current rfl).mutBorrow ℓ α₀ α τ_p
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => exact .refl
        | some inner =>
            exact (ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) inner rfl).deadMutBorrow α τ_p τ_c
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
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hmem : α₀ ∈ Alpha
        · have hstep : DirectShrValueEnd Γ Alpha
              (.shrBorrow ℓ P α₀ τ₀ α τ)
              (.deadShrBorrow none τ none) :=
            .step (.base rfl rfl) (.base rfl rfl)
              (fun hread hwrite =>
                .kill hread (hdead α₀ hmem) hwrite)
          simp only [Value.endHardShrBorrows, hmem, ↓reduceIte]
          exact Relation.ReflTransGen.single hstep
        · simp only [Value.endHardShrBorrows, hmem, ↓reduceIte]
          exact .refl
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => exact .refl
        | some inner =>
            exact (ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) inner rfl).deadShrBorrow α τ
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
            ShrValueEnd Γ Alpha vs[i]
              (vs[i].endHardShrBorrows Alpha) := by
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
            (Value.endHardShrBorrows Alpha) [] vs hcomponents

private theorem DirectShrValueEnd.lift
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {π : Path} {source target : Value}
    (hroot : EnvRead Ω π source)
    (hstep : DirectShrValueEnd Γ Alpha source target) :
    ∃ Ω',
      DirectShrEnvEnd Γ Alpha Ω Ω' ∧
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {π : Path} {source target : Value}
    (hroot : EnvRead Ω π source)
    (hsteps : ShrValueEnd Γ Alpha source target) :
    ∃ Ω',
      ShrEnvEnd Γ Alpha Ω Ω' ∧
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
      (Env.mk elems).lookup i = some v →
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
  | mk elems =>
      exact congrArg Env.mk (Env.updateElems_self elems i v hlook)

private theorem DirectShrValueEnd.liftHead
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {i : Nat} {source target : Value}
    (hlook : Ω.lookup i = some source)
    (hstep : DirectShrValueEnd Γ Alpha source target) :
    DirectShrEnvEnd Γ Alpha Ω (Ω.update i target) := by
  cases hstep with
  | @step Q old new hread hwrite hdirect =>
      have hreadEnv : EnvRead Ω ⟨i, Q⟩ old :=
        .base hlook hread
      have hwriteEnv :
          EnvWrite Ω ⟨i, Q⟩ new (Ω.update i target) :=
        .base hlook hwrite rfl
      exact hdirect hreadEnv hwriteEnv

private theorem ShrValueEnd.liftHead
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {i : Nat} {source target : Value}
    (hlook : Ω.lookup i = some source)
    (hsteps : ShrValueEnd Γ Alpha source target) :
    ShrEnvEnd Γ Alpha Ω (Ω.update i target) := by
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
    (p : TypedBinder × Value) (Ω : Env) : Env :=
  ⟨.binding p.1 p.2 :: Ω.elems⟩

private theorem EnvRead.consBinding
    {p : TypedBinder × Value} {Ω : Env}
    {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    EnvRead (Env.consBinding p Ω)
      ⟨π.pos + 1, π.projs⟩ v := by
  cases hread with
  | base hlook hinner =>
      exact .base (by
        simpa [Env.consBinding, Env.lookup] using hlook) hinner

private theorem EnvWrite.consBinding
    {p : TypedBinder × Value} {Ω Ω' : Env}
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {p : TypedBinder × Value} {Ω Ω' : Env}
    (hstep : DirectShrEnvEnd Γ Alpha Ω Ω') :
    DirectShrEnvEnd Γ Alpha
      (Env.consBinding p Ω) (Env.consBinding p Ω') := by
  cases hstep with
  | kill hread hdead hwrite =>
      exact .kill hread.consBinding hdead hwrite.consBinding

private theorem ShrEnvEnd.consBinding
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {p : TypedBinder × Value} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd Γ Alpha Ω Ω') :
    ShrEnvEnd Γ Alpha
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hstep : DirectShrEnvEnd Γ Alpha Ω Ω') :
    DirectShrEnvEnd Γ Alpha Ω.pushFrame Ω'.pushFrame := by
  cases hstep with
  | kill hread hdead hwrite =>
      exact .kill hread.pushFrame hdead hwrite.pushFrame

private theorem ShrEnvEnd.pushFrame
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd Γ Alpha Ω Ω') :
    ShrEnvEnd Γ Alpha Ω.pushFrame Ω'.pushFrame := by
  induction hsteps with
  | refl => exact .refl
  | tail hprefix hlast ih =>
      exact .tail ih hlast.pushFrame

private theorem Env.endHardShrBorrows_shr
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ (some α)) :
    ∀ Ω : Env,
      ShrEnvEnd Γ Alpha Ω (Ω.endHardShrBorrows Alpha) := by
  intro Ω
  cases Ω with
  | mk elems =>
    induction elems with
    | nil =>
        exact .refl
    | cons e tail ih =>
        let tailEnv : Env := ⟨tail⟩
        cases e with
        | frame =>
            have : ShrEnvEnd Γ Alpha tailEnv.pushFrame
                (tailEnv.endHardShrBorrows Alpha).pushFrame :=
              (ih : ShrEnvEnd Γ Alpha tailEnv
                (tailEnv.endHardShrBorrows Alpha)).pushFrame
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
              (ih : ShrEnvEnd Γ Alpha tailEnv
                (tailEnv.endHardShrBorrows Alpha)).consBinding
                (p := (binder, value.endHardShrBorrows Alpha))
            have hbatch : ShrEnvEnd Γ Alpha
                (Env.consBinding (binder, value) tailEnv)
                (Env.consBinding
                  (binder, value.endHardShrBorrows Alpha)
                  (tailEnv.endHardShrBorrows Alpha)) :=
              hheadSteps.trans htailSteps
            simpa [Env.consBinding, Env.endHardShrBorrows, tailEnv]
              using hbatch

theorem Env.endHardShrBorrows_reorg {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ (some α))
    (Ω : Env) :
    ReorgEnd D Δ Γ Alpha Ω (Ω.endHardShrBorrows Alpha) :=
  (Env.endHardShrBorrows_shr hdead Ω).toReorgEnd

end BorrowCheck.LLBCA

end
