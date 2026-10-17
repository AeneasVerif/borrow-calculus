module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.EvalStatement

@[expose] public section

namespace BorrowCheck.BC

theorem Value.LayoutEquivalent.symm {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) : LayoutEquivalent D w v := by
  induction h with
  | refl he => exact .refl he.symm
  | tuple hv hw hlen hs ih =>
      exact .tuple hw hv hlen.symm (fun i hi => ih i (by omega))
  | mutBorrow hv hw hp hc ihp ihc => exact .mutBorrow hw hv ihp ihc
  | shrBorrow hv hw h ih => exact .shrBorrow hw hv ih
  | mutLoan hv hw h ih => exact .mutLoan hw hv ih
  | shrLoan hv hw h ih => exact .shrLoan hw hv ih
  | resBorrow hv hw hp hf ihp ihf => exact .resBorrow hw hv ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf => exact .resLoan hw hv ihp ihc ihf
  | box hv hw h ih => exact .box hw hv ih
  | adt hv hw hd hlen hs ih =>
      exact .adt hw hv hd hlen.symm (fun i hi => ih i (by omega))
  | cons hv hw hlent ht hlenv hs ih =>
      exact .cons hw hv hlent.symm (fun i hi => (ht i (by omega)).symm)
        hlenv.symm (fun i hi => ih i (by omega))
  | bot hv hw hc => exact .bot hw hv hc.symm
  | fnPtr hv hw hlen hs h ihs ih =>
      exact .fnPtr hw hv hlen.symm (fun βs hβ i hi => ihs βs hβ i (by omega)) ih
  | ifThenElse hv hw ha hb iha ihb => exact .ifThenElse hw hv iha ihb

theorem Value.LayoutEquivalent.trans {D : DeclCtx} {v w u : Value}
    (h : LayoutEquivalent D v w) (h' : LayoutEquivalent D w u) :
    LayoutEquivalent D v u := by
  induction h generalizing u with
  | refl he => subst he; exact h'
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .tuple rfl he.symm hlen hs
      | tuple he hu hlen' hs' =>
          cases he
          exact .tuple rfl hu (hlen.trans hlen') (fun i hi => ih i hi (hs' i (by omega)))
      | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
      | resLoan he | box he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .mutBorrow rfl he.symm hp hc
      | mutBorrow he hu hp' hc' =>
          cases he
          exact .mutBorrow rfl hu (ihp hp') (ihc hc')
      | tuple he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
      | resLoan he | box he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .shrBorrow rfl he.symm h
      | shrBorrow he hu h' =>
          cases he
          exact .shrBorrow rfl hu (ih h')
      | tuple he | mutBorrow he | mutLoan he | shrLoan he | resBorrow he
      | resLoan he | box he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .mutLoan rfl he.symm h
      | mutLoan he hu h' =>
          cases he
          exact .mutLoan rfl hu (ih h')
      | tuple he | mutBorrow he | shrBorrow he | shrLoan he | resBorrow he
      | resLoan he | box he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .shrLoan rfl he.symm h
      | shrLoan he hu h' =>
          cases he
          exact .shrLoan rfl hu (ih h')
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | resBorrow he
      | resLoan he | box he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .resBorrow rfl he.symm hp hf
      | resBorrow he hu hp' hf' =>
          cases he
          exact .resBorrow rfl hu (ihp hp') (ihf hf')
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resLoan he | box he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .resLoan rfl he.symm hp hc hf
      | resLoan he hu hp' hc' hf' =>
          cases he
          exact .resLoan rfl hu (ihp hp') (ihc hc') (ihf hf')
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | box he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .box rfl he.symm h
      | box he hu h' =>
          cases he
          exact .box rfl hu (ih h')
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | adt he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .adt rfl he.symm hd hlen hs
      | adt he hu hd' hlen' hs' =>
          cases he
          exact .adt rfl hu hd (hlen.trans hlen') (fun i hi => ih i hi (hs' i (by omega)))
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | box he | cons he | bot he | ifThenElse he | fnPtr he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .cons rfl he.symm hlent ht hlen hs
      | cons he hu hlent' ht' hlen' hs' =>
          cases he
          exact .cons rfl hu (hlent.trans hlent')
            (fun i hi => (ht i hi).trans (ht' i (by omega)))
            (hlen.trans hlen') (fun i hi => ih i hi (hs' i (by omega)))
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | box he | adt he | bot he | ifThenElse he | fnPtr he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .bot rfl he.symm hc
      | bot he hu hc' =>
          cases he
          exact .bot rfl hu (hc.trans hc')
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | box he | adt he | cons he | ifThenElse he | fnPtr he => cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .fnPtr rfl he.symm hlen hs h
      | fnPtr he hu hlen' hs' h' =>
          cases he
          exact .fnPtr rfl hu (hlen.trans hlen')
            (fun βs hβ i hi => ihs βs hβ i hi (hs' βs hβ i (by omega)))
            (fun βs hβ => ih βs hβ (h' βs hβ))
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | box he | adt he | cons he | bot he
      | ifThenElse he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases h' with
      | refl he => exact .ifThenElse rfl he.symm ha hb
      | ifThenElse he hu ha' hb' =>
          cases he
          exact .ifThenElse rfl hu (iha ha') (ihb hb')
      | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he
      | resBorrow he | resLoan he | box he | adt he | cons he | bot he | fnPtr he => cases he

private theorem fold_symbols_eq {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (hs : ∀ i (hi : i < vs.length), vs[i].symbols = ws[i].symbols) :
    vs.foldl (fun acc v => acc ∪ v.symbols) ∅ =
      ws.foldl (fun acc v => acc ∪ v.symbols) ∅ := by
  apply Finset.ext
  intro s
  simp only [mem_foldl_union, Finset.notMem_empty, false_or]
  constructor
  · rintro ⟨v, hv, hs'⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨ws[i], List.getElem_mem (by omega), hs i hi ▸ hs'⟩
  · rintro ⟨w, hw, hs'⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨vs[i], List.getElem_mem (by omega), (hs i (by omega)).symm ▸ hs'⟩

theorem Value.LayoutEquivalent.symbols {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) : v.symbols = w.symbols := by
  induction h with
  | refl he => exact congrArg Value.symbols he
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simpa only [Value.symbols] using fold_symbols_eq hlen ih
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.symbols, ihp, ihc]
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simpa only [Value.symbols] using ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simpa only [Value.symbols] using ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simpa only [Value.symbols] using ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.symbols, ihp, ihf]
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.symbols, ihp, ihc, ihf]
  | box hv hw h ih =>
      subst hv; subst hw
      simpa only [Value.symbols] using ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simpa only [Value.symbols] using fold_symbols_eq hlen ih
  | cons hv hw hlent ht hlenv hs ih =>
      subst hv; subst hw
      simpa only [Value.symbols] using fold_symbols_eq hlenv ih
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.symbols]
  | @fnPtr _ _ n _ τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      have hγ : (List.replicate n Lifetime.static).length = n := List.length_replicate
      have ho : ∀ x : Value,
          (x.openBody ((List.replicate n Lifetime.static).map some)).symbols = x.symbols :=
        fun x => Value.symbols_openLft _ x 0
      have ihs' : ∀ i (hi : i < τs.length), τs[i].symbols = (τs'[i]'(hlen ▸ hi)).symbols :=
        fun i hi => by simpa only [ho] using ihs _ hγ i hi
      have ih' : τ.symbols = τ'.symbols := by simpa only [ho] using ih _ hγ
      simp only [Value.symbols, ih', fold_symbols_eq hlen ihs']
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simp only [Value.symbols, iha, ihb]

theorem Value.LayoutEquivalent.isBot {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) : v.isBot = w.isBot := by
  cases h with
  | refl he => exact congrArg Value.isBot he
  | tuple hv hw => subst hv; subst hw; rfl
  | mutBorrow hv hw => subst hv; subst hw; rfl
  | shrBorrow hv hw => subst hv; subst hw; rfl
  | mutLoan hv hw => subst hv; subst hw; rfl
  | shrLoan hv hw => subst hv; subst hw; rfl
  | resBorrow hv hw => subst hv; subst hw; rfl
  | resLoan hv hw => subst hv; subst hw; rfl
  | box hv hw => subst hv; subst hw; rfl
  | adt hv hw => subst hv; subst hw; rfl
  | cons hv hw => subst hv; subst hw; rfl
  | bot hv hw => subst hv; subst hw; rfl
  | fnPtr hv hw => subst hv; subst hw; rfl
  | ifThenElse hv hw => subst hv; subst hw; rfl

/-- Only binding values vary; names and their order are retained. -/
def Env.LayoutEquivalent (D : DeclCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ Value.LayoutEquivalent D p.2 q.2)
    Ω.bindings Ω'.bindings

theorem Env.LayoutEquivalent.refl {D : DeclCtx} (Ω : Env) :
    LayoutEquivalent D Ω Ω := by
  apply List.forall₂_same.mpr
  intro p hp
  exact ⟨rfl, .refl rfl⟩

theorem Env.LayoutEquivalent.symm {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') : LayoutEquivalent D Ω' Ω := by
  exact h.flip.imp (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)

theorem Env.LayoutEquivalent.trans {D : DeclCtx} {Ω Ω' Ω'' : Env}
    (h : LayoutEquivalent D Ω Ω') (h' : LayoutEquivalent D Ω' Ω'') :
    LayoutEquivalent D Ω Ω'' := by
  unfold LayoutEquivalent at *
  generalize Ω.bindings = ps, Ω'.bindings = qs, Ω''.bindings = rs at *
  induction h generalizing rs with
  | nil =>
      cases h' with
      | nil => exact .nil
  | cons hp hs ih =>
      cases h' with
      | cons hq ht => exact .cons ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩ (ih _ ht)

theorem Env.LayoutEquivalent.names {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') :
    Ω.bindings.map Prod.fst = Ω'.bindings.map Prod.fst := by
  have hh := h
  unfold LayoutEquivalent at hh
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction hh with
  | nil => rfl
  | cons hp hs ih => simp only [List.map_cons, hp.1, ih]

theorem Env.LayoutEquivalent.lookup {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') {i : Nat} {v : Value}
    (hv : Ω.lookup i = some v) :
    ∃ w, Ω'.lookup i = some w ∧ Value.LayoutEquivalent D v w := by
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hp
  have hlen := h.length_eq
  have hi' : i < Ω'.bindings.length := by omega
  have hpq := h.get hi hi'
  rw [List.get_eq_getElem, List.get_eq_getElem, hget] at hpq
  exact ⟨Ω'.bindings[i].2,
    by simp only [Env.lookup, List.getElem?_eq_getElem hi', Option.map_some],
    he ▸ hpq.2⟩

theorem Env.LayoutEquivalent.findVarPos {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') (x : String) :
    Ω.findVarPos x = Ω'.findVarPos x := by
  have hn := congrArg (fun ns => ns.findIdx? (fun y => y == x)) h.names
  simpa only [Env.findVarPos, List.findIdx?_map, Function.comp_def] using hn

theorem Env.LayoutEquivalent.symbols {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') : Ω.symbols = Ω'.symbols := by
  unfold Env.symbols
  apply List.rel_foldl
    (R := fun p q : String × Value => p.1 = q.1 ∧ Value.LayoutEquivalent D p.2 q.2)
    (P := Eq) ?_ rfl h
  intro acc acc' he p q hpq
  subst he
  change acc ∪ p.2.symbols = acc ∪ q.2.symbols
  rw [hpq.2.symbols]

theorem Value.LayoutEquivalent.set {D : DeclCtx} {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (hs : ∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i])
    (i : Nat) {v w : Value} (h : LayoutEquivalent D v w) :
    ∀ j (hj : j < (vs.set i v).length),
      LayoutEquivalent D (vs.set i v)[j]
        ((ws.set i w)[j]'(by simpa only [List.length_set, ← hlen] using hj)) := by
  intro j hj
  have hv : j < vs.length := by simpa using hj
  have hw : j < ws.length := by omega
  by_cases he : i = j
  · subst j
    simpa only [List.getElem_set_self] using h
  · simpa only [List.getElem_set_ne he] using hs j hv

/-- Control results and lifetime contexts stay exact. -/
def Outcome.LayoutEquivalent (D : DeclCtx) : Outcome → Outcome → Prop
  | .abort, .abort => True
  | .state r Γ Ω, .state r' Γ' Ω' =>
      r = r' ∧ Γ = Γ' ∧ Env.LayoutEquivalent D Ω Ω'
  | _, _ => False

theorem Outcome.LayoutEquivalent.refl {D : DeclCtx} (o : Outcome) :
    LayoutEquivalent D o o := by
  cases o with
  | abort => trivial
  | state r Γ Ω => exact ⟨rfl, rfl, .refl Ω⟩

theorem Outcome.LayoutEquivalent.trans {D : DeclCtx} {o p q : Outcome}
    (h : LayoutEquivalent D o p) (h' : LayoutEquivalent D p q) :
    LayoutEquivalent D o q := by
  cases o with
  | abort =>
      cases p with
      | abort => exact h'
      | state r Γ Ω => cases h
  | state r Γ Ω =>
      cases p with
      | abort => cases h
      | state r' Γ' Ω' =>
          cases q with
          | abort => cases h'
          | state r'' Γ'' Ω'' =>
              exact ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

end BorrowCheck.BC
