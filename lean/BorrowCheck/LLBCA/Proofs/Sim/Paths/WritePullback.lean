module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen

@[expose] public section

namespace BorrowCheck.BC

theorem Write.nil_inv {source new out : Value}
    (h : Write source [] new out) : out = new := by
  cases h with
  | base hP hout => exact hout
  | derefBox hv hP hout hw | derefMutBorrow hv hP hout hw
  | derefShrBorrow hv hP hout hw | mutLoan hv hP hout hw
  | shrLoan hv hP hout hw | fieldTuple hv hi hP hout hw
  | resLoan hv hP hout hw
  | fieldCons hv hi hP hout hw => cases hP

/-- Invert the actual first write element without identifying it with a
    program projection. -/
theorem Write.cons_inv {source new out : Value} {e : PathElem} {Pi : PathElems}
    (h : Write source (e :: Pi) new out) :
    match source, e with
    | .box σ, .deref =>
        ∃ σ', out = .box σ' ∧ Write σ Pi new σ'
    | .mutBorrow α promise σ, .deref =>
        ∃ σ', out = .mutBorrow α promise σ' ∧ Write σ Pi new σ'
    | .shrBorrow α σ, .deref =>
        ∃ σ', out = .shrBorrow α σ' ∧ Write σ Pi new σ'
    | .mutLoan α σ, .loan =>
        ∃ σ', out = .mutLoan α σ' ∧ Write σ Pi new σ'
    | .shrLoan α σ, .loan =>
        ∃ σ', out = .shrLoan α σ' ∧ Write σ Pi new σ'
    | .resLoan α p σ β f, .loan =>
        ∃ σ', out = .resLoan α p σ' β f ∧ Write σ Pi new σ'
    | .tuple vs, .field i =>
        ∃ σ σ', vs[i]? = some σ ∧ out = .tuple (vs.set i σ') ∧ Write σ Pi new σ'
    | .cons T n τs vs, .field i =>
        ∃ σ σ', vs[i]? = some σ ∧
          out = .cons T n τs (vs.set i σ') ∧ Write σ Pi new σ'
    | _, _ => False := by
  cases h with
  | base hP hout => cases hP
  | derefBox hv hP hout hw | derefMutBorrow hv hP hout hw
  | derefShrBorrow hv hP hout hw | mutLoan hv hP hout hw | shrLoan hv hP hout hw
  | resLoan hv hP hout hw =>
      subst source
      cases hP
      exact ⟨_, hout, hw⟩
  | fieldTuple hv hi hP hout hw | fieldCons hv hi hP hout hw =>
      subst source
      cases hP
      exact ⟨_, _, hi, hout, hw⟩

theorem SharedSubtype.set_pair
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Value} {new new' : Value} {i : Nat}
    (hlen : vs.length = ws.length)
    (hs : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (hn : SharedSubtype D Δ Γ new new') :
    ∀ j (hj : j < (vs.set i new).length),
      SharedSubtype D Δ Γ (vs.set i new)[j]
        ((ws.set i new')[j]'(by simpa only [List.length_set, ← hlen] using hj)) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    simpa only [List.getElem_set_self] using hn
  · simp only [List.getElem_set, if_neg (Ne.symm hji)]
    exact hs j (by simpa only [List.length_set] using hj)

/-- Shared lowering of the replacement is monotone through an identical
    physical write path and source. No ordinary-subtyping conversion is used. -/
theorem Write.same_path_shared
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source new new' out out' : Value} {Pi : PathElems}
    (h : Write source Pi new out) (h' : Write source Pi new' out')
    (hs : SharedSubtype D Δ Γ new new') : SharedSubtype D Δ Γ out out' := by
  induction h generalizing out' with
  | base hP hout =>
      subst hP
      subst hout
      rw [h'.nil_inv]
      exact hs
  | derefBox hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      obtain ⟨inner, rfl, hw'⟩ := h'.cons_inv
      exact .box rfl rfl (ih hw' hs)
  | derefMutBorrow hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      obtain ⟨inner, rfl, hw'⟩ := h'.cons_inv
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih hw' hs)
  | derefShrBorrow hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      obtain ⟨inner, rfl, hw'⟩ := h'.cons_inv
      exact .shrBorrow rfl rfl (.refl rfl) (ih hw' hs)
  | mutLoan hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      obtain ⟨inner, rfl, hw'⟩ := h'.cons_inv
      exact .mutLoan rfl rfl (.refl rfl) (ih hw' hs)
  | shrLoan hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      obtain ⟨inner, rfl, hw'⟩ := h'.cons_inv
      exact .shrLoan rfl rfl (ih hw' hs)
  | resLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      obtain ⟨inner, rfl, hw'⟩ := h'.cons_inv
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (ih hw' hs) (.refl rfl)
  | fieldTuple hv hi hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      obtain ⟨old, inner, hget, rfl, hw'⟩ := h'.cons_inv
      have heq := Option.some.inj (hi.symm.trans hget)
      subst old
      have hs' := ih hw' hs
      exact .tuple rfl rfl (by simp)
        (SharedSubtype.set_pair rfl (fun j hj => .refl rfl) hs')
  | fieldCons hv hi hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      obtain ⟨old, inner, hget, rfl, hw'⟩ := h'.cons_inv
      have heq := Option.some.inj (hi.symm.trans hget)
      subst old
      have hs' := ih hw' hs
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
        (SharedSubtype.set_pair rfl (fun j hj => .refl rfl) hs')

/-- At zero remaining mutable program projections, a current write only
    restores transparent loans around the replacement. Read-only access may
    enter a live reserved loan, whose reserved wrapper cannot be introduced
    by this one-sided shared-lowering argument. -/
theorem Access.empty_write_right
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source old new lower out : Value} {Q : Projs} {Pi : PathElems} {k : Capa}
    (ha : Access Γ source Q k old Pi) (hQ : Q = []) (hk : k = .mut)
    (hw : Write source Pi new out) (hs : SharedSubtype D Δ Γ lower new) :
    SharedSubtype D Δ Γ lower out := by
  induction ha generalizing out with
  | base hP ht hPi => subst hPi; rw [hw.nil_inv]; exact hs
  | derefBox hv hP hPi ha ih | derefMutBorrow hv hP hPi hk ha ih
  | derefSharedBorrow hv hP hPi hk ha ih | fieldTuple hv hi hP hPi ha ih
  | fieldCons hv hi hP hPi ha ih => rw [hQ] at hP; cases hP
  | enterMutableLoan hv hd hP hPi ha ih =>
      subst hv
      subst hP
      subst hPi
      obtain ⟨inner, rfl, hw'⟩ := hw.cons_inv
      exact .mutLoanRight rfl rfl ((ih hQ hk hw').mono (Ctx.Le.kill_self _ _))
  | enterSharedLoan hv hne hP hPi ha ih =>
      exact (hne hk).elim
  | enterReservedLoan hv hl hne hP hPi ha ih =>
      exact (hne hk).elim

/-- Relate writes at independently constructed initial/current paths. -/
def WriteRelated (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (source : Value) (Pi : PathElems) (current : Value) (Pi' : PathElems) : Prop :=
  ∀ {new new' out out'}, Write source Pi new out → Write current Pi' new' out' →
    SharedSubtype D Δ Γ new new' → SharedSubtype D Δ Γ out out'

theorem WriteRelated.refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (source : Value) (Pi : PathElems) : WriteRelated D Δ Γ source Pi source Pi :=
  fun h h' hs => h.same_path_shared h' hs

theorem WriteRelated.base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (source current : Value) : WriteRelated D Δ Γ source [] current [] := by
  intro new new' out out' h h' hs
  rw [h.nil_inv, h'.nil_inv]
  exact hs

theorem WriteRelated.box {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {Pi Pi' : PathElems}
    (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ (.box source) (.deref :: Pi) (.box current) (.deref :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner, rfl, hwInner⟩ := hw.cons_inv
  obtain ⟨inner', rfl, hwInner'⟩ := hw'.cons_inv
  exact .box rfl rfl (h hwInner hwInner' hs)

theorem WriteRelated.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current promise promise' : Value} {α β : Option Lifetime} {Pi Pi' : PathElems}
    (hle : LftGe Γ α β) (hc : Compat D promise promise')
    (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ (.mutBorrow α promise source) (.deref :: Pi)
      (.mutBorrow β promise' current) (.deref :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner, rfl, hwInner⟩ := hw.cons_inv
  obtain ⟨inner', rfl, hwInner'⟩ := hw'.cons_inv
  exact .mutBorrow rfl rfl hle hc (h hwInner hwInner' hs)

theorem WriteRelated.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {α β : Option Lifetime} {Pi Pi' : PathElems}
    (hle : LftGe Γ α β) (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ (.shrBorrow α source) (.deref :: Pi)
      (.shrBorrow β current) (.deref :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner, rfl, hwInner⟩ := hw.cons_inv
  obtain ⟨inner', rfl, hwInner'⟩ := hw'.cons_inv
  exact .shrBorrow rfl rfl hle (h hwInner hwInner' hs)

/-- Read-only reserved descent preserves both wrappers rather than treating
    a live reservation as an erasable or freely introducible loan. -/
theorem WriteRelated.resLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current p p' f f' : Value} {α α' β β' : Option Lifetime}
    {Pi Pi' : PathElems}
    (ha : LftGe Γ α α') (hb : LftLe Γ β β')
    (hp : Compat D p p') (hf : SharedSubtype D Δ Γ f f')
    (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ (.resLoan α p source β f) (.loan :: Pi)
      (.resLoan α' p' current β' f') (.loan :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner, rfl, hi⟩ := hw.cons_inv
  obtain ⟨inner', rfl, hi'⟩ := hw'.cons_inv
  exact .resLoan rfl rfl ha hb hp (h hi hi' hs) hf

theorem WriteRelated.source_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {α : Option Lifetime} {Pi Pi' : PathElems}
    (hd : LftDead Γ α) (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ (.mutLoan α source) (.loan :: Pi) current Pi' := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner, rfl, hwInner⟩ := hw.cons_inv
  exact .mutLoanDeadLeft rfl rfl hd (h hwInner hw' hs)

theorem WriteRelated.source_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {α : Option Lifetime} {Pi Pi' : PathElems}
    (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ (.shrLoan α source) (.loan :: Pi) current Pi' := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner, rfl, hwInner⟩ := hw.cons_inv
  exact .shrLoanLeft rfl rfl (h hwInner hw' hs)

theorem WriteRelated.target_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {α : Option Lifetime} {Pi Pi' : PathElems}
    (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ source Pi (.mutLoan α current) (.loan :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner', rfl, hwInner'⟩ := hw'.cons_inv
  exact .mutLoanRight rfl rfl ((h hw hwInner' hs).mono (Ctx.Le.kill_self _ _))

theorem WriteRelated.target_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {α : Option Lifetime} {Pi Pi' : PathElems}
    (h : WriteRelated D Δ Γ source Pi current Pi') :
    WriteRelated D Δ Γ source Pi (.shrLoan α current) (.loan :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨inner', rfl, hwInner'⟩ := hw'.cons_inv
  exact .shrLoanRight rfl rfl (h hw hwInner' hs)

theorem WriteRelated.replace_tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs ws : List Value}
    {i : Nat} {e : Value} {Pi Pi' : PathElems}
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : WriteRelated D Δ Γ e Pi (ws[i]'(by omega)) Pi') :
    WriteRelated D Δ Γ (.tuple (vs.set i e)) (.field i :: Pi)
      (.tuple ws) (.field i :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨old, inner, hget, rfl, hwInner⟩ := hw.cons_inv
  obtain ⟨old', inner', hget', rfl, hwInner'⟩ := hw'.cons_inv
  have hi' : i < ws.length := by omega
  have heq : e = old := by simpa [hi] using hget
  have heq' : ws[i] = old' := (List.getElem?_eq_some_iff.mp hget').2
  subst old
  rw [← heq'] at hwInner'
  have hinner := h hwInner hwInner' hs
  simp only [List.set_set]
  exact .tuple rfl rfl (by simpa using hlen) (SharedSubtype.set_pair hlen hfields hinner)

theorem WriteRelated.replace_cons
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {n i : Nat}
    {τs σs vs ws : List Value}
    {e : Value} {Pi Pi' : PathElems}
    (hlenτ : τs.length = σs.length)
    (hcompat : ∀ j (hj : j < τs.length), Compat D τs[j] σs[j])
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : WriteRelated D Δ Γ e Pi (ws[i]'(by omega)) Pi') :
    WriteRelated D Δ Γ (.cons T n τs (vs.set i e)) (.field i :: Pi)
      (.cons T n σs ws) (.field i :: Pi') := by
  intro new new' out out' hw hw' hs
  obtain ⟨old, inner, hget, rfl, hwInner⟩ := hw.cons_inv
  obtain ⟨old', inner', hget', rfl, hwInner'⟩ := hw'.cons_inv
  have hi' : i < ws.length := by omega
  have heq : e = old := by simpa [hi] using hget
  have heq' : ws[i] = old' := (List.getElem?_eq_some_iff.mp hget').2
  subst old
  rw [← heq'] at hwInner'
  have hinner := h hwInner hwInner' hs
  simp only [List.set_set]
  exact .cons rfl rfl hlenτ hcompat (by simpa using hlen)
    (SharedSubtype.set_pair hlen hfields hinner)

end BorrowCheck.BC

end
