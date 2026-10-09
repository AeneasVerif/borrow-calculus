module

public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA.Program

/-- A proof-only code observation; the simulation never evaluates this erased program. -/
def eraseLifetimes : BC.Subst :=
  ⟨fun _ => ⟨"__layout_lifetime"⟩, BC.Value.var⟩

def SameLifetimeErasure (b b' : BC.Block) : Prop :=
  BC.Block.subst eraseLifetimes b = BC.Block.subst eraseLifetimes b'

theorem value_erasure_inv {v w : BC.Value}
    (h : v.subst eraseLifetimes = w.subst eraseLifetimes) :
    match v with
    | .lit l => w = .lit l
    | .symbolic s l => w = .symbolic s l
    | .ifThenElse s τ₀ τ₁ =>
        ∃ τ'₀ τ'₁, w = .ifThenElse s τ'₀ τ'₁ ∧
          τ₀.subst eraseLifetimes = τ'₀.subst eraseLifetimes ∧
          τ₁.subst eraseLifetimes = τ'₁.subst eraseLifetimes
    | .var a => w = .var a
    | .tuple vs => ∃ ws, w = .tuple ws ∧ vs.map (BC.Value.subst eraseLifetimes) =
        ws.map (BC.Value.subst eraseLifetimes)
    | .mutBorrow _ p c => ∃ β p' c', w = .mutBorrow β p' c' ∧
        p.subst eraseLifetimes = p'.subst eraseLifetimes ∧
        c.subst eraseLifetimes = c'.subst eraseLifetimes
    | .resBorrow _ p _ f => ∃ α' p' β' f', w = .resBorrow α' p' β' f' ∧
        p.subst eraseLifetimes = p'.subst eraseLifetimes ∧
        f.subst eraseLifetimes = f'.subst eraseLifetimes
    | .resLoan _ p c _ f => ∃ α' p' c' β' f', w = .resLoan α' p' c' β' f' ∧
        p.subst eraseLifetimes = p'.subst eraseLifetimes ∧
        c.subst eraseLifetimes = c'.subst eraseLifetimes ∧
        f.subst eraseLifetimes = f'.subst eraseLifetimes
    | .shrBorrow _ t => ∃ β t', w = .shrBorrow β t' ∧
        t.subst eraseLifetimes = t'.subst eraseLifetimes
    | .mutLoan _ t => ∃ β t', w = .mutLoan β t' ∧
        t.subst eraseLifetimes = t'.subst eraseLifetimes
    | .shrLoan _ t => ∃ β t', w = .shrLoan β t' ∧
        t.subst eraseLifetimes = t'.subst eraseLifetimes
    | .box t => ∃ t', w = .box t' ∧ t.subst eraseLifetimes = t'.subst eraseLifetimes
    | .bot t => ∃ t', w = .bot t' ∧ t.subst eraseLifetimes = t'.subst eraseLifetimes
    | .adt T αs ts => ∃ βs ts', w = .adt T βs ts' ∧ αs.length = βs.length ∧
        ts.map (BC.Value.subst eraseLifetimes) = ts'.map (BC.Value.subst eraseLifetimes)
    | .cons T n ts vs => ∃ ts' vs', w = .cons T n ts' vs' ∧
        ts.map (BC.Value.subst eraseLifetimes) = ts'.map (BC.Value.subst eraseLifetimes) ∧
        vs.map (BC.Value.subst eraseLifetimes) = vs'.map (BC.Value.subst eraseLifetimes)
    | .fnPtr ts t => ∃ ts' t', w = .fnPtr ts' t' ∧
        ts.map (BC.Value.subst eraseLifetimes) = ts'.map (BC.Value.subst eraseLifetimes) ∧
        t.subst eraseLifetimes = t'.subst eraseLifetimes := by
  cases v with
  | lit l =>
      cases w with
      | lit l' =>
          simp only [BC.Value.subst, BC.Value.lit.injEq] at h
          subst l'
          rfl
      | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | var a =>
      cases w with
      | var b =>
          simp [BC.Value.subst, eraseLifetimes] at h
          subst b
          rfl
      | lit | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | tuple vs =>
      cases w with
      | tuple ws =>
          simp only [BC.Value.subst, BC.Value.tuple.injEq] at h
          exact ⟨ws, rfl, h⟩
      | lit | var | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | mutBorrow α p c =>
      cases w with
      | mutBorrow β p' c' =>
          simp only [BC.Value.subst, BC.Value.mutBorrow.injEq] at h
          exact ⟨β, p', c', rfl, h.2.1, h.2.2⟩
      | lit | var | tuple | shrBorrow | mutLoan | shrLoan | box | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | shrBorrow α t =>
      cases w with
      | shrBorrow β t' =>
          simp only [BC.Value.subst, BC.Value.shrBorrow.injEq] at h
          exact ⟨β, t', rfl, h.2⟩
      | lit | var | tuple | mutBorrow | mutLoan | shrLoan | box | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | mutLoan α t =>
      cases w with
      | mutLoan β t' =>
          simp only [BC.Value.subst, BC.Value.mutLoan.injEq] at h
          exact ⟨β, t', rfl, h.2⟩
      | lit | var | tuple | mutBorrow | shrBorrow | shrLoan | box | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | shrLoan α t =>
      cases w with
      | shrLoan β t' =>
          simp only [BC.Value.subst, BC.Value.shrLoan.injEq] at h
          exact ⟨β, t', rfl, h.2⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | box | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | box t =>
      cases w with
      | box t' =>
          simp only [BC.Value.subst, BC.Value.box.injEq] at h
          exact ⟨t', rfl, h⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | bot | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | bot t =>
      cases w with
      | bot t' =>
          simp only [BC.Value.subst, BC.Value.bot.injEq] at h
          exact ⟨t', rfl, h⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | adt | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | adt T αs ts =>
      cases w with
      | adt U βs ts' =>
          simp only [BC.Value.subst, BC.Value.adt.injEq] at h
          obtain ⟨rfl, hα, ht⟩ := h
          exact ⟨βs, ts', rfl, by simpa only [List.length_map] using congrArg List.length hα, ht⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | cons
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | cons T n ts vs =>
      cases w with
      | cons U m ts' vs' =>
          simp only [BC.Value.subst, BC.Value.cons.injEq] at h
          obtain ⟨rfl, rfl, ht, hv⟩ := h
          exact ⟨ts', vs', rfl, ht, hv⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt
      | resBorrow | resLoan | symbolic | ifThenElse | fnPtr =>
          simp [BC.Value.subst, eraseLifetimes] at h
  | resBorrow α p β f =>
      cases w with
      | resBorrow α' p' β' f' =>
          simp only [BC.Value.subst, BC.Value.resBorrow.injEq] at h
          exact ⟨α', p', β', f', rfl, h.2.1, h.2.2.2⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt
      | cons | resLoan | symbolic | ifThenElse | fnPtr => simp [BC.Value.subst, eraseLifetimes] at h
  | resLoan α p c β f =>
      cases w with
      | resLoan α' p' c' β' f' =>
          simp only [BC.Value.subst, BC.Value.resLoan.injEq] at h
          exact ⟨α', p', c', β', f', rfl, h.2.1, h.2.2.1, h.2.2.2.2⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt
      | cons | resBorrow | symbolic | ifThenElse | fnPtr => simp [BC.Value.subst, eraseLifetimes] at h
  | symbolic s l =>
      cases w with
      | symbolic s' l' =>
          simp only [BC.Value.subst, BC.Value.symbolic.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt
      | cons | resBorrow | resLoan | ifThenElse | fnPtr => simp [BC.Value.subst, eraseLifetimes] at h
  | ifThenElse s τ₀ τ₁ =>
      cases w with
      | ifThenElse s' τ'₀ τ'₁ =>
          simp only [BC.Value.subst, BC.Value.ifThenElse.injEq] at h
          obtain ⟨rfl, h₀, h₁⟩ := h
          exact ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt
      | cons | resBorrow | resLoan | symbolic | fnPtr => simp [BC.Value.subst, eraseLifetimes] at h
  | fnPtr ts t =>
      cases w with
      | fnPtr ts' t' =>
          simp only [BC.Value.subst, BC.Value.fnPtr.injEq] at h
          exact ⟨ts', t', rfl, h.1, h.2⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot | adt
      | cons | resBorrow | resLoan | symbolic | ifThenElse =>
          simp [BC.Value.subst, eraseLifetimes] at h

theorem erased_value_shape (v : BC.Value) :
    (v.subst eraseLifetimes).shape = v.shape := by
  induction v using BC.Value.induct with
  | lit l => simp [BC.Value.subst, BC.Value.shape]
  | symbolic s l => simp [BC.Value.subst, BC.Value.shape]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [BC.Value.subst, BC.Value.shape, ih₀]
  | var a => simp [BC.Value.subst, BC.Value.shape, eraseLifetimes]
  | tuple vs ih =>
      simp only [BC.Value.subst, BC.Value.shape, List.map_map, Function.comp_def,
        BC.Shape.tuple.injEq]
      apply List.map_congr_left
      intro v hv
      exact ih v hv
  | mutBorrow α p c ihp ihc => simp only [BC.Value.subst, BC.Value.shape, ihp, ihc]
  | resBorrow α p β f ihp ihf => simp only [BC.Value.subst, BC.Value.shape, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.subst, BC.Value.shape, ihc]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih | box t ih | bot t ih =>
      simp only [BC.Value.subst, BC.Value.shape, ih]
  | adt T αs ts ih =>
      simp only [BC.Value.subst, BC.Value.shape, List.map_map, Function.comp_def,
        BC.Shape.adt.injEq, true_and]
      apply List.map_congr_left
      intro v hv
      exact ih v hv
  | cons T n ts vs iht ihv =>
      simp only [BC.Value.subst, BC.Value.shape, List.map_map, Function.comp_def,
        BC.Shape.adt.injEq, true_and]
      apply List.map_congr_left
      intro v hv
      exact iht v hv
  | fnPtr ts t ihs ih =>
      simp only [BC.Value.subst, BC.Value.shape, List.map_map, Function.comp_def,
        BC.Shape.fnPtr.injEq, ih, and_true]
      apply List.map_congr_left
      intro v hv
      exact ihs v hv

theorem value_shape_of_erasure {v w : BC.Value}
    (h : v.subst eraseLifetimes = w.subst eraseLifetimes) : v.shape = w.shape :=
  (erased_value_shape v).symm.trans ((congrArg BC.Value.shape h).trans (erased_value_shape w))

theorem erased_list_relation {vs ws : List BC.Value}
    (h : vs.map (BC.Value.subst eraseLifetimes) = ws.map (BC.Value.subst eraseLifetimes)) :
    List.Forall₂ (fun v w => v.subst eraseLifetimes = w.subst eraseLifetimes) vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => exact .nil
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          have he := List.cons.inj h
          exact .cons he.1 (ih he.2)

private theorem erased_list_wf {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {vs ws : List BC.Value}
    (hs : ∀ v ∈ vs, v.WellFormed D δ)
    (ih : ∀ v ∈ vs, ∀ {w : BC.Value}, v.WellFormed D δ →
      v.subst eraseLifetimes = w.subst eraseLifetimes → w.WellFormed D δ)
    (he : vs.map (BC.Value.subst eraseLifetimes) = ws.map (BC.Value.subst eraseLifetimes)) :
    ∀ w ∈ ws, w.WellFormed D δ := by
  have hrel := erased_list_relation he
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < vs.length := by rw [hrel.length_eq]; exact hi
  exact ih vs[i] (List.getElem_mem hi') (hs _ (List.getElem_mem hi')) (hrel.get hi' hi)

theorem value_wf_of_erasure {D : BC.DeclCtx} {δ : BC.TyVarCtx} {v w : BC.Value}
    (hD : D.WellFormed) (hv : v.WellFormed D δ)
    (he : v.subst eraseLifetimes = w.subst eraseLifetimes) : w.WellFormed D δ := by
  induction v using BC.Value.induct generalizing w with
  | symbolic s l =>
      have hw := value_erasure_inv he
      dsimp at hw
      subst w
      exact hv
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := value_erasure_inv he
      simp only [BC.Value.WellFormed] at hv ⊢
      have hw₀ := ih₀ hv.2.1 h₀
      have hw₁ := ih₁ hv.2.2 h₁
      exact ⟨BC.Compat.ofShape hw₀ hw₁
        ((value_shape_of_erasure h₀).symm.trans
          (hv.1.toShape.trans (value_shape_of_erasure h₁))), hw₀, hw₁⟩
  | lit l =>
      have hw := value_erasure_inv he
      dsimp at hw
      subst w
      exact hv
  | var a =>
      have hw := value_erasure_inv he
      dsimp at hw
      subst w
      exact hv
  | tuple vs ih =>
      obtain ⟨ws, rfl, hmap⟩ := value_erasure_inv he
      exact BC.Value.WellFormed.tuple_iff.mpr
        (erased_list_wf (BC.Value.WellFormed.tuple_iff.mp hv) ih hmap)
  | mutBorrow α p c ihp ihc =>
      obtain ⟨β, p', c', rfl, hp, hc⟩ := value_erasure_inv he
      obtain ⟨hpc, hwp, hwc⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hv
      have hwp' := ihp hwp hp
      have hwc' := ihc hwc hc
      exact BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShape hwp' hwc'
          ((value_shape_of_erasure hp).symm.trans (hpc.toShape.trans (value_shape_of_erasure hc))),
          hwp', hwc'⟩
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      obtain ⟨β, t', rfl, ht⟩ := value_erasure_inv he
      rw [BC.Value.WellFormed] at hv ⊢
      exact ih hv ht
  | resBorrow α p β f ihp ihf =>
      obtain ⟨α', p', β', f', rfl, hp, hf⟩ := value_erasure_inv he
      obtain ⟨hpf, hwp, hwf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hv
      have hwp' := ihp hwp hp
      have hwf' := ihf hwf hf
      exact BC.Value.WellFormed.resBorrow_iff.mpr
        ⟨BC.Compat.ofShape hwp' hwf'
          ((value_shape_of_erasure hp).symm.trans (hpf.toShape.trans (value_shape_of_erasure hf))),
          hwp', hwf'⟩
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨α', p', c', β', f', rfl, hp, hc, hf⟩ := value_erasure_inv he
      obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := BC.Value.WellFormed.resLoan_iff.mp hv
      have hwp' := ihp hwp hp
      have hwc' := ihc hwc hc
      have hwf' := ihf hwf hf
      exact BC.Value.WellFormed.resLoan_iff.mpr
        ⟨BC.Compat.ofShape hwp' hwc'
          ((value_shape_of_erasure hp).symm.trans (hpc.toShape.trans (value_shape_of_erasure hc))),
          BC.Compat.ofShape hwp' hwf'
          ((value_shape_of_erasure hp).symm.trans (hpf.toShape.trans (value_shape_of_erasure hf))),
          hwp', hwc', hwf'⟩
  | box t ih | bot t ih =>
      obtain ⟨t', rfl, ht⟩ := value_erasure_inv he
      rw [BC.Value.WellFormed] at hv ⊢
      exact ih hv ht
  | adt T αs ts ih =>
      obtain ⟨βs, ts', rfl, hα, ht⟩ := value_erasure_inv he
      obtain ⟨⟨Td, hd, hαd, hτd⟩, hts⟩ := BC.Value.WellFormed.adt_iff.mp hv
      have hrel := erased_list_relation ht
      exact BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨Td, hd, hαd.trans hα, hτd.trans hrel.length_eq⟩, erased_list_wf hts ih ht⟩
  | cons T n ts vs iht ihv =>
      obtain ⟨ts', vs', rfl, ht, hvs⟩ := value_erasure_inv he
      obtain ⟨hts, ⟨Td, hd, hτd, hn, hlen, hfields⟩, hvFields⟩ :=
        BC.Value.WellFormed.cons_iff.mp hv
      let αs : List (Option BC.Lifetime) := List.replicate Td.lifetimes.length none
      have hheader : (BC.Value.adt T αs ts).WellFormed D δ :=
        BC.Value.WellFormed.adt_iff.mpr ⟨⟨Td, hd, by simp [αs], hτd⟩, hts⟩
      have hrel := erased_list_relation ht
      have hrelv := erased_list_relation hvs
      have hargs := erased_list_wf hts iht ht
      have hfieldsWF := erased_list_wf hvFields ihv hvs
      have hheader' : (BC.Value.adt T αs ts').WellFormed D δ :=
        BC.Value.WellFormed.adt_iff.mpr
          ⟨⟨Td, hd, by simp [αs], hτd.trans hrel.length_eq⟩, hargs⟩
      have hshape : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
        apply List.ext_getElem
        · simpa using hrel.length_eq
        · intro i hi hi'
          simp only [List.getElem_map]
          exact value_shape_of_erasure (hrel.get (by simpa using hi) (by simpa using hi'))
      have hlenf : (Td.fieldTypes n αs ts').length = (Td.fieldTypes n αs ts).length := by
        simp [BC.TypeDecl.fieldTypes]
      refine BC.Value.WellFormed.cons_iff.mpr ⟨hargs, ⟨Td, hd, hτd.trans hrel.length_eq, hn,
        hlenf.trans (hlen.trans hrelv.length_eq), ?_⟩, hfieldsWF⟩
      intro i hi hi'
      have hiv : i < vs.length := by rw [hrelv.length_eq]; exact hi'
      have hif : i < (Td.fieldTypes n αs ts).length := by
        simpa only [αs, hlen] using hiv
      have hfc := BC.TypeDecl.fieldTypes_compat hD hd hheader hheader' hshape i hif hi
      have hvc : BC.Compat D vs[i] vs'[i] :=
        BC.Compat.ofShape (hvFields _ (List.getElem_mem hiv))
          (hfieldsWF _ (List.getElem_mem hi'))
          (value_shape_of_erasure (hrelv.get hiv hi'))
      exact hfc.symm.trans ((hfields i hif hiv).trans hvc)
  | fnPtr ts t ihs ih =>
      obtain ⟨ts', t', rfl, hts, ht⟩ := value_erasure_inv he
      rw [BC.Value.WellFormed.fnPtr_iff] at hv ⊢
      exact ⟨erased_list_wf hv.1 ihs hts, ih hv.2 ht⟩

theorem value_compat_of_erasure {D : BC.DeclCtx} {δ : BC.TyVarCtx} {v w : BC.Value}
    (hD : D.WellFormed) (hv : v.WellFormed D δ)
    (he : v.subst eraseLifetimes = w.subst eraseLifetimes) : BC.Compat D v w :=
  BC.Compat.ofShape hv (value_wf_of_erasure hD hv he) (value_shape_of_erasure he)

theorem map_eq_relation {α β γ : Type} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (h : xs.map f = ys.map g) :
    List.Forall₂ (fun x y => f x = g y) xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y ys => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          have he := List.cons.inj h
          exact .cons he.1 (ih he.2)

theorem operand_erasure_inv {op op' : BC.Operand}
    (h : op.subst eraseLifetimes = op'.subst eraseLifetimes) :
    match op with
    | .move p => op' = .move p
    | .copy p => op' = .copy p
    | .lit l => op' = .lit l
    | .tuple ops => ∃ ops', op' = .tuple ops' ∧
        ops.map (BC.Operand.subst eraseLifetimes) = ops'.map (BC.Operand.subst eraseLifetimes)
    | .cons T n αs ts ops => ∃ βs ts' ops', op' = .cons T n βs ts' ops' ∧
        αs.length = βs.length ∧
        ts.map (BC.Value.subst eraseLifetimes) = ts'.map (BC.Value.subst eraseLifetimes) ∧
        ops.map (BC.Operand.subst eraseLifetimes) = ops'.map (BC.Operand.subst eraseLifetimes) := by
  cases op with
  | move p =>
      cases op' with
      | move q =>
          simp only [BC.Operand.subst, BC.Operand.move.injEq] at h
          subst q
          rfl
      | copy | lit | tuple | cons => simp [BC.Operand.subst] at h
  | copy p =>
      cases op' with
      | copy q =>
          simp only [BC.Operand.subst, BC.Operand.copy.injEq] at h
          subst q
          rfl
      | move | lit | tuple | cons => simp [BC.Operand.subst] at h
  | lit l =>
      cases op' with
      | lit l' =>
          simp only [BC.Operand.subst, BC.Operand.lit.injEq] at h
          subst l'
          rfl
      | move | copy | tuple | cons => simp [BC.Operand.subst] at h
  | tuple ops =>
      cases op' with
      | tuple ops' =>
          simp only [BC.Operand.subst, BC.Operand.tuple.injEq] at h
          exact ⟨ops', rfl, h⟩
      | move | copy | lit | cons => simp [BC.Operand.subst] at h
  | cons T n αs ts ops =>
      cases op' with
      | cons U m βs ts' ops' =>
          simp only [BC.Operand.subst, BC.Operand.cons.injEq] at h
          obtain ⟨rfl, rfl, hα, ht, hops⟩ := h
          exact ⟨βs, ts', ops', rfl,
            by simpa only [List.length_map] using congrArg List.length hα, ht, hops⟩
      | move | copy | lit | tuple => simp [BC.Operand.subst] at h

theorem rvalue_erasure_inv {rv rv' : BC.Rvalue}
    (h : rv.subst eraseLifetimes = rv'.subst eraseLifetimes) :
    match rv with
    | .op op => ∃ op', rv' = .op op' ∧ op.subst eraseLifetimes = op'.subst eraseLifetimes
    | .mutBorrow p => rv' = .mutBorrow p
    | .resBorrow p => rv' = .resBorrow p
    | .shrBorrow p => rv' = .shrBorrow p
    | .unOp f op => ∃ op', rv' = .unOp f op' ∧ op.subst eraseLifetimes = op'.subst eraseLifetimes
    | .binOp f op₀ op₁ => ∃ op'₀ op'₁, rv' = .binOp f op'₀ op'₁ ∧
        op₀.subst eraseLifetimes = op'₀.subst eraseLifetimes ∧
        op₁.subst eraseLifetimes = op'₁.subst eraseLifetimes
    | .new op => ∃ op', rv' = .new op' ∧ op.subst eraseLifetimes = op'.subst eraseLifetimes
    | .fnPtr f αs ts => ∃ βs ts', rv' = .fnPtr f βs ts' ∧ αs.length = βs.length ∧
        ts.map (BC.Value.subst eraseLifetimes) = ts'.map (BC.Value.subst eraseLifetimes) := by
  cases rv with
  | op op =>
      cases rv' with
      | op op' =>
          simp only [BC.Rvalue.subst, BC.Rvalue.op.injEq] at h
          exact ⟨op', rfl, h⟩
      | mutBorrow | resBorrow | shrBorrow | unOp | binOp | new | fnPtr => simp [BC.Rvalue.subst] at h
  | mutBorrow p =>
      cases rv' with
      | mutBorrow q =>
          simp only [BC.Rvalue.subst, BC.Rvalue.mutBorrow.injEq] at h
          subst q
          rfl
      | op | resBorrow | shrBorrow | unOp | binOp | new | fnPtr => simp [BC.Rvalue.subst] at h
  | resBorrow p =>
      cases rv' with
      | resBorrow q =>
          simp only [BC.Rvalue.subst, BC.Rvalue.resBorrow.injEq] at h
          subst q
          rfl
      | op | mutBorrow | shrBorrow | unOp | binOp | new | fnPtr => simp [BC.Rvalue.subst] at h
  | shrBorrow p =>
      cases rv' with
      | shrBorrow q =>
          simp only [BC.Rvalue.subst, BC.Rvalue.shrBorrow.injEq] at h
          subst q
          rfl
      | op | mutBorrow | resBorrow | unOp | binOp | new | fnPtr => simp [BC.Rvalue.subst] at h
  | unOp f op =>
      cases rv' with
      | unOp g op' =>
          cases f with
          | neg =>
              cases g with
              | neg =>
                  simp only [BC.Rvalue.subst, BC.Rvalue.unOp.injEq, true_and] at h
                  exact ⟨op', rfl, h⟩
      | op | mutBorrow | resBorrow | shrBorrow | binOp | new | fnPtr => simp [BC.Rvalue.subst] at h
  | binOp f op₀ op₁ =>
      cases rv' with
      | binOp g op'₀ op'₁ =>
          simp only [BC.Rvalue.subst, BC.Rvalue.binOp.injEq] at h
          obtain ⟨rfl, h₀, h₁⟩ := h
          exact ⟨op'₀, op'₁, rfl, h₀, h₁⟩
      | op | mutBorrow | resBorrow | shrBorrow | unOp | new | fnPtr => simp [BC.Rvalue.subst] at h
  | new op =>
      cases rv' with
      | new op' =>
          simp only [BC.Rvalue.subst, BC.Rvalue.new.injEq] at h
          exact ⟨op', rfl, h⟩
      | op | mutBorrow | resBorrow | shrBorrow | unOp | binOp | fnPtr => simp [BC.Rvalue.subst] at h
  | fnPtr f αs ts =>
      cases rv' with
      | fnPtr g βs ts' =>
          simp only [BC.Rvalue.subst, BC.Rvalue.fnPtr.injEq] at h
          obtain ⟨rfl, hα, ht⟩ := h
          exact ⟨βs, ts', rfl, by simpa only [List.length_map] using congrArg List.length hα, ht⟩
      | op | mutBorrow | resBorrow | shrBorrow | unOp | binOp | new => simp [BC.Rvalue.subst] at h

theorem statement_erasure_inv {s s' : BC.Statement}
    (h : s.subst eraseLifetimes = s'.subst eraseLifetimes) :
    match s with
    | .abort => s' = .abort
    | .nop => s' = .nop
    | .return => s' = .return
    | .break n => s' = .break n
    | .continue n => s' = .continue n
    | .free p => s' = .free p
    | .assign p rv => ∃ rv', s' = .assign p rv' ∧
        rv.subst eraseLifetimes = rv'.subst eraseLifetimes
    | .call p f αs ts ops => ∃ βs ts' ops', s' = .call p f βs ts' ops' ∧
        αs.length = βs.length ∧
        ts.map (BC.Value.subst eraseLifetimes) = ts'.map (BC.Value.subst eraseLifetimes) ∧
        ops.map (BC.Operand.subst eraseLifetimes) = ops'.map (BC.Operand.subst eraseLifetimes)
    | .loop b => ∃ b', s' = .loop b' ∧ BC.Block.subst eraseLifetimes b = BC.Block.subst eraseLifetimes b'
    | .match p branches => ∃ branches', s' = .match p branches' ∧
        BC.Statement.substCtorBranches eraseLifetimes branches =
          BC.Statement.substCtorBranches eraseLifetimes branches'
    | .switch p branches fallback => ∃ p' branches' fallback',
        s' = .switch p' branches' fallback' ∧
        p = p' ∧
        BC.Statement.substLitBranches eraseLifetimes branches =
          BC.Statement.substLitBranches eraseLifetimes branches' ∧
        BC.Statement.substFallback eraseLifetimes fallback =
          BC.Statement.substFallback eraseLifetimes fallback'
    | .callPtr p op ops => ∃ op' ops', s' = .callPtr p op' ops' ∧
        op.subst eraseLifetimes = op'.subst eraseLifetimes ∧
        ops.map (BC.Operand.subst eraseLifetimes) = ops'.map (BC.Operand.subst eraseLifetimes) := by
  cases s with
  | abort =>
      cases s' with
      | abort => rfl
      | nop | «return» | «break» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | nop =>
      cases s' with
      | nop => rfl
      | abort | «return» | «break» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | «return» =>
      cases s' with
      | «return» => rfl
      | abort | nop | «break» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | «break» n =>
      cases s' with
      | «break» m =>
          simp only [BC.Statement.subst, BC.Statement.break.injEq] at h
          subst m
          rfl
      | abort | nop | «return» | «continue» | free | assign | call | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | «continue» n =>
      cases s' with
      | «continue» m =>
          simp only [BC.Statement.subst, BC.Statement.continue.injEq] at h
          subst m
          rfl
      | abort | nop | «return» | «break» | free | assign | call | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | free p =>
      cases s' with
      | free q =>
          simp only [BC.Statement.subst, BC.Statement.free.injEq] at h
          subst q
          rfl
      | abort | nop | «return» | «break» | «continue» | assign | call | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | assign p rv =>
      cases s' with
      | assign q rv' =>
          simp only [BC.Statement.subst, BC.Statement.assign.injEq] at h
          obtain ⟨rfl, hrv⟩ := h
          exact ⟨rv', rfl, hrv⟩
      | abort | nop | «return» | «break» | «continue» | free | call | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | call p f αs ts ops =>
      cases s' with
      | call q g βs ts' ops' =>
          simp only [BC.Statement.subst, BC.Statement.call.injEq] at h
          obtain ⟨rfl, rfl, hα, ht, hops⟩ := h
          exact ⟨βs, ts', ops', rfl,
            by simpa only [List.length_map] using congrArg List.length hα, ht, hops⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | loop | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | loop b =>
      cases s' with
      | loop b' =>
          simp only [BC.Statement.subst, BC.Statement.loop.injEq] at h
          exact ⟨b', rfl, h⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | call | «match» | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | «match» p branches =>
      cases s' with
      | «match» q branches' =>
          simp only [BC.Statement.subst, BC.Statement.match.injEq] at h
          obtain ⟨rfl, hb⟩ := h
          exact ⟨branches', rfl, hb⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | call | loop | switch | callPtr =>
          simp [BC.Statement.subst] at h
  | switch p branches fallback =>
      cases s' with
      | switch p' branches' fallback' =>
          simp only [BC.Statement.subst, BC.Statement.switch.injEq] at h
          exact ⟨p', branches', fallback', rfl, h⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | call | loop | «match» | callPtr =>
          simp [BC.Statement.subst] at h
  | callPtr p op ops =>
      cases s' with
      | callPtr q op' ops' =>
          simp only [BC.Statement.subst, BC.Statement.callPtr.injEq] at h
          obtain ⟨rfl, hop, hops⟩ := h
          exact ⟨op', ops', rfl, hop, hops⟩
      | abort | nop | «return» | «break» | «continue» | free | assign | call | loop | «match»
      | switch => simp [BC.Statement.subst] at h

end BorrowCheck.LLBCA.Program

end
