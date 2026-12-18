module

public import BorrowCheck.BL.Spec.FnBridge
public import BorrowCheck.BL.Spec.FnCodes
public import BorrowCheck.BL.Spec.Adts
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.BC.Proofs.LftMapTransport

@[expose] public section

set_option linter.unusedSectionVars false

/-! Lemma S: two conditional-free well-formed readings of one pointer code (annotation contents dropped) and one
    shape are layout-equivalent. -/

namespace BorrowCheck.BC

section Reading
variable {d : SymbolicId → Literal.Ty → Literal.Val}

theorem Ty.nodes_resolveIte_le (τ : Ty) : (τ.resolveIte d).nodes ≤ τ.nodes := by
  apply Ty.rec (motive_1 := fun τ => (τ.resolveIte d).nodes ≤ τ.nodes)
    (motive_2 := fun τs => Tys.nodes (τs.map (Ty.resolveIte d)) ≤ Tys.nodes τs)
    (motive_3 := fun V => Variants.nodes (V.map (Option.map (List.map (Ty.resolveIte d)))) ≤ Variants.nodes V)
    (motive_4 := fun υs? => OptTys.nodes (υs?.map (List.map (Ty.resolveIte d))) ≤ OptTys.nodes υs?) (t := τ)
  case variants =>
    intro _ _ _ _ ihV
    rw [Ty.resolveIte_variants]
    simp only [Ty.nodes]
    omega
  all_goals first
    | (intros; simp only [Ty.resolveIte, Ty.nodes, Tys.nodes, Variants.nodes, OptTys.nodes, List.map,
        Option.map_none, Option.map_some]; omega)
    | (intros; simp only [Ty.resolveIte]; split <;> simp only [Ty.nodes] <;> omega)

private theorem variants_nodes_le_of_mem {υs : List Ty} :
    ∀ {V : List (Option (List Ty))}, some υs ∈ V → Tys.nodes υs ≤ Variants.nodes V
  | [], h => by simp at h
  | υs? :: V, h => by
      simp only [Variants.nodes]
      rcases List.mem_cons.mp h with rfl | hm
      · simp only [OptTys.nodes]; omega
      · have := variants_nodes_le_of_mem hm; omega

theorem Ty.resolveIte_ite_ne {s : SymbolicId} {a b : Ty} :
    (Ty.ifThenElse s a b).resolveIte d ≠ .ifThenElse s a b := by
  intro h
  have e := congrArg Ty.nodes h
  have ha := Ty.nodes_resolveIte_le (d := d) a
  have hb := Ty.nodes_resolveIte_le (d := d) b
  simp only [Ty.resolveIte] at e
  split at e <;> simp only [Ty.nodes] at e <;> omega

theorem List.getElem_eq_of_map_eq {α β : Type*} {f : α → β} {l l' : List α} (h : l.map f = l'.map f)
    (i : Nat) (hi : i < l.length) (hi' : i < l'.length) : f l[i] = f l'[i] := by
  have := congrArg (·[i]?) h
  simpa [hi, hi'] using this

theorem List.getElem_fix_of_map_eq {α : Type*} {f : α → α} {l : List α} (h : l.map f = l)
    (i : Nat) (hi : i < l.length) : f l[i] = l[i] := by
  have := congrArg (·[i]?) h
  simpa [hi] using this

/-- **Lemma S** (code and shape): two conditional-free well-formed types with one code (annotation contents dropped)
    and one shape are layout-equivalent. -/
theorem Ty.layoutEquivalent_of_code {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (N : Nat) (X Y : Ty), X.nodes < N → X.WellFormed D Δ → Y.WellFormed D Δ → X.resolveIte d = X →
      Y.resolveIte d = Y → X.resolve d = Y.resolve d → X.shape = Y.shape → Ty.LayoutEquivalent D X Y
  | 0, _, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, X, Y, hN, hX, hY, hiX, hiY, hr, hs => by
    have IH := Ty.layoutEquivalent_of_code hD (Δ := Δ) N
    have hYi : ∀ s a b, Y ≠ .ifThenElse s a b := fun s a b e => by subst e; exact Ty.resolveIte_ite_ne hiY
    cases X with
    | ifThenElse s a b => exact absurd hiX Ty.resolveIte_ite_ne
    | lit l =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · cases hr; exact .refl rfl
      · exact absurd rfl (hYi _ _ _)
    | var a =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · cases hr; exact .refl rfl
      · exact absurd rfl (hYi _ _ _)
    | symbolic s l =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · cases hr; exact .refl rfl
      · exact absurd rfl (hYi _ _ _)
    | bot a =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i b
        simp only [Ty.shape] at hs
        exact .bot rfl rfl (Compat.ofShape (Ty.WellFormed.bot_iff.1 hX) (Ty.WellFormed.bot_iff.1 hY) hs)
      · exact absurd rfl (hYi _ _ _)
    | box a =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i b
        simp only [Ty.box.injEq] at hr
        simp only [Ty.shape, Shape.box.injEq] at hs
        simp only [Ty.resolveIte, Ty.box.injEq] at hiX hiY
        have hn : a.nodes < N := by simp only [Ty.nodes] at hN; omega
        exact .box rfl rfl (IH a b hn (Ty.WellFormed.box_iff.1 hX) (Ty.WellFormed.box_iff.1 hY) hiX hiY hr hs)
      · exact absurd rfl (hYi _ _ _)
    | shrBorrow α a =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i β b
        obtain ⟨rfl, hr₁⟩ := Ty.shrBorrow.inj hr
        simp only [Ty.shape, Shape.shrBorrow.injEq] at hs
        simp only [Ty.resolveIte, Ty.shrBorrow.injEq, true_and] at hiX hiY
        have hn : a.nodes < N := by simp only [Ty.nodes] at hN; omega
        exact .shrBorrow rfl rfl
          (IH a b hn (Ty.WellFormed.shrBorrow_iff.1 hX).1 (Ty.WellFormed.shrBorrow_iff.1 hY).1 hiX hiY hr₁ hs)
      · exact absurd rfl (hYi _ _ _)
    | mutLoan α a =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i β b
        obtain ⟨rfl, hr₁⟩ := Ty.mutLoan.inj hr
        simp only [Ty.shape] at hs
        simp only [Ty.resolveIte, Ty.mutLoan.injEq, true_and] at hiX hiY
        have hn : a.nodes < N := by simp only [Ty.nodes] at hN; omega
        exact .mutLoan rfl rfl
          (IH a b hn (Ty.WellFormed.mutLoan_iff.1 hX).1 (Ty.WellFormed.mutLoan_iff.1 hY).1 hiX hiY hr₁ hs)
      · exact absurd rfl (hYi _ _ _)
    | shrLoan α a =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i β b
        obtain ⟨rfl, hr₁⟩ := Ty.shrLoan.inj hr
        simp only [Ty.shape] at hs
        simp only [Ty.resolveIte, Ty.shrLoan.injEq, true_and] at hiX hiY
        have hn : a.nodes < N := by simp only [Ty.nodes] at hN; omega
        exact .shrLoan rfl rfl
          (IH a b hn (Ty.WellFormed.shrLoan_iff.1 hX).1 (Ty.WellFormed.shrLoan_iff.1 hY).1 hiX hiY hr₁ hs)
      · exact absurd rfl (hYi _ _ _)
    | mutBorrow α p c =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i β p' c'
        obtain ⟨rfl, hp, hc⟩ := Ty.mutBorrow.inj hr
        simp only [Ty.shape, Shape.mutBorrow.injEq] at hs
        simp only [Ty.resolveIte, Ty.mutBorrow.injEq, true_and] at hiX hiY
        have hX' := Ty.WellFormed.mutBorrow_iff.1 hX
        have hY' := Ty.WellFormed.mutBorrow_iff.1 hY
        have hn₁ : p.nodes < N := by simp only [Ty.nodes] at hN; omega
        have hn₂ : c.nodes < N := by simp only [Ty.nodes] at hN; omega
        exact .mutBorrow rfl rfl (IH p p' hn₁ hX'.2.1 hY'.2.1 hiX.1 hiY.1 hp hs.1)
          (IH c c' hn₂ hX'.2.2.1 hY'.2.2.1 hiX.2 hiY.2 hc hs.2)
      · exact absurd rfl (hYi _ _ _)
    | resBorrow α p β f =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i α' p' β' f'
        obtain ⟨rfl, hp, rfl, hf⟩ := Ty.resBorrow.inj hr
        simp only [Ty.shape, Shape.mutBorrow.injEq] at hs
        simp only [Ty.resolveIte, Ty.resBorrow.injEq, true_and] at hiX hiY
        have hX' := Ty.WellFormed.resBorrow_iff.1 hX
        have hY' := Ty.WellFormed.resBorrow_iff.1 hY
        have hn₁ : p.nodes < N := by simp only [Ty.nodes] at hN; omega
        have hn₂ : f.nodes < N := by simp only [Ty.nodes] at hN; omega
        exact .resBorrow rfl rfl (IH p p' hn₁ hX'.2.1 hY'.2.1 hiX.1 hiY.1 hp hs.2)
          (IH f f' hn₂ hX'.2.2.1 hY'.2.2.1 hiX.2 hiY.2 hf hs.1)
      · exact absurd rfl (hYi _ _ _)
    | resLoan α p c β f =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i α' p' c' β' f'
        obtain ⟨rfl, hp, hc, rfl, hf⟩ := Ty.resLoan.inj hr
        simp only [Ty.shape] at hs
        simp only [Ty.resolveIte, Ty.resLoan.injEq, true_and] at hiX hiY
        have hX' := Ty.WellFormed.resLoan_iff.1 hX
        have hY' := Ty.WellFormed.resLoan_iff.1 hY
        have hsp : p.shape = p'.shape := hX'.1.toShape.trans (hs.trans hY'.1.toShape.symm)
        have hsf : f.shape = f'.shape :=
          hX'.2.1.toShape.symm.trans (hsp.trans hY'.2.1.toShape)
        have hn₁ : p.nodes < N := by simp only [Ty.nodes] at hN; omega
        have hn₂ : c.nodes < N := by simp only [Ty.nodes] at hN; omega
        have hn₃ : f.nodes < N := by simp only [Ty.nodes] at hN; omega
        exact .resLoan rfl rfl (IH p p' hn₁ hX'.2.2.1 hY'.2.2.1 hiX.1 hiY.1 hp hsp)
          (IH c c' hn₂ hX'.2.2.2.1 hY'.2.2.2.1 hiX.2.1 hiY.2.1 hc hs)
          (IH f f' hn₃ hX'.2.2.2.2.1 hY'.2.2.2.2.1 hiX.2.2 hiY.2.2 hf hsf)
      · exact absurd rfl (hYi _ _ _)
    | tuple xs =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i ys
        simp only [Ty.tuple.injEq] at hr
        simp only [Ty.shape, Shape.tuple.injEq] at hs
        simp only [Ty.resolveIte, Ty.tuple.injEq] at hiX hiY
        have hlen : xs.length = ys.length := by simpa using congrArg List.length hr
        refine .tuple rfl rfl hlen fun i hi => ?_
        have hi' : i < ys.length := hlen ▸ hi
        have hn : xs[i].nodes < N := by
          have := Tys.nodes_getElem_le xs i hi; simp only [Ty.nodes] at hN; omega
        exact IH _ _ hn (Ty.WellFormed.tuple_iff.1 hX _ (List.getElem_mem hi))
          (Ty.WellFormed.tuple_iff.1 hY _ (List.getElem_mem hi')) (List.getElem_fix_of_map_eq hiX i hi)
          (List.getElem_fix_of_map_eq hiY i hi') (List.getElem_eq_of_map_eq hr i hi hi')
          (List.getElem_eq_of_map_eq hs i hi hi')
      · exact absurd rfl (hYi _ _ _)
    | adt T αs xs =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i T' αs' ys
        obtain ⟨rfl, rfl, hr₁⟩ := Ty.adt.inj hr
        simp only [Ty.shape, Shape.adt.injEq, true_and] at hs
        simp only [Ty.resolveIte, Ty.adt.injEq, true_and] at hiX hiY
        obtain ⟨⟨T_d, hd, -⟩, hwx⟩ := Ty.WellFormed.adt_iff.1 hX
        obtain ⟨-, hwy⟩ := Ty.WellFormed.adt_iff.1 hY
        have hlen : xs.length = ys.length := by simpa using congrArg List.length hr₁
        refine .adt rfl rfl hd hlen fun i hi => ?_
        have hi' : i < ys.length := hlen ▸ hi
        have hn : xs[i].nodes < N := by
          have := Tys.nodes_getElem_le xs i hi; simp only [Ty.nodes] at hN; omega
        exact IH _ _ hn (hwx.1 _ (List.getElem_mem hi)) (hwy.1 _ (List.getElem_mem hi'))
          (List.getElem_fix_of_map_eq hiX i hi) (List.getElem_fix_of_map_eq hiY i hi')
          (List.getElem_eq_of_map_eq hr₁ i hi hi') (List.getElem_eq_of_map_eq hs i hi hi')
      · exact absurd rfl (hYi _ _ _)
    | cons T n ts vs =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i T' n' us ws
        obtain ⟨rfl, rfl, -, hr₁⟩ := Ty.cons.inj hr
        simp only [Ty.shape, Shape.adt.injEq, true_and] at hs
        simp only [Ty.resolveIte, Ty.cons.injEq, true_and] at hiX hiY
        obtain ⟨hwt, ⟨T_d, hd, -, -, hlx, hcx⟩, hwv⟩ := Ty.WellFormed.cons_iff.1 hX
        obtain ⟨hwu, ⟨T_d', hd', -, -, hly, hcy⟩, hww⟩ := Ty.WellFormed.cons_iff.1 hY
        obtain rfl := hd.unique hd'
        have hlt : ts.length = us.length := by simpa using congrArg List.length hs
        have hlen : vs.length = ws.length := by simpa using congrArg List.length hr₁
        have hF := TypeDecl.fieldTypes_shape_congr T_d n (αs := List.replicate T_d.lifetimes.length none)
          (αs' := List.replicate T_d.lifetimes.length none) hs
        refine .cons rfl rfl hlt (fun i hi => ?_) hlen fun i hi => ?_
        · have hi' : i < us.length := hlt ▸ hi
          exact Compat.ofShape (hwt _ (List.getElem_mem hi)) (hwu _ (List.getElem_mem hi'))
            (List.getElem_eq_of_map_eq hs i hi hi')
        · have hi' : i < ws.length := hlen ▸ hi
          have hk : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length := hlx ▸ hi
          have hk' : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) us).length := hly ▸ hi'
          have hsh : vs[i].shape = ws[i].shape :=
            (hcx i hk hi).toShape.symm.trans ((List.getElem_eq_of_map_eq hF i hk hk').trans (hcy i hk' hi').toShape)
          have hn : vs[i].nodes < N := by
            have := Tys.nodes_getElem_le vs i hi; simp only [Ty.nodes] at hN; omega
          exact IH _ _ hn (hwv _ (List.getElem_mem hi)) (hww _ (List.getElem_mem hi'))
            (List.getElem_fix_of_map_eq hiX i hi) (List.getElem_fix_of_map_eq hiY i hi')
            (List.getElem_eq_of_map_eq hr₁ i hi hi') hsh
      · exact absurd rfl (hYi _ _ _)
    | fnPtr m C xs x =>
      cases Y <;> simp only [Ty.resolve, reduceCtorEq] at hr
      · rename_i m' C' ys y
        obtain ⟨rfl, rfl, hrs, hr₁⟩ := Ty.fnPtr.inj hr
        simp only [Ty.shape, Shape.fnPtr.injEq] at hs
        simp only [Ty.resolveIte, Ty.fnPtr.injEq, true_and] at hiX hiY
        have hlen : xs.length = ys.length := by simpa using congrArg List.length hrs
        refine .fnPtr rfl rfl hlen (fun βs hβ i hi => ?_) fun βs hβ => ?_
        · have hi' : i < ys.length := hlen ▸ hi
          have hn : xs[i].nodes < N := by
            have := Tys.nodes_getElem_le xs i hi; simp only [Ty.nodes] at hN; omega
          refine IH _ _ (by rw [Ty.nodes_openBody]; exact hn)
            ((Ty.WellFormed.fnPtr_at hD hX hβ).2.1 _ (List.getElem_mem hi))
            ((Ty.WellFormed.fnPtr_at hD hY hβ).2.1 _ (List.getElem_mem hi')) ?_ ?_ ?_ ?_
          · rw [Ty.resolveIte_open, List.getElem_fix_of_map_eq hiX.1 i hi]
          · rw [Ty.resolveIte_open, List.getElem_fix_of_map_eq hiY.1 i hi']
          · rw [Ty.resolve_open, Ty.resolve_open, List.getElem_eq_of_map_eq hrs i hi hi']
          · rw [Ty.shape_openBody, Ty.shape_openBody]; exact List.getElem_eq_of_map_eq hs.1 i hi hi'
        · have hn : x.nodes < N := by simp only [Ty.nodes] at hN; omega
          refine IH _ _ (by rw [Ty.nodes_openBody]; exact hn) (Ty.WellFormed.fnPtr_at hD hX hβ).2.2
            (Ty.WellFormed.fnPtr_at hD hY hβ).2.2 ?_ ?_ ?_ ?_
          · rw [Ty.resolveIte_open, hiX.2]
          · rw [Ty.resolveIte_open, hiY.2]
          · rw [Ty.resolve_open, Ty.resolve_open, hr₁]
          · rw [Ty.shape_openBody, Ty.shape_openBody]; exact hs.2
      · exact absurd rfl (hYi _ _ _)
    | variants T ts V =>
      cases Y with
      | variants T' us W =>
          rw [Ty.resolve_variants, Ty.resolve_variants] at hr
          obtain ⟨rfl, -, hrV⟩ := Ty.variants.inj hr
          simp only [Ty.shape, Shape.adt.injEq, true_and] at hs
          rw [Ty.resolveIte_variants] at hiX hiY
          simp only [Ty.variants.injEq, true_and] at hiX hiY
          cases hX with
          | @variants _ _ _ _ T_d _ hvX hwt hd _ _ hσX hlx hcx hwv =>
            cases hvX; subst hσX
            cases hY with
            | @variants _ _ _ _ T_d' _ hvY hwu hd' _ _ hσY hly hcy hww =>
              cases hvY; subst hσY
              obtain rfl := hd.unique hd'
              have hlt : ts.length = us.length := by simpa using congrArg List.length hs
              have hVlen : V.length = W.length := by simpa using congrArg List.length hrV
              have hlu : ∀ n, (Variants.lookup V n).map (List.map (Ty.resolve d)) =
                  (Variants.lookup W n).map (List.map (Ty.resolve d)) := fun n => by
                simpa only [Variants.lookup_map_optMap] using congrArg (fun Z => Variants.lookup Z n) hrV
              have hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup W n = none := fun n => by
                have := hlu n
                constructor
                · intro h; rw [h, Option.map_none] at this; exact Option.map_eq_none_iff.mp this.symm
                · intro h; rw [h, Option.map_none] at this; exact Option.map_eq_none_iff.mp this
              have hrmap : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup W n = some υs' →
                  υs.map (Ty.resolve d) = υs'.map (Ty.resolve d) := fun n υs υs' hVn hWn => by
                have := hlu n; rw [hVn, hWn, Option.map_some, Option.map_some, Option.some.injEq] at this
                exact this
              have hF := fun n => TypeDecl.fieldTypes_shape_congr T_d n (αs := T_d.emptyLftArgs)
                (αs' := T_d.emptyLftArgs) hs
              refine .variants rfl rfl hlt (fun i hi => ?_) hVlen hnone
                (fun n υs υs' hVn hWn => by simpa using congrArg List.length (hrmap n υs υs' hVn hWn))
                (fun n υs υs' hVn hWn k hk hk' => ?_)
              · have hi' : i < us.length := hlt ▸ hi
                exact Compat.ofShape (hwt i hi) (hwu i hi') (List.getElem_eq_of_map_eq hs i hi hi')
              · have hfixX : υs.map (Ty.resolveIte d) = υs := by
                  have := congrArg (fun Z => Variants.lookup Z n) hiX
                  rw [Variants.lookup_map_optMap, hVn, Option.map_some, Option.some.injEq] at this
                  exact this
                have hfixY : υs'.map (Ty.resolveIte d) = υs' := by
                  have := congrArg (fun Z => Variants.lookup Z n) hiY
                  rw [Variants.lookup_map_optMap, hWn, Option.map_some, Option.some.injEq] at this
                  exact this
                have hkf : k < (T_d.ctor n).fields.length := (hlx n υs hVn).symm ▸ hk
                have hkf₁ : k < (T_d.fieldTypes n T_d.emptyLftArgs ts).length := by
                  simpa [TypeDecl.fieldTypes, Constructor.types] using hkf
                have hkf₂ : k < (T_d.fieldTypes n T_d.emptyLftArgs us).length := by
                  simpa [TypeDecl.fieldTypes, Constructor.types] using hkf
                have hshF := List.getElem_eq_of_map_eq (hF n) k hkf₁ hkf₂
                simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hshF
                have hsh : υs[k].shape = υs'[k].shape :=
                  (hcx n υs hVn k hk hkf).toShape.symm.trans (hshF.trans (hcy n υs' hWn k hk' hkf).toShape)
                have hn : υs[k].nodes < N := by
                  have h1 := Tys.nodes_getElem_le υs k hk
                  have h2 := variants_nodes_le_of_mem (Variants.lookup_mem hVn)
                  simp only [Ty.nodes] at hN; omega
                exact IH _ _ hn (hwv n υs hVn k hk) (hww n υs' hWn k hk')
                  (List.getElem_fix_of_map_eq hfixX k hk) (List.getElem_fix_of_map_eq hfixY k hk')
                  (List.getElem_eq_of_map_eq (hrmap n υs υs' hVn hWn) k hk hk') hsh
            | _ => cases ‹_›
          | _ => cases ‹_›
      | ifThenElse _ _ _ => exact absurd rfl (hYi _ _ _)
      | _ => simp only [Ty.resolve, reduceCtorEq] at hr

theorem Ty.resolveIte_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).resolveIte d = (τ.resolveIte d).mapOptLifetimes g := by
  apply Ty.induct
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂; simp only [Ty.mapOptLifetimes, Ty.resolveIte, ih₁, ih₂]; split <;> rfl
  case tuple =>
    intro τs ih; simp only [Ty.mapOptLifetimes, Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left ih
  case adt =>
    intro _ _ τs ih; simp only [Ty.mapOptLifetimes, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left ih
  case cons =>
    intro _ _ τs υs _ ih₂; simp only [Ty.mapOptLifetimes, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.mapOptLifetimes, Ty.resolveIte, List.map_map, ih]; congr 1
    exact List.map_congr_left ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.mapOptLifetimes_variants, Ty.resolveIte_variants, Ty.resolveIte_variants,
      Ty.mapOptLifetimes_variants, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)
  all_goals intros; simp_all [Ty.mapOptLifetimes, Ty.resolveIte]

/-- A resolved type has no annotation content. -/
theorem Ty.eraseAnn_resolve : ∀ τ : Ty, (τ.resolve d).eraseAnn = τ.resolve d := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp only [Ty.resolve]; split <;> assumption
  case bot => intros; simp [Ty.resolve, Ty.eraseAnn, Ty.skel, Ty.mapOptLifetimes]
  case tuple =>
    intro τs ih; simp only [Ty.resolve, Ty.eraseAnn, List.map_map]; congr 1; exact List.map_congr_left ih
  case adt =>
    intro _ _ τs ih; simp only [Ty.resolve, Ty.eraseAnn, List.map_map]; congr 1; exact List.map_congr_left ih
  case cons =>
    intro _ _ τs υs _ ih₂; simp only [Ty.resolve, Ty.eraseAnn, List.map_map, List.map_nil]; congr 1
    exact List.map_congr_left ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.resolve, Ty.eraseAnn, List.map_map, ih]; congr 1
    exact List.map_congr_left ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.resolve_variants, Ty.eraseAnn_variants, List.map_nil, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)
  all_goals intros; simp_all [Ty.resolve, Ty.eraseAnn]

/-- Resolving a conditional-free type keeps its slots. -/
theorem Ty.slots_resolve_resolveIte (d' : SymbolicId → Literal.Ty → Literal.Val) :
    ∀ τ : Ty, ((τ.resolveIte d).resolve d').slots = (τ.resolveIte d).slots := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp only [Ty.resolveIte]; split <;> assumption
  case tuple =>
    intro τs ih; simp only [Ty.resolveIte, Ty.resolve, Ty.slots, Tys.slots_eq, List.map_map, List.flatMap_map]
    exact List.flatMap_congr ih
  case adt =>
    intro _ _ τs ih; simp only [Ty.resolveIte, Ty.resolve, Ty.slots, Tys.slots_eq, List.map_map, List.flatMap_map]
    congr 1; exact List.flatMap_congr ih
  case cons =>
    intro _ _ τs υs _ ih₂
    simp only [Ty.resolveIte, Ty.resolve, Ty.slots, Tys.slots_eq, List.map_map, List.flatMap_map]
    exact List.flatMap_congr ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih
    simp only [Ty.resolveIte, Ty.resolve, Ty.slots, Tys.slots_eq, List.map_map, List.flatMap_map, ih]
    congr 2; exact List.flatMap_congr ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.resolveIte_variants, Ty.resolve_variants, Variants.map_optMap_map]
    simp only [Ty.slots, Variants.slots_eq, List.flatMap_map]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.map_some, Option.getD_some, List.flatMap_map]
        exact List.flatMap_congr (ihV υs hmem)
  all_goals intros; simp_all [Ty.resolveIte, Ty.resolve, Ty.slots]

/-- **Lemma S** (readings): two conditional-free well-formed readings with one code, one shape and slots equal
    under the namings are, renamed, layout-equivalent. -/
theorem Ty.layoutEquivalent_of_reading {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {c₁ c₂ : Option Lifetime → Option Lifetime} {X Y : Ty} (hX : X.WellFormed D Δ) (hY : Y.WellFormed D Δ)
    (hiX : X.resolveIte d = X) (hiY : Y.resolveIte d = Y) (hk : (X.resolve d).skel = (Y.resolve d).skel)
    (hs : X.shape = Y.shape) (hsl : X.slots.map c₁ = Y.slots.map c₂) :
    Ty.LayoutEquivalent D (X.mapOptLifetimes c₁) (Y.mapOptLifetimes c₂) := by
  have slX : (X.resolve d).slots = X.slots := by
    have := Ty.slots_resolve_resolveIte (d := d) d X; rwa [hiX] at this
  have slY : (Y.resolve d).slots = Y.slots := by
    have := Ty.slots_resolve_resolveIte (d := d) d Y; rwa [hiY] at this
  have ha := Ty.annEq_of_reading (c₁ := c₁) (c₂ := c₂) hk (by rw [slX, slY]; exact hsl)
  unfold Ty.AnnEq at ha
  rw [← Ty.resolve_mapOptLifetimes, ← Ty.resolve_mapOptLifetimes, Ty.eraseAnn_resolve, Ty.eraseAnn_resolve] at ha
  refine Ty.layoutEquivalent_of_code hD _ _ _ (Nat.lt_succ_self _) (Ty.wellFormed_mapOptLifetimes hD c₁ hX)
    (Ty.wellFormed_mapOptLifetimes hD c₂ hY) ?_ ?_ ha ?_
  · rw [Ty.resolveIte_mapOptLifetimes, hiX]
  · rw [Ty.resolveIte_mapOptLifetimes, hiY]
  · rw [Ty.shape_mapOptLifetimes, Ty.shape_mapOptLifetimes, hs]

/-- A conditional-free type with the code of a pointer type is a pointer type. -/
theorem Ty.fnPtr_of_code {X : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ₀ : Ty}
    (hi : X.resolveIte d = X) (h : (X.resolve d).skel = ((Ty.fnPtr n C τs τ₀).resolve d).skel) :
    ∃ n C τs τ₀, X = .fnPtr n C τs τ₀ := by
  cases X with
  | fnPtr => exact ⟨_, _, _, _, rfl⟩
  | ifThenElse => exact absurd hi Ty.resolveIte_ite_ne
  | _ => simp [Ty.resolve, Ty.skel, Ty.mapOptLifetimes] at h

theorem Ty.ReadsCode.mapOpt {τ sk : Ty} {sh : Shape} (h : τ.ReadsCode sk sh) (g : Option Lifetime → Option Lifetime) :
    (τ.mapOptLifetimes g).ReadsCode sk sh :=
  ⟨by rw [Ty.resolveIte_mapOptLifetimes, h.1], by rw [Ty.resolve_mapOptLifetimes, Ty.skel_mapOptLifetimes, h.2.1],
    by rw [Ty.shape_mapOptLifetimes, h.2.2]⟩

end Reading

end BorrowCheck.BC
