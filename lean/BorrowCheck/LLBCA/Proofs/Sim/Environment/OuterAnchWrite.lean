module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

/-!
# `outer_anchor`: writes that add no configuration (round m154D)

The per-root form of `outer_anchor` (`Value.AnchStored_m151D`) across one write of a node `nt` at a
path `W` of a root, when `nt` adds no configuration: it is not an activated reserved loan, a fake
loan or a mutable borrow, every set accepts it as the direct child of an anchor, and its only
visible child, if any, is the overwritten node below `.loan` (`Value.AnchStored_m151D.write_noCfg_m154D`).
Every configuration of the target then reads back to one of the source with the same anchor
header, the same direct child kind and the same mutable borrow at the end; a structural path never
crosses `nt` (a `.loan` edge is not structural).

Instances:
* Reorg-Pin: a mutable borrow becomes a pinned one (`Value.AnchStored_m151D.pin_m154D`);
* the hidden shared-loan wrapper of `shrBorrowBorrow` / `shrBorrowLoan`, written at any position
  (`Value.AnchStored_m151D.shrWrap_m154D`), including on the visible path of an anchor (the
  anchor's path back in the source drops the `.loan`), at the anchor itself, at its direct child,
  or inside its given-back value;
* a leaf node with no visible child, e.g. the shared borrow of a checked view refinement
  (`Value.AnchStored_m151D.write_leaf_m154D`).
The generic lemmas of round m149A (`Value.AnchOK_m149A.write_same` / `write_new`) sit downstream
of the producers and read part (C2), which the stored form does not have; the proof here is the
same case split, on the stored form directly.
-/

namespace BorrowCheck.LLBCA

/-- A write through an activated reserved loan keeps its header and writes its content (copy of
    `Write.cons_inv_arl_m149A`, which sits downstream). -/
theorem Write.cons_inv_arl_m154D {old nv : Value} {e : PathElem} {S : PathElems}
    {a β : Option Lifetime} {τ_p₁ τ_c₁ τ_f : BC.Ty} {c' : Value}
    (h : Write old (e :: S) nv (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c')) :
    ∃ c, old = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c ∧ Write c S nv c' ∧ e = .loan := by
  cases h with
  | activatedResLoan hv hP hout hinner =>
      injection hP with he hS
      subst he hS hv
      injection hout with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact ⟨_, rfl, hinner, rfl⟩
  | _ => simp_all

/-- A write through a fake mutable loan keeps the loan and writes its content (copy of
    `Write.cons_inv_fakeMutLoan_m146D`, which sits downstream). -/
theorem Write.cons_inv_fakeMutLoan_m154D {old nv : Value} {e : PathElem} {S : PathElems}
    {γ : Option Lifetime} {c' : Value} (h : Write old (e :: S) nv (.fakeMutLoan γ c')) :
    ∃ c, old = .fakeMutLoan γ c ∧ Write c S nv c' ∧ e = .loan := by
  cases h with
  | fakeMutLoan hv hP hout hinner =>
      injection hP with he hS
      subst he hS hv
      injection hout with h1 h2
      subst h1 h2
      exact ⟨_, rfl, hinner, rfl⟩
  | _ => simp_all

/-- A write strictly below a node keeps whether it is an acceptable direct child (copy of
    `Write.directOK_of_cons_m149A`, which sits downstream). -/
theorem Write.anchChildOk_of_cons_m154D {old new r : Value} {e : PathElem} {S : PathElems}
    (hw : Write old (e :: S) new r) (P : Lifetime → Prop) (h : old.AnchChildOk_m148I P) :
    r.AnchChildOk_m148I P := by
  cases hw with
  | base hP => cases hP
  | var hv _ hout | derefBox hv _ hout | derefMutBorrow hv _ hout | cyclicMutBorrow hv _ hout
  | pinnedMutBorrow hv _ hout | virtualMutLoan hv _ hout | fakeMutLoan hv _ hout
  | bot hv _ hout | deadMutBorrow hv _ hout | deadShrBorrow hv _ hout
  | shrLoan hv _ hout | activatedResBorrow hv _ hout | resLoan hv _ hout
  | activatedResLoan hv _ hout | cyclicResLoan hv _ hout | ifThenElse hv _ hout =>
      subst hv hout
      exact h
  | fieldTuple hv _ _ hout | fieldAdt hv _ _ hout =>
      subst hv hout
      exact h

/-- **An anchor of the target of a write that adds no visible path, read back.** Either the anchor
    is one of the source, at a path of the source, with the same content, or the write is inside
    its content. -/
theorem Value.anchor_back_noCfg_m154D {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} (hvis' : out.VisibleAlong Q)
    (hrQ : Read out Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    ∃ Q₀ c₀, root.VisibleAlong Q₀ ∧ Read root Q₀ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) ∧
      (c₀ = c ∨ ∃ Z, W = Q₀ ++ .loan :: Z ∧ Write c₀ Z nt c) := by
  rcases hw.read_cases hrQ with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hnS⟩ | ⟨S, hWS, hSne, old', hold', hwo⟩
  · exact ⟨Q, c, (hw.visibleAlong_iff Q fun e S he => hdisj.1 ⟨e :: S, he.symm⟩).mp hvis',
      hr₀, .inl rfl⟩
  · cases S with
    | nil => exact absurd (Read.det (.base rfl rfl) hnS) (harl a τ_p₁ τ_c₁ β τ_f c)
    | cons e T =>
        obtain ⟨hvW, hvS⟩ := (Read.visibleAlong_append hw.readback (e :: T)).mp hvis'
        obtain ⟨c', hc', hcv⟩ := Value.visibleAlong_cons.mp hvS
        obtain ⟨he, hco⟩ := hvis e c' hc'
        obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hnS
        have hdc : d = c' :=
          Option.some.inj (hd.symm.trans (Value.childAt_of_visibleChildAt hc'))
        rw [hdc, hco] at hdT
        rw [hco] at hcv
        have hvW₀ : root.VisibleAlong W := (hw.visibleAlong_iff W fun e' S' h' => by
          have := congrArg List.length h'
          simp at this).mp hvW
        exact ⟨W ++ T, c, (Read.visibleAlong_append hr T).mpr ⟨hvW₀, hcv⟩, hr.append hdT,
          .inl rfl⟩
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwo
        refine ⟨Q, c₀, (hw.visibleAlong_iff Q fun e' S' h' => ?_).mp hvis', hold',
          .inr ⟨S, hWS, hwc⟩⟩
        have := congrArg List.length h'
        rw [hWS] at this
        simp at this

/-- **A write that adds no configuration keeps the per-root form of `outer_anchor`.** -/
theorem Value.AnchStored_m151D.write_noCfg_m154D {G : Finset Lifetime} {root out old nt : Value}
    {W : PathElems} (h : root.AnchStored_m151D G) (hr : Read root W old)
    (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hdir : ∀ P : Lifetime → Prop, nt.AnchChildOk_m148I P) :
    out.AnchStored_m151D G := by
  refine ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis' hrQ => ?_,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hrQ hR hrM => ?_⟩
  · obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := Value.anchor_back_noCfg_m154D hr hw hvis harl hvis' hrQ
    have hd := h.child Q₀ a τ_p₁ τ_c₁ β τ_f c₀ hv₀ hr₀
    rcases hrel with rfl | ⟨Z, -, hwc⟩
    · exact hd
    · cases Z with
      | nil =>
          have hc : nt = c := Read.det hwc.readback (.base rfl rfl)
          rw [← hc]
          exact hdir _
      | cons e Z => exact Write.anchChildOk_of_cons_m154D hwc _ hd
  · obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := Value.anchor_back_noCfg_m154D hr hw hvis harl hvis' hrQ
    rcases hrel with rfl | ⟨Z, -, hwc⟩
    · exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR hrM
    · cases Z with
      | nil =>
          have hc : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
          exact absurd hc (hfml γ v)
      | cons e Z =>
          obtain ⟨v₀, rfl, hwv, -⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
          rcases hwv.read_cases hrM with ⟨hdisj, hr₁⟩ | ⟨S, rfl, hnS⟩ |
            ⟨S, hZS, hSne, m, hm, hwm⟩
          · have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
              ((hwv.visibleAlong_iff R fun e S he => hdisj.1 ⟨e :: S, he.symm⟩).mp
                hR.visibleAlong_m151D) hR.edges_m151D
            exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR₀ hr₁
          · cases S with
            | nil =>
                exact absurd (Read.det (.base rfl rfl) hnS) (hmb ℓ α₀ α τ_p_0 τ_p w)
            | cons e' S =>
                have hvz := (Read.visibleAlong_append hwv.readback (e' :: S)).mp
                  hR.visibleAlong_m151D
                obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvz.2
                have he' := (hvis e' c' hc').1
                rcases hR.edges_m151D e' (List.mem_append_right Z List.mem_cons_self) with
                  h1 | ⟨i, h1⟩
                · rw [he'] at h1
                  cases h1
                · rw [he'] at h1
                  cases h1
          · cases S with
            | nil => exact absurd rfl hSne
            | cons e' S =>
                obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwm
                have hR₀ : v₀.StructAlong R := Value.StructAlong.of_visibleAlong_m151D
                  ((hwv.visibleAlong_iff R fun e'' S'' he => by
                    have := congrArg List.length he
                    rw [hZS] at this
                    simp at this).mp hR.visibleAlong_m151D) hR.edges_m151D
                exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hv₀ hr₀ hR₀ hm

/-- A write of a leaf node (no visible child) that is not an activated reserved loan, a fake loan
    or a mutable borrow, and is acceptable as a direct child, keeps the per-root form. -/
theorem Value.AnchStored_m151D.write_leaf_m154D {G : Finset Lifetime} {root out old nt : Value}
    {W : PathElems} (h : root.AnchStored_m151D G) (hr : Read root W old)
    (hw : Write root W nt out) (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hdir : ∀ P : Lifetime → Prop, nt.AnchChildOk_m148I P) :
    out.AnchStored_m151D G :=
  h.write_noCfg_m154D hr hw (fun e c hc => by rw [hv e] at hc; cases hc) harl hfml hmb hdir

/-- **Reorg-Pin keeps the per-root form** (row `anchRewrite_m151D`, former clause (d)): a mutable
    borrow becomes a pinned one, which has no visible child. -/
theorem Value.AnchStored_m151D.pin_m154D {G : Finset Lifetime} {root out : Value}
    {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
    {w : Value} (h : root.AnchStored_m151D G) (hr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root W (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c w) out) :
    out.AnchStored_m151D G :=
  h.write_leaf_m154D hr hw
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)

/-- **The hidden shared-loan wrapper keeps the per-root form** (row `anchRewrite_m151D`, former
    clause (e)): the node `m` read at `W` is wrapped in a shared loan, at any position. -/
theorem Value.AnchStored_m151D.shrWrap_m154D {G : Finset Lifetime} {root out m : Value}
    {W : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : root.AnchStored_m151D G) (hr : Read root W m)
    (hw : Write root W (.shrLoan vis ℓ α m) out) : out.AnchStored_m151D G :=
  h.write_noCfg_m154D hr hw
    (fun e c hc => by
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          exact ⟨rfl, hc.symm⟩
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hc)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)

/-- **A shared borrow written over a node keeps the per-root form** (the checked view refinements
    `DirectRefine.initial` / `.current` rewrite a shared borrow's types in place): a shared borrow
    has no visible child. -/
theorem Value.AnchStored_m151D.shrBorrowWrite_m154D {G : Finset Lifetime} {root out old : Value}
    {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (h : root.AnchStored_m151D G) (hr : Read root W old)
    (hw : Write root W (.shrBorrow ℓ α₀ τ₀ α τ) out) : out.AnchStored_m151D G :=
  h.write_leaf_m154D hr hw
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ => trivial)

end BorrowCheck.LLBCA

end
