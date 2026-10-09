module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.MoveReg

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Moving a value into a new pending root (`Op-Move`)

The moved value `v` at `ρ` (PL location `π_s`) becomes a new pending root `tmp`
whose fresh PL block `φ` holds the PL value `v_l` read at `π_s`; `ρ` holds `⊥`.
The PL heap is unchanged apart from the new block.

The proof first pushes a root `tmp ↦ ⊥ τ` whose block `φ` holds `v_l`, then swaps
this root with `ρ` (`swp ρ`, as for the store, `WBase`). Locations in the
in-place region of the moved value (`MReg`) move from `π_s ++ Y` to `⟨φ, Y⟩`,
together with the σ entries of the loans read there (by loan identity); the new
`⊥` at `ρ` is located at `π_s`; all other locations are unchanged. -/

variable {D : BC.DeclCtx}

/-! ## Shifting below a pushed root -/

section Shift

variable {Ω : LLBC.Env} {Ω_l : Env} {σ : IdSubst} {tmp : String} {φ : BlockId}
  {w : LLBC.Value}

theorem Loc.consShift {ρ : LLBC.Path} {q : Path} (h : Loc Ω_l Ω σ ρ q) :
    Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) σ (shift ρ) q := by
  induction h with
  | binder hm hρ hπ =>
      subst hρ hπ
      exact .binder (.binder rfl rfl hm rfl) rfl rfl
  | loan hread hloan hσ => exact .loan hread.shift hloan hσ
  | mutBorrow hread hσ hρ =>
      subst hρ
      exact .mutBorrow hread.shift hσ rfl
  | cyclicMutBorrow hread hσ hρ =>
      subst hρ
      exact .cyclicMutBorrow hread.shift hσ rfl
  | box hread hσ hρ hπ =>
      subst hρ hπ
      exact .box hread.shift hσ rfl rfl
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      exact .field ih hread.shift hf rfl rfl
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      exact .transparentLoan ih hread.shift ht rfl

theorem Reach.consShift {b : LLBC.Binder} {ρ : LLBC.Path} (h : Reach Ω ρ) :
    Reach (Ω.cons b w) (shift ρ) := by
  induction h with
  | root hget hρ =>
      subst hρ
      exact .root (by simpa [LLBC.Env.cons] using hget) rfl
  | child _ hread hstep he hρ ih =>
      subst hρ
      exact .child ih hread.shift hstep he rfl
  | mutLoan _ hread hb hρ ih =>
      subst hρ
      exact .mutLoan ih hread.shift hb.shift rfl
  | cyclicMutLoan _ hread hb hρ ih =>
      subst hρ
      exact .cyclicMutLoan ih hread.shift hb.shift rfl
  | shrBorrow _ hread hl hρ ih =>
      subst hρ
      exact .shrBorrow ih hread.shift hl.shift rfl
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      exact .resBorrow ih hread.shift hl.shift rfl
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      exact .cyclicResBorrow ih hread.shift hl.shift rfl

theorem Env.ext_elems {Ω₁ Ω₂ : LLBC.Env} (h : Ω₁.elems = Ω₂.elems) : Ω₁ = Ω₂ := by
  cases Ω₁
  cases Ω₂
  cases h
  rfl

theorem EnvWrite.consShift {b : LLBC.Binder} {π : LLBC.Path} {x : LLBC.Value} {Ω' : LLBC.Env}
    (h : LLBC.EnvWrite Ω π x Ω') : LLBC.EnvWrite (Ω.cons b w) (shift π) x (Ω'.cons b w) := by
  cases h with
  | @base v₀ v' hl hwr he =>
      subst he
      refine .base (by simpa [LLBC.Env.lookup, LLBC.Env.cons, shift] using hl) hwr ?_
      apply Env.ext_elems
      rw [update_elems]
      change LLBC.EnvElem.binding b w :: (Ω.update π.pos v').elems =
        (LLBC.EnvElem.binding b w :: Ω.elems).modify (π.pos + 1) (setv v')
      rw [update_elems, List.modify_succ_cons]

theorem read_bot_inv {τ : BC.Value} {X : LLBC.PathElems} {y : LLBC.Value}
    (h : LLBC.Read (.bot τ) X y) : X = [] ∧ y = .bot τ := by
  cases h with
  | base hX hy => exact ⟨hX, hy⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

theorem NoSharedBorrowFor.consBot {b : LLBC.Binder} {τ : BC.Value} {ℓ : LLBC.LoanId}
    (h : Ω.NoSharedBorrowFor ℓ) : (Ω.cons b (.bot τ)).NoSharedBorrowFor ℓ := by
  intro p τ' hp
  rcases EnvRead.cons_cases hp with ⟨X, _, hX⟩ | ⟨p₀, rfl, h₀⟩
  · cases (read_bot_inv hX).2
  · exact h p₀ τ' h₀

theorem Moveable.consBot {b : LLBC.Binder} {τ : BC.Value} {v : LLBC.Value}
    (h : LLBC.Moveable Ω v) : LLBC.Moveable (Ω.cons b (.bot τ)) v := by
  induction h with
  | lit hv => exact .lit hv
  | fnPtr hv => exact .fnPtr hv
  | tuple hv _ ih => exact .tuple hv ih
  | adt hv _ ih => exact .adt hv ih
  | mutBorrow hv => exact .mutBorrow hv
  | cyclicMutBorrow hv => exact .cyclicMutBorrow hv
  | resBorrow hv => exact .resBorrow hv
  | cyclicResBorrow hv => exact .cyclicResBorrow hv
  | shrBorrow hv => exact .shrBorrow hv
  | box hv => exact .box hv
  | bot hv => exact .bot hv
  | shrLoan hv hno _ ih => exact .shrLoan hv (NoSharedBorrowFor.consBot hno) ih
  | cyclicMutLoan hv hl hw hb _ ih =>
      exact .cyclicMutLoan hv hl.shift (EnvWrite.consShift hw) hb.shift ih

end Shift

/-! ## In-place regions as `ZSucc` chains -/

section Reg

variable {Ω : LLBC.Env}

/-- `m` is in the in-place region below `a`. -/
def MReg (Ω : LLBC.Env) (a m : LLBC.Path) : Prop := Relation.ReflTransGen (ZSucc Ω) a m

theorem ZSucc.inPlace {c c' : LLBC.Path} (h : ZSucc Ω c c') : ∃ P, InPlace Ω c P c' := by
  cases h with
  | field hread hf hy =>
      subst hy
      exact ⟨_, .field hread hf (.base rfl rfl) rfl⟩
  | loan hread ht hy =>
      subst hy
      exact ⟨_, .transparentLoan hread ht (.base rfl rfl)⟩
  | mutLoan hl hb hy =>
      subst hy
      exact ⟨_, .mutLoan hl hb (.base rfl rfl)⟩
  | cyclicMutLoan hl hb hy =>
      subst hy
      exact ⟨_, .cyclicMutLoan hl hb (.base rfl rfl)⟩

theorem MReg.inPlace {a m : LLBC.Path} (h : MReg Ω a m) : ∃ P, InPlace Ω a P m := by
  induction h with
  | refl => exact ⟨[], .base rfl rfl⟩
  | tail _ hs ih =>
      obtain ⟨P, hP⟩ := ih
      obtain ⟨Q, hQ⟩ := ZSucc.inPlace hs
      exact ⟨_, hP.trans hQ⟩

theorem InPlace.self_nil (henv : EnvInv D Ω) {a : LLBC.Path} {P : PathElems}
    (h : InPlace Ω a P a) : P = [] := by
  cases h with
  | base hP => exact hP
  | field hread hf hrest =>
      exact (ZSucc.acyclic henv (.head' (.field hread hf rfl) hrest.zchain)).elim
  | transparentLoan hread ht hrest =>
      exact (ZSucc.acyclic henv (.head' (.loan hread ht rfl) hrest.zchain)).elim
  | mutLoan hl hb hrest =>
      exact (ZSucc.acyclic henv (.head' (.mutLoan hl hb rfl) hrest.zchain)).elim
  | cyclicMutLoan hl hb hrest =>
      exact (ZSucc.acyclic henv (.head' (.cyclicMutLoan hl hb rfl) hrest.zchain)).elim

/-- A region location from which the root is reached again is the root. -/
theorem MReg.back (henv : EnvInv D Ω) {a m : LLBC.Path} (h : MReg Ω a m)
    (h' : Relation.ReflTransGen (ZSucc Ω) m a) : m = a := by
  rcases Relation.ReflTransGen.cases_head h with he | ⟨c, hc, hrest⟩
  · exact he.symm
  · exact (ZSucc.acyclic henv (Relation.TransGen.head' hc (hrest.trans h'))).elim

end Reg

theorem snoc_inj {a c : LLBC.Path} {e e' : LLBC.PathElem} (h : a ++ [e] = c ++ [e']) :
    a = c ∧ e = e' := by
  obtain ⟨i, P⟩ := a
  obtain ⟨j, Q⟩ := c
  change (⟨i, P ++ [e]⟩ : LLBC.Path) = ⟨j, Q ++ [e']⟩ at h
  simp only [LLBC.Path.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, he⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at he
  exact ⟨rfl, he⟩

theorem snoc_ne_zero {a : LLBC.Path} {e : LLBC.PathElem} : a ++ [e] ≠ ⟨0, []⟩ := by
  intro h
  have := congrArg LLBC.Path.projs h
  change a.projs ++ [e] = [] at this
  simp at this

/-- The PL location of a region location, relocated to the new root block. -/
def mvq (φ : BlockId) (π_s : Path) (q : Path) : Path := ⟨φ, q.projs.drop π_s.projs.length⟩

theorem mvq_append (φ : BlockId) (π_s : Path) (Y : PathElems) : mvq φ π_s (π_s ++ Y) = ⟨φ, Y⟩ := by
  unfold mvq
  change (⟨φ, (π_s.projs ++ Y).drop π_s.projs.length⟩ : Path) = ⟨φ, Y⟩
  rw [List.drop_left]

theorem mvq_snoc (φ : BlockId) (π_s : Path) (Y P : PathElems) :
    mvq φ π_s (π_s ++ Y ++ P) = mvq φ π_s (π_s ++ Y) ++ P := by
  rw [PPath.append_assoc, mvq_append, mvq_append]
  rfl

/-! ## The setup of the move -/

/-- A loan read in the in-place region below `a`. -/
def RegLoan (Ω₀ : LLBC.Env) (a : LLBC.Path) (ℓ : LLBC.LoanId) : Prop :=
  ∃ m x, MReg Ω₀ a m ∧ LLBC.EnvRead Ω₀ m x ∧ loan x = some ℓ

/-- σ with the loans read in the region below `a` relocated to the block `φ`. -/
noncomputable def mvσ (Ω₀ : LLBC.Env) (a : LLBC.Path) (σ : IdSubst) (φ : BlockId) (π_s : Path) :
    IdSubst where
  box := σ.box
  loan ℓ := open Classical in
    if RegLoan Ω₀ a ℓ then (σ.loan ℓ).map (mvq φ π_s) else σ.loan ℓ
  box_inj := σ.box_inj

/-- The new location of the old location `q` of the old path `m`. -/
noncomputable def gq (Ω₀ : LLBC.Env) (a : LLBC.Path) (φ : BlockId) (π_s : Path) (m : LLBC.Path)
    (q : Path) : Path :=
  open Classical in
  if m = ⟨0, []⟩ then π_s else if MReg Ω₀ a m then mvq φ π_s q else q

section MvSigma

variable {Ω₀ : LLBC.Env} {a : LLBC.Path} {σ : IdSubst} {φ : BlockId} {π_s : Path}

theorem mvσ_reg {ℓ : LLBC.LoanId} (h : RegLoan Ω₀ a ℓ) :
    (mvσ Ω₀ a σ φ π_s).loan ℓ = (σ.loan ℓ).map (mvq φ π_s) := by
  simp only [mvσ, if_pos h]

theorem mvσ_not {ℓ : LLBC.LoanId} (h : ¬ RegLoan Ω₀ a ℓ) :
    (mvσ Ω₀ a σ φ π_s).loan ℓ = σ.loan ℓ := by
  simp only [mvσ, if_neg h]

theorem gq_zero (q : Path) : gq Ω₀ a φ π_s ⟨0, []⟩ q = π_s := by
  unfold gq
  rw [if_pos rfl]

theorem gq_reg {m : LLBC.Path} (hm : m ≠ ⟨0, []⟩) (hr : MReg Ω₀ a m) (q : Path) :
    gq Ω₀ a φ π_s m q = mvq φ π_s q := by
  simp only [gq, if_neg hm, if_pos hr]

theorem gq_not {m : LLBC.Path} (hm : m ≠ ⟨0, []⟩) (hr : ¬ MReg Ω₀ a m) (q : Path) :
    gq Ω₀ a φ π_s m q = q := by
  simp only [gq, if_neg hm, if_neg hr]

end MvSigma

section Move

variable {Ω Ω' : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {τ : BC.Value} {v : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π_s : Path}

/-- The move as a swap of the pushed root `tmp ↦ ⊥ τ` (block `φ`) with `ρ`, with the
    storage facts of the old (pushed) state. -/
structure MSetup (D : BC.DeclCtx) (Ω Ω' : LLBC.Env) (tmp : String) (ρ : LLBC.Path)
    (τ : BC.Value) (v : LLBC.Value) (Ω_l : Env) (σ : IdSubst) (φ : BlockId) (π_s : Path) :
    Prop where
  base : WBase D Ω Ω' tmp (.named tmp) ρ (.bot τ) v
  sep : Separated (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ
  σl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ m q →
    LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) m X → loan X = some ℓ → ∃ p, σ.loan ℓ = some p
  hπ : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ (shift ρ) π_s
  blk : ∀ m q, Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ m q →
    q.id_block = φ → m = ⟨0, []⟩
  mv : LLBC.Moveable (Ω.cons (.named tmp) (.bot τ)) v

namespace MSetup

variable (h : MSetup D Ω Ω' tmp ρ τ v Ω_l σ φ π_s)
include h

theorem env : EnvInv D (Ω.cons (.named tmp) (.bot τ)) := h.base.inv

theorem hπφ : π_s.id_block ≠ φ := fun he => shift_ne_zero (h.blk _ _ h.hπ he)

theorem hd : LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) (shift ρ) v := h.base.hd.shift

theorem root_loc {q : Path}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ ⟨0, []⟩ q) :
    q = ⟨φ, []⟩ :=
  h.sep.locUnique _ _ _ hl (.binder (.here rfl rfl rfl) rfl rfl)

theorem shift_loc {q : Path}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ (shift ρ) q) :
    q = π_s :=
  h.sep.locUnique _ _ _ hl h.hπ

theorem reg_ok {m : LLBC.Path} {x : LLBC.Value}
    (hm : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) m)
    (hx : LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) m x) :
    MvOK (Ω.cons (.named tmp) (.bot τ)) x := by
  obtain ⟨P, hP⟩ := hm.inPlace
  exact Moveable.region h.env h.hd h.mv hP hx

theorem reg_loc {m : LLBC.Path} {q : Path} (hm : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) m)
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ m q) :
    ∃ Y : PathElems, q = π_s ++ Y := by
  obtain ⟨P, hP⟩ := hm.inPlace
  exact ⟨P, h.sep.locUnique _ _ _ hl (InPlace.loc h.sep h.σl hP h.hπ)⟩

theorem reg_ne_shift {c c' : LLBC.Path} (hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) c)
    (hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) c c') : c' ≠ shift ρ := by
  rintro rfl
  have he := MReg.back h.env hc (.single hs)
  subst he
  exact ZSucc.acyclic h.env (.single hs)

/-- The last step into a region location `c ++ [e]` other than the region root. -/
theorem reg_snoc {c : LLBC.Path} {e : LLBC.PathElem}
    (hm : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (c ++ [e])) (hne : c ++ [e] ≠ shift ρ) :
    (IPElem e → MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) c) ∧ e ≠ .deref ∧
      (e = .cycle → ∃ c₀ ℓ τ₀ τ_b w, MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) c₀ ∧
        LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) c₀ (.cyclicMutLoan ℓ τ₀) ∧
        LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) c (.cyclicMutBorrow ℓ τ_b w)) := by
  rcases Relation.ReflTransGen.cases_tail hm with he | ⟨c₀, hc₀, hs⟩
  · exact absurd he hne
  · cases hs with
    | field _ _ hy =>
        obtain ⟨rfl, rfl⟩ := snoc_inj hy
        exact ⟨fun _ => hc₀, fun h' => (by cases h'), fun h' => (by cases h')⟩
    | loan _ _ hy =>
        obtain ⟨rfl, rfl⟩ := snoc_inj hy
        exact ⟨fun _ => hc₀, fun h' => (by cases h'), fun h' => (by cases h')⟩
    | mutLoan hl _ hy =>
        obtain ⟨rfl, rfl⟩ := snoc_inj hy
        exact absurd rfl ((h.reg_ok hc₀ hl).1 _ _)
    | cyclicMutLoan hl hb hy =>
        obtain ⟨rfl, rfl⟩ := snoc_inj hy
        exact ⟨fun he => he.elim, fun h' => (by cases h'), fun _ => ⟨_, _, _, _, _, hc₀, hl, hb⟩⟩

/-- An old concrete location stored below `π_s` is in the region. -/
theorem owned {m : LLBC.Path} {Y : PathElems} {x : LLBC.Value}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ m (π_s ++ Y))
    (hx : LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) m x) (hc : ConcreteCell x) :
    MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) m := by
  obtain ⟨c, xc, hin, hrc, hcc, hlc⟩ := Loc.concreteRoot h.env h.sep h.σl _ h.hπ h.hd
  have hin' := h.sep.inPlace _ _ _ Y _ _ hlc hl hrc hx hcc hc
  exact hin.zchain.trans hin'.zchain

/-- A loan read in the region is a shared or cyclic mutable loan; no borrow other
    than a cyclic mutable borrow refers to it. -/
theorem not_regLoan_borrow {m₁ : LLBC.Path} {u₁ : LLBC.Value} {ℓ : LLBC.LoanId}
    (hu₁ : LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) m₁ u₁) (hb : borrowOf u₁ = some ℓ) :
    ¬ RegLoan (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ℓ := by
  rintro ⟨m, x, hm, hx, hxl⟩
  have hok := h.reg_ok hm hx
  rcases borrowOf_cases hb with hex | ⟨τ_b, rfl⟩
  · obtain ⟨ρ_l, v_l, hl', hlink⟩ := h.env.exclusiveLinked _ _ _ hu₁ hex
    obtain ⟨ℓ₁, hel, hll, heb⟩ := hlink.ids
    rw [hex] at heb
    cases heb
    have he := h.env.loanUnique _ _ _ _ _ hl' hx hll hxl
    subst he
    cases LLBC.EnvRead.deterministic hl' hx
    cases hlink with
    | mutLoan h1 => exact hok.1 _ _ h1
    | cyclicMutLoan _ h2 =>
        subst h2
        cases hb
    | resLoan h1 => exact hok.2.1 _ _ _ h1
    | cyclicResLoan h1 => exact hok.2.2.1 _ _ _ h1
  · obtain ⟨w, rfl, _⟩ := h.env.shrBorrowLoan _ _ ℓ τ_b x hu₁ hx hxl
    exact hok.2.2.2 _ _ rfl _ _ hu₁

end MSetup

end Move

theorem root_ne_snoc {i : Nat} {c : LLBC.Path} {e : LLBC.PathElem} :
    (⟨i, []⟩ : LLBC.Path) ≠ c ++ [e] := by
  intro h
  have := congrArg LLBC.Path.projs h
  change [] = c.projs ++ [e] at this
  simp at this

theorem swp_snoc_ne {ρ x : LLBC.Path} {e : LLBC.PathElem} (he : x ++ [e] ≠ shift ρ) :
    swp ρ x ++ [e] ≠ shift ρ := by
  rw [← swp_snoc _ _ _ he]
  intro h'
  have := congrArg (swp ρ) h'
  rw [swp_swp, swp_self] at this
  exact snoc_ne_zero this

theorem pos_ne_zero_of_snoc {ρ x : LLBC.Path} {e : LLBC.PathElem} (he : x ++ [e] = shift ρ) :
    x ≠ ⟨0, []⟩ := by
  rintro rfl
  have := congrArg LLBC.Path.pos he
  change 0 = ρ.pos + 1 at this
  omega

theorem not_hasField_bot {τ : BC.Value} {i : Nat} (h : HasField (.bot τ) i) : False := by
  rcases h with ⟨_, hv, _⟩ | ⟨_, _, _, _, hv, _⟩
  · cases hv
  · cases hv

theorem not_transparentLoan_bot {τ : BC.Value} (h : TransparentLoan (.bot τ)) : False := by
  rcases h with ⟨_, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩
  · cases hv
  · cases hv
  · cases hv

section MoveLoc

variable {Ω Ω' : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {τ : BC.Value} {v : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π_s : Path}

namespace MSetup

variable (h : MSetup D Ω Ω' tmp ρ τ v Ω_l σ φ π_s)
include h

/-- Every new location of the moved state is `gq` of the old location at the
    swapped path. -/
theorem loc_bwd {ρ' : LLBC.Path} {q : Path}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω'.cons (.named tmp) v)
      (mvσ (Ω.cons (.named tmp) (.bot τ)) (shift ρ) σ φ π_s) ρ' q) :
    ∃ q₀, Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ (swp ρ ρ') q₀ ∧
      q = gq (Ω.cons (.named tmp) (.bot τ)) (shift ρ) φ π_s (swp ρ ρ') q₀ := by
  have hroot0 : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ ⟨0, []⟩ ⟨φ, []⟩ :=
    .binder (.here rfl rfl rfl) rfl rfl
  have henter : ∀ {q : Path},
      Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ (shift ρ) q →
      ∃ q₀, Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ (swp ρ (shift ρ)) q₀ ∧
        q = gq (Ω.cons (.named tmp) (.bot τ)) (shift ρ) φ π_s (swp ρ (shift ρ)) q₀ := by
    intro q hq
    rw [h.shift_loc hq, swp_self]
    exact ⟨_, hroot0, (gq_zero _).symm⟩
  have hbot : ∀ {u₀ : LLBC.Value}, LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) ⟨0, []⟩ u₀ →
      u₀ = .bot τ := fun hu => LLBC.EnvRead.deterministic hu (root_read Ω tmp (.bot τ))
  induction hl with
  | @binder ρ₀ q₀ x id_block i hm hρ hq =>
      subst hρ hq
      cases hm with
      | here h1 _ hi =>
          cases h1
          subst hi
          rw [swp_zero, Sim.Path.append_nil]
          refine ⟨π_s, h.hπ, ?_⟩
          have hm := mvq_append φ π_s []
          rw [PPath.append_nil] at hm
          rw [gq_reg shift_ne_zero .refl, hm]
      | frame h1 => cases h1
      | @binder _ _ _ _ _ i' y id' v_r h1 h2 hm' hi =>
          cases h1
          cases h2
          subst hi
          have hm₀ : MatchedBinder x id_block Ω_l Ω.elems i' :=
            hm'.skel_bwd (EnvWrite.skel h.base.hd h.base.w (.jump ⟨rfl, rfl⟩) :
              EnvSkel NoNode (WJ v (.bot τ)) Ω Ω')
          have hold : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ
              (shift ⟨i', []⟩) ⟨id_block, []⟩ := .binder (.binder rfl rfl hm₀ rfl) rfl rfl
          by_cases hp : ρ.IsPrefix ⟨i', []⟩
          · have hρ : ρ = ⟨i', []⟩ := by
              obtain ⟨hpos, hpr⟩ := hp
              obtain ⟨j, P⟩ := ρ
              simp only at hpos hpr
              subst hpos
              rw [List.prefix_nil.mp hpr]
            subst hρ
            exact henter hold
          · rw [show (⟨i' + 1, []⟩ : LLBC.Path) = shift ⟨i', []⟩ from rfl, swp_shift_of_not hp]
            refine ⟨_, hold, (gq_not shift_ne_zero (fun hreg => ?_) _).symm⟩
            rcases Relation.ReflTransGen.cases_tail hreg with he | ⟨c, _, hs⟩
            · exact hp ⟨congrArg LLBC.Path.pos (shift_inj he).symm, by
                rw [shift_inj he]⟩
            · cases hs with
              | field _ _ hy => exact root_ne_snoc hy
              | loan _ _ hy => exact root_ne_snoc hy
              | mutLoan _ _ hy => exact root_ne_snoc hy
              | cyclicMutLoan _ _ hy => exact root_ne_snoc hy
      | anon h2 => cases h2
  | @loan ρ₀ q₀ x ℓ hread hloan hσ =>
      obtain ⟨u₀, hu₀, hag⟩ := h.base.hbwd _ _ hread
      have hl₀ : loan u₀ = some ℓ := hag.loan hloan
      by_cases hz : swp ρ ρ₀ = ⟨0, []⟩
      · rw [hz] at hu₀
        rw [hbot hu₀] at hl₀
        cases hl₀
      by_cases hreg : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρ₀)
      · rw [mvσ_reg ⟨_, _, hreg, hu₀, hl₀⟩] at hσ
        obtain ⟨q₁, hq₁, rfl⟩ := Option.map_eq_some_iff.mp hσ
        exact ⟨q₁, .loan hu₀ hl₀ hq₁, (gq_reg hz hreg _).symm⟩
      · have hnr : ¬ RegLoan (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ℓ := by
          rintro ⟨m, x', hm, hx', hxl⟩
          have he := h.env.loanUnique _ _ _ _ _ hx' hu₀ hxl hl₀
          subst he
          exact hreg hm
        rw [mvσ_not hnr] at hσ
        exact ⟨_, .loan hu₀ hl₀ hσ, (gq_not hz hreg _).symm⟩
  | @mutBorrow ρ_b ρ₂ q ℓ w hread hσ hρ =>
      subst hρ
      obtain ⟨u₀, hu₀, hag⟩ := h.base.hbwd _ _ hread
      obtain ⟨w₀, hw₀, _⟩ := hag.mutBorrow
      subst hw₀
      rw [mvσ_not (h.not_regLoan_borrow hu₀ rfl)] at hσ
      by_cases he : ρ_b ++ [LLBC.PathElem.deref] = shift ρ
      · rw [swp_anc he] at hu₀
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ
            (ρ_b ++ [LLBC.PathElem.deref]) q := .mutBorrow hu₀ hσ rfl
        rw [he] at hl' ⊢
        exact henter hl'
      · rw [swp_snoc _ _ _ he]
        exact ⟨q, .mutBorrow hu₀ hσ rfl, (gq_not snoc_ne_zero
          (fun hreg => (h.reg_snoc hreg (swp_snoc_ne he)).2.1 rfl) _).symm⟩
  | @cyclicMutBorrow ρ_b ρ₂ q ℓ τ_b w hread hσ hρ =>
      subst hρ
      obtain ⟨u₀, hu₀, hag⟩ := h.base.hbwd _ _ hread
      obtain ⟨w₀, hw₀, _⟩ := hag.cyclicMutBorrow
      subst hw₀
      obtain ⟨ρ_l, v_l, hl', hlink⟩ := h.env.exclusiveLinked _ _ ℓ hu₀ rfl
      have hvl : ∃ τ_l, v_l = .cyclicMutLoan ℓ τ_l := by
        cases hlink with
        | mutLoan _ h2 => cases h2
        | cyclicMutLoan h1 h2 =>
            cases h2
            exact ⟨_, h1⟩
        | resLoan _ h2 => cases h2
        | cyclicResLoan _ h2 => cases h2
      obtain ⟨τ_l, rfl⟩ := hvl
      have hiff : RegLoan (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ℓ →
          MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ρ_l := by
        rintro ⟨m, x', hm, hx', hxl⟩
        have he := h.env.loanUnique _ _ _ _ _ hx' hl' hxl rfl
        subst he
        exact hm
      have hstep : ZSucc (Ω.cons (.named tmp) (.bot τ)) ρ_l
          (swp ρ ρ_b ++ [LLBC.PathElem.cycle]) := .cyclicMutLoan hl' hu₀ rfl
      by_cases he : ρ_b ++ [LLBC.PathElem.cycle] = shift ρ
      · rw [swp_anc he] at hu₀ hstep
        have hnr : ¬ RegLoan (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ℓ :=
          fun hr => h.reg_ne_shift (hiff hr) hstep he
        rw [mvσ_not hnr] at hσ
        have hl'' : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ
            (ρ_b ++ [LLBC.PathElem.cycle]) q := .cyclicMutBorrow hu₀ hσ rfl
        rw [he] at hl'' ⊢
        exact henter hl''
      · rw [swp_snoc _ _ _ he]
        by_cases hreg : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ)
            (swp ρ ρ_b ++ [LLBC.PathElem.cycle])
        · have hrl : RegLoan (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ℓ := by
            obtain ⟨c₀, ℓ₁, τ₀, τ_b', w', hc₀, hcml, hcmb⟩ :=
              (h.reg_snoc hreg (swp_snoc_ne he)).2.2 rfl
            cases LLBC.EnvRead.deterministic hcmb hu₀
            exact ⟨c₀, _, hc₀, hcml, rfl⟩
          rw [mvσ_reg hrl] at hσ
          obtain ⟨q₁, hq₁, rfl⟩ := Option.map_eq_some_iff.mp hσ
          exact ⟨q₁, .cyclicMutBorrow hu₀ hq₁ rfl, (gq_reg snoc_ne_zero hreg _).symm⟩
        · have hnr : ¬ RegLoan (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ℓ :=
            fun hr => hreg ((hiff hr).tail hstep)
          rw [mvσ_not hnr] at hσ
          exact ⟨q, .cyclicMutBorrow hu₀ hσ rfl, (gq_not snoc_ne_zero hreg _).symm⟩
  | @box ρ_b ρ₂ q b w i hread hσ hρ hq =>
      subst hρ hq
      have hσ' : σ.box b = some i := hσ
      obtain ⟨u₀, hu₀, hag⟩ := h.base.hbwd _ _ hread
      obtain ⟨w₀, hw₀, _⟩ := hag.box
      subst hw₀
      by_cases he : ρ_b ++ [LLBC.PathElem.deref] = shift ρ
      · rw [swp_anc he] at hu₀
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ
            (ρ_b ++ [LLBC.PathElem.deref]) ⟨i, []⟩ := .box hu₀ hσ' rfl rfl
        rw [he] at hl' ⊢
        exact henter hl'
      · rw [swp_snoc _ _ _ he]
        exact ⟨_, .box hu₀ hσ' rfl rfl, (gq_not snoc_ne_zero
          (fun hreg => (h.reg_snoc hreg (swp_snoc_ne he)).2.1 rfl) _).symm⟩
  | @field ρ₁ ρ₂ q₁ q₂ u i _ hread hf hρ hq ih =>
      subst hρ hq
      obtain ⟨q₀, hq₀, hq₁⟩ := ih
      obtain ⟨u₀, hu₀, hag⟩ := h.base.hbwd _ _ hread
      have hf₀ : HasField u₀ i := hag.hasField hf
      by_cases he : ρ₁ ++ [LLBC.PathElem.field i] = shift ρ
      · rw [swp_anc he] at hq₀ hq₁ hu₀
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ
            (ρ₁ ++ [LLBC.PathElem.field i]) (q₀ ++ [PathElem.field i]) := .field hq₀ hu₀ hf₀ rfl rfl
        rw [he] at hl' ⊢
        obtain ⟨q', hq', hqq⟩ := henter hl'
        refine ⟨q', hq', ?_⟩
        rw [← hqq, hq₁, gq_not (pos_ne_zero_of_snoc he)
          (fun hreg => h.reg_ne_shift hreg (.field hu₀ hf₀ rfl) he)]
      · rw [swp_snoc _ _ _ he]
        refine ⟨_, .field hq₀ hu₀ hf₀ rfl rfl, ?_⟩
        rw [hq₁]
        by_cases hz : swp ρ ρ₁ = ⟨0, []⟩
        · rw [hz] at hu₀
          rw [hbot hu₀] at hf₀
          exact (not_hasField_bot hf₀).elim
        by_cases hreg : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρ₁)
        · obtain ⟨Y, rfl⟩ := h.reg_loc hreg hq₀
          rw [gq_reg hz hreg, gq_reg snoc_ne_zero (hreg.tail (.field hu₀ hf₀ rfl)), mvq_snoc]
        · rw [gq_not hz hreg, gq_not snoc_ne_zero
            (fun hr => hreg ((h.reg_snoc hr (swp_snoc_ne he)).1 trivial))]
  | @transparentLoan ρ₁ ρ₂ q₁ u _ hread ht hρ ih =>
      subst hρ
      obtain ⟨q₀, hq₀, hq₁⟩ := ih
      obtain ⟨u₀, hu₀, hag⟩ := h.base.hbwd _ _ hread
      have ht₀ : TransparentLoan u₀ := hag.transparentLoan ht
      by_cases he : ρ₁ ++ [LLBC.PathElem.loan] = shift ρ
      · rw [swp_anc he] at hq₀ hq₁ hu₀
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ
            (ρ₁ ++ [LLBC.PathElem.loan]) q₀ := .transparentLoan hq₀ hu₀ ht₀ rfl
        rw [he] at hl' ⊢
        obtain ⟨q', hq', hqq⟩ := henter hl'
        refine ⟨q', hq', ?_⟩
        rw [← hqq, hq₁, gq_not (pos_ne_zero_of_snoc he)
          (fun hreg => h.reg_ne_shift hreg (.loan hu₀ ht₀ rfl) he)]
      · rw [swp_snoc _ _ _ he]
        refine ⟨_, .transparentLoan hq₀ hu₀ ht₀ rfl, ?_⟩
        rw [hq₁]
        by_cases hz : swp ρ ρ₁ = ⟨0, []⟩
        · rw [hz] at hu₀
          rw [hbot hu₀] at ht₀
          exact (not_transparentLoan_bot ht₀).elim
        by_cases hreg : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρ₁)
        · rw [gq_reg hz hreg, gq_reg snoc_ne_zero (hreg.tail (.loan hu₀ ht₀ rfl))]
        · rw [gq_not hz hreg, gq_not snoc_ne_zero
            (fun hr => hreg ((h.reg_snoc hr (swp_snoc_ne he)).1 trivial))]

end MSetup

end MoveLoc

section MoveSep

variable {Ω Ω' : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {τ : BC.Value} {v : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π_s : Path}

namespace MSetup

variable (h : MSetup D Ω Ω' tmp ρ τ v Ω_l σ φ π_s)
include h

/-- Old in-place paths inside the region are new in-place paths. -/
theorem inPlace_reg {x y : LLBC.Path} {P : PathElems}
    (hin : InPlace (Ω.cons (.named tmp) (.bot τ)) x P y)
    (hx : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) x) :
    InPlace (Ω'.cons (.named tmp) v) (swp ρ x) P (swp ρ y) := by
  have hR : ∀ u, WRel v (.bot τ) u u := fun _ => .refl rfl
  induction hin with
  | base hP hρ =>
      subst hρ
      exact .base hP rfl
  | @field a c Pi Pi' u i hread hf _ hPi ih =>
      subst hPi
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (a ++ [LLBC.PathElem.field i]) :=
        .field hread hf rfl
      obtain ⟨u', hu', hroot⟩ := h.base.fw hread
      have ih' := ih (hx.tail hs)
      rw [swp_snoc _ _ _ (h.reg_ne_shift hx hs)] at ih'
      exact .field hu' (hroot.hasField_fwd hf) ih' rfl
  | @transparentLoan a c Pi u hread ht _ ih =>
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (a ++ [LLBC.PathElem.loan]) :=
        .loan hread ht rfl
      obtain ⟨u', hu', hroot⟩ := h.base.fw hread
      have ih' := ih (hx.tail hs)
      rw [swp_snoc _ _ _ (h.reg_ne_shift hx hs)] at ih'
      exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) ih'
  | @mutLoan a ρ_b c Pi ℓ τ₀ w hl hbr _ ih =>
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (ρ_b ++ [LLBC.PathElem.deref]) :=
        .mutLoan hl hbr rfl
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.base.fw hl
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.base.fw hbr
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd hR
      subst hw'
      have ih' := ih (hx.tail hs)
      rw [swp_snoc _ _ _ (h.reg_ne_shift hx hs)] at ih'
      exact .mutLoan hu₁ hu₂ ih'
  | @cyclicMutLoan a ρ_b c Pi ℓ τ₀ τ_b w hl hbr _ ih =>
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (ρ_b ++ [LLBC.PathElem.cycle]) :=
        .cyclicMutLoan hl hbr rfl
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.base.fw hl
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.base.fw hbr
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.cyclicMutBorrow_fwd hR
      subst hw'
      have ih' := ih (hx.tail hs)
      rw [swp_snoc _ _ _ (h.reg_ne_shift hx hs)] at ih'
      exact .cyclicMutLoan hu₁ hu₂ ih'

/-- A region location reached from outside the region is entered at the region root. -/
theorem reg_entry {c : LLBC.Path} {a : LLBC.Path}
    (hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) c)
    (ha : ¬ MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) a)
    (hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a c) : c = shift ρ := by
  by_contra hne
  cases hs with
  | field hread hf hy =>
      subst hy
      exact ha ((h.reg_snoc hc hne).1 trivial)
  | loan hread ht hy =>
      subst hy
      exact ha ((h.reg_snoc hc hne).1 trivial)
  | mutLoan hl hb hy =>
      subst hy
      exact (h.reg_snoc hc hne).2.1 rfl
  | cyclicMutLoan hl hb hy =>
      subst hy
      obtain ⟨c₀, ℓ₁, τ₀, τ_b, w, hc₀, hcml, hcmb⟩ := (h.reg_snoc hc hne).2.2 rfl
      cases LLBC.EnvRead.deterministic hcmb hb
      cases h.env.loanUnique _ _ _ _ _ hcml hl rfl rfl
      exact ha hc₀

/-- An in-place path from outside the region into it passes through the region root. -/
theorem inPlace_split {x y : LLBC.Path} {P : PathElems}
    (hin : InPlace (Ω.cons (.named tmp) (.bot τ)) x P y)
    (hx : ¬ MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) x)
    (hy : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) y) :
    ∃ P₁ P₂, InPlace (Ω.cons (.named tmp) (.bot τ)) x P₁ (shift ρ) ∧
      InPlace (Ω.cons (.named tmp) (.bot τ)) (shift ρ) P₂ y ∧ P = P₁ ++ P₂ := by
  induction hin with
  | base _ hρ =>
      subst hρ
      exact (hx hy).elim
  | @field a c Pi Pi' u i hread hf hrest hPi ih =>
      subst hPi
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (a ++ [LLBC.PathElem.field i]) :=
        .field hread hf rfl
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (a ++ [LLBC.PathElem.field i])
      · have he := h.reg_entry hc hx hs
        rw [he] at hrest
        exact ⟨[.field i], Pi', .field hread hf (.base rfl he.symm) rfl, hrest, rfl⟩
      · obtain ⟨P₁, P₂, h₁, h₂, hP⟩ := ih hc hy
        exact ⟨.field i :: P₁, P₂, .field hread hf h₁ rfl, h₂, by rw [hP]; rfl⟩
  | @transparentLoan a c Pi u hread ht hrest ih =>
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (a ++ [LLBC.PathElem.loan]) :=
        .loan hread ht rfl
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (a ++ [LLBC.PathElem.loan])
      · have he := h.reg_entry hc hx hs
        rw [he] at hrest
        exact ⟨[], Pi, .transparentLoan hread ht (.base rfl he.symm), hrest, rfl⟩
      · obtain ⟨P₁, P₂, h₁, h₂, hP⟩ := ih hc hy
        exact ⟨P₁, P₂, .transparentLoan hread ht h₁, h₂, hP⟩
  | @mutLoan a ρ_b c Pi ℓ τ₀ w hl hbr hrest ih =>
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (ρ_b ++ [LLBC.PathElem.deref]) :=
        .mutLoan hl hbr rfl
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (ρ_b ++ [LLBC.PathElem.deref])
      · have he := h.reg_entry hc hx hs
        rw [he] at hrest
        exact ⟨[], Pi, .mutLoan hl hbr (.base rfl he.symm), hrest, rfl⟩
      · obtain ⟨P₁, P₂, h₁, h₂, hP⟩ := ih hc hy
        exact ⟨P₁, P₂, .mutLoan hl hbr h₁, h₂, hP⟩
  | @cyclicMutLoan a ρ_b c Pi ℓ τ₀ τ_b w hl hbr hrest ih =>
      have hs : ZSucc (Ω.cons (.named tmp) (.bot τ)) a (ρ_b ++ [LLBC.PathElem.cycle]) :=
        .cyclicMutLoan hl hbr rfl
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (ρ_b ++ [LLBC.PathElem.cycle])
      · have he := h.reg_entry hc hx hs
        rw [he] at hrest
        exact ⟨[], Pi, .cyclicMutLoan hl hbr (.base rfl he.symm), hrest, rfl⟩
      · obtain ⟨P₁, P₂, h₁, h₂, hP⟩ := ih hc hy
        exact ⟨P₁, P₂, .cyclicMutLoan hl hbr h₁, h₂, hP⟩

/-- An in-place path leaving a region location ends in the region, and only ends at
    the region root if it starts there and is empty. -/
theorem land {c y : LLBC.Path} {P' : PathElems}
    (hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) c)
    (hrest : InPlace (Ω.cons (.named tmp) (.bot τ)) c P' y) :
    (¬ MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) y → False) ∧
      (y = shift ρ → c = shift ρ ∧ P' = []) := by
  refine ⟨fun hy => hy (hc.trans hrest.zchain), fun hy => ?_⟩
  subst hy
  have he := MReg.back h.env hc hrest.zchain
  subst he
  exact ⟨rfl, InPlace.self_nil h.env hrest⟩

/-- Old in-place paths from outside the region, ending outside it or at its root, are
    new in-place paths (ending at the new `⊥`). -/
theorem inPlace_out {x y : LLBC.Path} {P : PathElems}
    (hin : InPlace (Ω.cons (.named tmp) (.bot τ)) x P y)
    (hx : ¬ MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) x) :
    (¬ MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) y →
      InPlace (Ω'.cons (.named tmp) v) (swp ρ x) P (swp ρ y)) ∧
    (y = shift ρ → InPlace (Ω'.cons (.named tmp) v) (swp ρ x) P (shift ρ)) := by
  have hR : ∀ u, WRel v (.bot τ) u u := fun _ => .refl rfl
  induction hin with
  | base hP hρ =>
      subst hρ
      exact ⟨fun _ => .base hP rfl, fun hy => (hx (hy ▸ .refl)).elim⟩
  | @field a c Pi Pi' u i hread hf hrest hPi ih =>
      subst hPi
      obtain ⟨u', hu', hroot⟩ := h.base.fw hread
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (a ++ [LLBC.PathElem.field i])
      · refine ⟨fun hy => ((h.land hc hrest).1 hy).elim, fun hy => ?_⟩
        obtain ⟨he, hP'⟩ := (h.land hc hrest).2 hy
        subst hP'
        rw [swp_anc he] at hu' ⊢
        exact .field hu' (hroot.hasField_fwd hf) (.base rfl he.symm) rfl
      · have hne : a ++ [LLBC.PathElem.field i] ≠ shift ρ := fun he => hc (he ▸ .refl)
        obtain ⟨ih₁, ih₂⟩ := ih hc
        rw [swp_snoc _ _ _ hne] at ih₁ ih₂
        exact ⟨fun hy => .field hu' (hroot.hasField_fwd hf) (ih₁ hy) rfl,
          fun hy => .field hu' (hroot.hasField_fwd hf) (ih₂ hy) rfl⟩
  | @transparentLoan a c Pi u hread ht hrest ih =>
      obtain ⟨u', hu', hroot⟩ := h.base.fw hread
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (a ++ [LLBC.PathElem.loan])
      · refine ⟨fun hy => ((h.land hc hrest).1 hy).elim, fun hy => ?_⟩
        obtain ⟨he, hP'⟩ := (h.land hc hrest).2 hy
        subst hP'
        rw [swp_anc he] at hu' ⊢
        exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) (.base rfl he.symm)
      · have hne : a ++ [LLBC.PathElem.loan] ≠ shift ρ := fun he => hc (he ▸ .refl)
        obtain ⟨ih₁, ih₂⟩ := ih hc
        rw [swp_snoc _ _ _ hne] at ih₁ ih₂
        exact ⟨fun hy => .transparentLoan hu' (hroot.transparentLoan_fwd ht) (ih₁ hy),
          fun hy => .transparentLoan hu' (hroot.transparentLoan_fwd ht) (ih₂ hy)⟩
  | @mutLoan a ρ_b c Pi ℓ τ₀ w hl hbr hrest ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.base.fw hl
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.base.fw hbr
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd hR
      subst hw'
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (ρ_b ++ [LLBC.PathElem.deref])
      · refine ⟨fun hy => ((h.land hc hrest).1 hy).elim, fun hy => ?_⟩
        obtain ⟨he, hP'⟩ := (h.land hc hrest).2 hy
        subst hP'
        rw [swp_anc he] at hu₂
        exact .mutLoan hu₁ hu₂ (.base rfl he.symm)
      · have hne : ρ_b ++ [LLBC.PathElem.deref] ≠ shift ρ := fun he => hc (he ▸ .refl)
        obtain ⟨ih₁, ih₂⟩ := ih hc
        rw [swp_snoc _ _ _ hne] at ih₁ ih₂
        exact ⟨fun hy => .mutLoan hu₁ hu₂ (ih₁ hy), fun hy => .mutLoan hu₁ hu₂ (ih₂ hy)⟩
  | @cyclicMutLoan a ρ_b c Pi ℓ τ₀ τ_b w hl hbr hrest ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.base.fw hl
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.base.fw hbr
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.cyclicMutBorrow_fwd hR
      subst hw'
      by_cases hc : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (ρ_b ++ [LLBC.PathElem.cycle])
      · refine ⟨fun hy => ((h.land hc hrest).1 hy).elim, fun hy => ?_⟩
        obtain ⟨he, hP'⟩ := (h.land hc hrest).2 hy
        subst hP'
        rw [swp_anc he] at hu₂
        exact .cyclicMutLoan hu₁ hu₂ (.base rfl he.symm)
      · have hne : ρ_b ++ [LLBC.PathElem.cycle] ≠ shift ρ := fun he => hc (he ▸ .refl)
        obtain ⟨ih₁, ih₂⟩ := ih hc
        rw [swp_snoc _ _ _ hne] at ih₁ ih₂
        exact ⟨fun hy => .cyclicMutLoan hu₁ hu₂ (ih₁ hy),
          fun hy => .cyclicMutLoan hu₁ hu₂ (ih₂ hy)⟩

end MSetup

end MoveSep

section MoveSep2

variable {Ω Ω' : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {τ : BC.Value} {v : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π_s : Path}

theorem swp_eq_zero {ρ x : LLBC.Path} (h : swp ρ x = ⟨0, []⟩) : x = shift ρ := by
  have := congrArg (swp ρ) h
  rwa [swp_swp, swp_zero, Sim.Path.append_nil] at this

theorem projs_append_nil {π : Path} {P : PathElems} (h : π ++ P = π) : P = [] := by
  have h2 := congrArg (fun q : Path => q.projs.length) h
  change (π.projs ++ P).length = π.projs.length at h2
  rw [List.length_append] at h2
  exact List.eq_nil_of_length_eq_zero (by omega)

namespace MSetup

variable (h : MSetup D Ω Ω' tmp ρ τ v Ω_l σ φ π_s)
include h

theorem blk_ne {m : LLBC.Path} {q : Path}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ m q)
    (hm : m ≠ ⟨0, []⟩) : q.id_block ≠ φ := fun he => hm (h.blk _ _ hl he)

/-- Storage separation of the moved state. -/
theorem separated :
    Separated (.binding tmp φ :: Ω_l) (Ω'.cons (.named tmp) v)
      (mvσ (Ω.cons (.named tmp) (.bot τ)) (shift ρ) σ φ π_s) where
  locUnique ρ' q q' hl hl' := by
    obtain ⟨q₀, h₀, rfl⟩ := h.loc_bwd hl
    obtain ⟨q₀', h₀', rfl⟩ := h.loc_bwd hl'
    rw [h.sep.locUnique _ _ _ h₀ h₀']
  inPlace ρa ρb q Pi va vb hla hlb hra hrb hca hcb := by
    obtain ⟨q₀, h₀, hq₀⟩ := h.loc_bwd hla
    obtain ⟨q₁, h₁, hq₁⟩ := h.loc_bwd hlb
    obtain ⟨ua, hua, haga⟩ := h.base.hbwd _ _ hra
    obtain ⟨ub, hub, hagb⟩ := h.base.hbwd _ _ hrb
    have hca₀ := haga.concreteCell hca
    have hcb₀ := hagb.concreteCell hcb
    by_cases hza : swp ρ ρa = ⟨0, []⟩
    · rw [hza, gq_zero] at hq₀
      subst hq₀
      have hρa := swp_eq_zero hza
      by_cases hzb : swp ρ ρb = ⟨0, []⟩
      · rw [hzb, gq_zero] at hq₁
        rw [hρa, swp_eq_zero hzb, projs_append_nil hq₁]
        exact .base rfl rfl
      by_cases hrb : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρb)
      · obtain ⟨Y, rfl⟩ := h.reg_loc hrb h₁
        rw [gq_reg hzb hrb, mvq_append] at hq₁
        exact (h.hπφ (congrArg Path.id_block hq₁)).elim
      · rw [gq_not hzb hrb] at hq₁
        rw [← hq₁] at h₁
        exact (hrb (h.owned h₁ hub hcb₀)).elim
    by_cases hra' : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρa)
    · obtain ⟨Ya, rfl⟩ := h.reg_loc hra' h₀
      rw [gq_reg hza hra', mvq_append] at hq₀
      subst hq₀
      by_cases hzb : swp ρ ρb = ⟨0, []⟩
      · rw [hzb, gq_zero] at hq₁
        exact (h.hπφ (congrArg Path.id_block hq₁).symm).elim
      by_cases hrb : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρb)
      · obtain ⟨Yb, rfl⟩ := h.reg_loc hrb h₁
        rw [gq_reg hzb hrb, mvq_append] at hq₁
        have hY : Yb = Ya ++ Pi := (congrArg Path.projs hq₁).symm
        subst hY
        rw [← PPath.append_assoc] at h₁
        have hold := h.sep.inPlace _ _ _ Pi _ _ h₀ h₁ hua hub hca₀ hcb₀
        have := h.inPlace_reg hold hra'
        rwa [swp_swp, swp_swp] at this
      · rw [gq_not hzb hrb] at hq₁
        exact (h.blk_ne h₁ hzb (congrArg Path.id_block hq₁).symm).elim
    · rw [gq_not hza hra'] at hq₀
      subst hq₀
      by_cases hzb : swp ρ ρb = ⟨0, []⟩
      · rw [hzb, gq_zero] at hq₁
        have hρb := swp_eq_zero hzb
        obtain ⟨c, xc, hin, hrc, hcc, hlc⟩ := Loc.concreteRoot h.env h.sep h.σl _ h.hπ h.hd
        rw [← hq₁] at hlc
        have hold := h.sep.inPlace _ _ _ Pi _ _ h₀ hlc hua hrc hca₀ hcc
        obtain ⟨P₁, P₂, h₁', h₂', hP⟩ := h.inPlace_split hold hra' hin.zchain
        have hP₂ : P₂ = [] := by
          have hl₂ := InPlace.loc h.sep h.σl h₂' h.hπ
          rw [← hq₁, PPath.append_assoc] at hl₂
          have := h.sep.locUnique _ _ _ hl₂ hlc
          have h3 := congrArg (fun r : Path => r.projs.length) this
          change (q.projs ++ (Pi ++ P₂)).length = (q.projs ++ Pi).length at h3
          simp only [List.length_append] at h3
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hP₂
        rw [List.append_nil] at hP
        subst hP
        have := (h.inPlace_out h₁' hra').2 rfl
        rwa [swp_swp, ← hρb] at this
      by_cases hrb : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρb)
      · obtain ⟨Yb, rfl⟩ := h.reg_loc hrb h₁
        rw [gq_reg hzb hrb, mvq_append] at hq₁
        exact (h.blk_ne h₀ hza (congrArg Path.id_block hq₁)).elim
      · rw [gq_not hzb hrb] at hq₁
        rw [← hq₁] at h₁
        have hold := h.sep.inPlace _ _ _ Pi _ _ h₀ h₁ hua hub hca₀ hcb₀
        have := (h.inPlace_out hold hra').1 hrb
        rwa [swp_swp, swp_swp] at this
  boxFresh b i x hb hm := h.sep.boxFresh b i x hb hm
  blocksDistinct := h.sep.blocksDistinct

end MSetup

end MoveSep2

theorem WBase.bwdRoot {Ω₁ Ω₂ : LLBC.Env} {tmp : String} {b₀ : LLBC.Binder} {ρ : LLBC.Path}
    {v v_dest : LLBC.Value} (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) {ρ' : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead (Ω₂.cons b₀ v_dest) ρ' u) :
    ∃ u₀, LLBC.EnvRead (Ω₁.cons (.named tmp) v) (swp ρ ρ') u₀ ∧
      SkelRoot (WRel v_dest v) u₀ u := by
  rcases h.bw hr with ⟨X, rfl, hX⟩ | ⟨X, rfl, hX⟩ | ⟨ρ₁, rfl, hnp, u₀, hu₀, hroot⟩
  · rw [swp_zero, ← shift_append]
    exact ⟨u, (h.hd.append hX).shift, .refl rfl⟩
  · rw [swp_below]
    exact ⟨u, EnvRead.cons_zero.mpr hX, .refl rfl⟩
  · rw [swp_shift_of_not hnp]
    exact ⟨u₀, hu₀.shift, hroot⟩

section MoveRel

variable {Ω Ω' : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {τ : BC.Value} {v : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π_s : Path} {H : Heap} {v_l : Value}

namespace MSetup

variable (h : MSetup D Ω Ω' tmp ρ τ v Ω_l σ φ π_s)
include h

/-- The local conditions of the moved state at every reached location. -/
theorem localOK
    (hrel0 : ∀ n, EnvRel D H (Ω.cons (.named tmp) (.bot τ)) σ n (.binding tmp φ :: Ω_l)
      (Ω.cons (.named tmp) (.bot τ)))
    (hHφ : HeapRead H ⟨φ, []⟩ v_l) (hHπ : HeapRead H π_s v_l)
    (hreach0 : Reach (Ω.cons (.named tmp) (.bot τ)) (shift ρ)) (ρ' : LLBC.Path) (q : Path)
    (hr : Reach (Ω'.cons (.named tmp) v) ρ')
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω'.cons (.named tmp) v)
      (mvσ (Ω.cons (.named tmp) (.bot τ)) (shift ρ) σ φ π_s) ρ' q) :
    ∃ v_r x, LLBC.EnvRead (Ω'.cons (.named tmp) v) ρ' v_r ∧ HeapRead H q x ∧
      LocalOK D H (Ω'.cons (.named tmp) v) (mvσ (Ω.cons (.named tmp) (.bot τ)) (shift ρ) σ φ π_s)
        q x v_r := by
  obtain ⟨q₀, hl₀, rfl⟩ := h.loc_bwd hl
  have hr₀ := h.base.reach_bwd (fun _ _ => hreach0) hr
  obtain ⟨u₀, x_l, hu₀, hx, hok, _⟩ := Reach.localOK h.env h.sep hrel0 hr₀ hl₀
  obtain ⟨u, hu⟩ := hr.read
  obtain ⟨u₀', hu₀', hroot⟩ := h.base.bwdRoot hu
  cases LLBC.EnvRead.deterministic hu₀' hu₀
  have hlay : LayRel D u₀ u := Skel.layRel (NoNode.nodeStep D) h.base.hjl hroot.toSkel
  have hR : ∀ w, WRel v (.bot τ) w w := fun _ => .refl rfl
  have key : ∀ q', (∀ ℓ, loan u₀ = some ℓ → σ.loan ℓ = some q₀ →
      (mvσ (Ω.cons (.named tmp) (.bot τ)) (shift ρ) σ φ π_s).loan ℓ = some q') →
      LocalOK D H (Ω'.cons (.named tmp) v) (mvσ (Ω.cons (.named tmp) (.bot τ)) (shift ρ) σ φ π_s)
        q' x_l u := by
    intro q' hσq
    refine hok.transportPL hroot hlay (PLayRel.refl _) (fun _ _ _ _ => rfl)
      (fun vs _ he => ⟨vs, he, rfl⟩) (fun _ _ _ vs _ he => ⟨vs, he, rfl⟩) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) hσq (fun ℓ π' _ hb hp _ => by rw [mvσ_not (h.not_regLoan_borrow hu₀ hb)]; exact hp)
      (fun _ _ hb => hb) ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ _ _ hh => ⟨_, hh⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ hh => ⟨_, hh, PLayRel.refl _⟩)
      (fun _ _ _ _ _ _ _ _ hh => ⟨_, hh, PLayRel.refl _⟩)
      (fun _ _ _ _ _ _ _ _ hh => ⟨_, hh, PLayRel.refl _⟩) (fun _ _ _ _ _ _ _ _ hh => ⟨_, hh⟩)
    · intro ℓ τ' ρ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.base.fw hb
      obtain ⟨u', hu', _⟩ := hroot'.mutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, hw'⟩
    · intro ℓ τ' ρ_b τ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.base.fw hb
      obtain ⟨u', hu', _⟩ := hroot'.cyclicMutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ τ' ρ_l w τ_f _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.base.fw hl'
      obtain ⟨u', hu', _⟩ := hroot'.resLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ τ' ρ_l τ_f w _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.base.fw hl'
      obtain ⟨u', hu', _⟩ := hroot'.cyclicResLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ τ' ρ_l w _ hsl
      obtain ⟨w₀, hw₀, hag⟩ := h.base.hbwd _ _ hsl
      obtain ⟨y, hy, _⟩ := hag.shrLoan
      subst hy
      exact ⟨_, _, hw₀⟩
  by_cases hz : swp ρ ρ' = ⟨0, []⟩
  · rw [hz] at hl₀ hu₀
    rw [hz, gq_zero]
    cases h.root_loc hl₀
    cases HeapRead.deterministic hx hHφ
    refine ⟨u, v_l, hu, hHπ, key π_s fun ℓ hℓ _ => ?_⟩
    rw [LLBC.EnvRead.deterministic hu₀ (root_read Ω tmp (.bot τ))] at hℓ
    cases hℓ
  by_cases hreg : MReg (Ω.cons (.named tmp) (.bot τ)) (shift ρ) (swp ρ ρ')
  · obtain ⟨Y, rfl⟩ := h.reg_loc hreg hl₀
    rw [gq_reg hz hreg, mvq_append]
    have hY : Read v_l Y x_l := HeapRead.below hHπ hx
    refine ⟨u, x_l, hu, HeapRead.append hHφ hY, key _ fun ℓ hℓ hp => ?_⟩
    rw [mvσ_reg ⟨_, _, hreg, hu₀, hℓ⟩, hp, Option.map_some, mvq_append]
  · rw [gq_not hz hreg]
    refine ⟨u, x_l, hu, hx, key q₀ fun ℓ hℓ hp => ?_⟩
    have hnr : ¬ RegLoan (Ω.cons (.named tmp) (.bot τ)) (shift ρ) ℓ := by
      rintro ⟨m, x', hm, hx', hxl⟩
      have he := h.env.loanUnique _ _ _ _ _ hx' hu₀ hxl hℓ
      subst he
      exact hreg hm
    rw [mvσ_not hnr]
    exact hp

/-- The relation of the moved state. -/
theorem envRel (henv' : EnvInv D (Ω'.cons (.named tmp) v))
    (hrel0 : ∀ n, EnvRel D H (Ω.cons (.named tmp) (.bot τ)) σ n (.binding tmp φ :: Ω_l)
      (Ω.cons (.named tmp) (.bot τ)))
    (hHφ : HeapRead H ⟨φ, []⟩ v_l) (hHπ : HeapRead H π_s v_l)
    (hreach0 : Reach (Ω.cons (.named tmp) (.bot τ)) (shift ρ)) :
    ∀ n, EnvRel D H (Ω'.cons (.named tmp) v)
      (mvσ (Ω.cons (.named tmp) (.bot τ)) (shift ρ) σ φ π_s) n (.binding tmp φ :: Ω_l)
      (Ω'.cons (.named tmp) v) := by
  have hal : Aligned Ω_l Ω.elems := ((hrel0 1).aligned).uncons
  exact EnvRel.ofLocal henv'
    (.binder (hal.ofSkel (EnvWrite.skel h.base.hd h.base.w (.jump ⟨rfl, rfl⟩) :
      EnvSkel NoNode (WJ v (.bot τ)) Ω Ω')) rfl rfl)
    (fun ρ' q hr hl => h.localOK hrel0 hHφ hHπ hreach0 ρ' q hr hl)

end MSetup

end MoveRel

/-- In the pushed state, the root `⊥` has no location below it. -/
theorem loc_zero_bot {Ω : LLBC.Env} {Ω_l : Env} {σ : IdSubst} {tmp : String} {φ : BlockId}
    {τ : BC.Value} {X : LLBC.PathElems} {q : Path}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) (.bot τ)) σ ⟨0, X⟩ q) : X = [] := by
  have hz : ∀ {P : LLBC.PathElems} {x : LLBC.Value},
      LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) ⟨0, P⟩ x → x = .bot τ :=
    fun hr => (read_bot_inv (EnvRead.cons_zero.mp hr)).2
  cases hl with
  | binder _ hρ _ =>
      cases hρ
      rfl
  | loan hread hloan _ =>
      rw [hz hread] at hloan
      cases hloan
  | @mutBorrow ρ_b _ _ _ _ hread _ hρ =>
      obtain ⟨i, P⟩ := ρ_b
      cases hρ
      cases hz hread
  | @cyclicMutBorrow ρ_b _ _ _ _ _ hread _ hρ =>
      obtain ⟨i, P⟩ := ρ_b
      cases hρ
      cases hz hread
  | @box ρ_b _ _ _ _ _ hread _ hρ _ =>
      obtain ⟨i, P⟩ := ρ_b
      cases hρ
      cases hz hread
  | @field ρ₁ _ _ _ _ _ _ hread hf hρ _ =>
      obtain ⟨i, P⟩ := ρ₁
      cases hρ
      rw [hz hread] at hf
      exact (not_hasField_bot hf).elim
  | @transparentLoan ρ₁ _ _ _ _ hread ht hρ =>
      obtain ⟨i, P⟩ := ρ₁
      cases hρ
      rw [hz hread] at ht
      exact (not_transparentLoan_bot ht).elim

theorem VInv.move {S : State} {tmp : String} {Hv : Heap} {Ω_p : Env} {Ω : LLBC.Env}
    (h : VInv D S tmp Hv Ω_p Ω) {σ : IdSubst} (hn : NInv D Hv (Ω_p ++ S.env) Ω σ)
    {ρ : LLBC.Path} {π_s : Path} {v : LLBC.Value} {v_l : Value} {τ : BC.Value}
    {Ω' : LLBC.Env} (hr : LLBC.EnvRead Ω ρ v) (hreach : Reach Ω ρ)
    (hloc : Loc (Ω_p ++ S.env) Ω σ ρ π_s) (hvl : HeapRead Hv π_s v_l)
    (hmv : LLBC.Moveable Ω v) (hc : v.Compatible D τ) (hw : LLBC.EnvWrite Ω ρ (.bot τ) Ω') :
    ∃ φ, φ ∉ Hv.dom ∧
      VInv D S tmp (Hv.update φ (.value v_l)) (.binding tmp φ :: Ω_p) (Ω'.cons (.named tmp) v) := by
  obtain ⟨v_r, x, hx_r, hx_h, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel hreach hloc
  cases LLBC.EnvRead.deterministic hx_r hr
  cases HeapRead.deterministic hx_h hvl
  obtain ⟨τ_v, hτv, hcτ⟩ := hc
  obtain ⟨τ_l, τ_r, hl1, hr1, hc1⟩ := hok.1
  have hτv' : v.layout D = some τ_v := hτv
  rw [hτv'] at hr1
  cases hr1
  have hcl : v_l.Compatible D τ := ⟨τ_l, hl1, .trans hc1 hcτ⟩
  have hbl : (LLBC.Value.bot τ).layout D = some τ := by simp [LLBC.Value.layout]
  have hlc : LayoutCompat D v_l (.bot τ) := ⟨τ_l, τ, hl1, hbl, .trans hc1 hcτ⟩
  obtain ⟨φ, hφ⟩ := fresh_block Hv.dom
  have hwf : LayoutWf D (.bot τ) := .intro ⟨τ, hbl⟩ (fun _ hm => by cases hm) trivial
  obtain ⟨henv0, hsep0, hrel0⟩ := NInv.push (tmp := tmp) hn hφ (.bot rfl) hwf
    (.bottom rfl rfl hcl hlc) (fun _ _ _ hX => by cases (read_bot_inv hX).2)
    (fun _ _ _ hX => by cases (read_bot_inv hX).2)
  have hσl0 : ∀ m q X ℓ, Loc (.binding tmp φ :: (Ω_p ++ S.env)) (Ω.cons (.named tmp) (.bot τ)) σ
      m q → LLBC.EnvRead (Ω.cons (.named tmp) (.bot τ)) m X → loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p := by
    intro m q X ℓ hl hX hℓ
    rcases Loc.push_cases (.bot rfl) hl with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [(read_bot_inv (EnvRead.cons_zero.mp hX)).2] at hℓ
      cases hℓ
    · exact hn.σl _ _ _ _ h₀ hX.unshift hℓ
  have hblk : ∀ m q, Loc (.binding tmp φ :: (Ω_p ++ S.env)) (Ω.cons (.named tmp) (.bot τ)) σ
      m q → q.id_block = φ → m = ⟨0, []⟩ := by
    intro m q hl hq
    rcases Loc.push_cases (.bot rfl) hl with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [loc_zero_bot hl]
    · exact absurd (hq ▸ hn.dom _ _ h₀) hφ
  have hb : WBase D Ω Ω' tmp (.named tmp) ρ (.bot τ) v :=
    ⟨henv0, hr, ⟨τ, τ_v, hbl, hτv, .symm hcτ⟩, hw⟩
  have hM : MSetup D Ω Ω' tmp ρ τ v (Ω_p ++ S.env) σ φ π_s :=
    ⟨hb, hsep0, hσl0, hloc.consShift, hblk, Moveable.consBot hmv⟩
  have henv' := hb.envInv (hb.acyclic hsep0 hσl0 hloc.consShift hM.hπφ)
  have hHφ : HeapRead (Hv.update φ (.value v_l)) ⟨φ, []⟩ v_l :=
    .base rfl (Heap.lookup_update_self _ _ _) (.empty rfl rfl)
  have hrel' := hM.envRel henv' hrel0 hHφ (hvl.update_fresh hφ) hreach.consShift
  have hφS : φ ∉ S.heap.dom := fun hm => hφ (h.mem_dom hm)
  refine ⟨φ, hφ, ⟨h.closed, fun i hi => ?_, fun x i hm => ?_, fun hm => ?_, fun i hi => ?_,
    fun i w' hw' => ?_, henv', _, hM.separated, hrel'⟩⟩
  · rw [Heap.lookup_update_ne _ _ (fun he : i = φ => hφS (he ▸ hi))]
    exact h.ext i hi
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨rfl, hφS, Heap.mem_dom_update.mpr (.inl rfl)⟩
    · obtain ⟨hx, hi, hd⟩ := h.pend x i hm
      exact ⟨hx, hi, Heap.mem_dom_update.mpr (.inr hd)⟩
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact h.noFrame hm
  · rcases Heap.mem_dom_update.mp hi with rfl | hi
    · exact .inr ⟨tmp, List.mem_cons_self ..⟩
    · rcases h.dom i hi with hs | ⟨x, hx⟩
      · exact .inl hs
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx⟩
  · by_cases hi : i = φ
    · subst hi
      rw [Heap.lookup_update_self] at hw'
      cases hw'
      cases hvl with
      | base hq hlk hrd =>
          subst hq
          exact (Read.ids_subset hrd).trans (h.vals _ _ hlk)
    · rw [Heap.lookup_update_ne _ _ hi] at hw'
      exact h.vals i w' hw'

end BorrowCheck.PL.Sim

end
