module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeaderNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks

/-!
# BC headers across a write (KI-d)

The header-transport lemma of R27.11.2 item 2: a write at the position `π` keeps the BC header
(`Env.BCHeaderAt`) of every position not strictly below `π`, provided the written node is not an
unanchored folded value (a folded header would be re-read from its declared field types) and the
BC view of the visible positions at or above `π` is kept (the write is below a header barrier).
w2's `EnvWrite.bcHeaderAt_iff` covers the disjoint positions only. Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A path is not strictly below one of its strict extensions' prefixes: a strict prefix of `π`
    is not of the form `π ++ e :: S`. -/
theorem Path.not_below_of_prefix {π ρ : Path} {S : PathElems} (h : π = ρ ++ S) :
    ∀ (e : PathElem) (S' : PathElems), ρ ≠ π ++ (e :: S') := by
  intro e S' h'
  have h1 := congrArg (fun p : Path => p.projs.length) h
  have h2 := congrArg (fun p : Path => p.projs.length) h'
  simp only [Path.append_projs, List.length_append, List.length_cons] at h1 h2
  omega

/-- The folded BC header of `ρ` read from the declared field types of the unanchored folded value
    at `π` (the `folded` constructor of `Env.BCHeaderAt` with `π_f = π`): the headers a write of a
    folded value at `π` may change. -/
def Env.FoldedHeaderFrom (D : BC.DeclCtx) (Ω : Env) (π ρ : Path) (β : Option Lifetime)
    (P C : BC.Value) : Prop :=
  ∃ (k : Nat) (R : BC.PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Value) (τs : List BC.Value) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (v : Value) (T_d : BC.TypeDecl) (τf : BC.Value),
    ρ.pos = π.pos ∧ ρ.projs = π.projs ++ .field k :: R.toLLBCA ∧
    Ω.VisibleUpToFoldedInBinding π ∧
    EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some v ∧
    v.VisibleAlong R.toLLBCA ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypes n αs τs (ηs.map some))[k]? = some τf ∧
    BC.Value.StructAt τf R (.mutBorrow β P C)

/-- **BC headers across a write, at positions not strictly below it** (R27.11.2 item 2): a write
    of `nv` at `π` keeps the BC header of a position `ρ` not strictly below `π`, but for a folded
    header read from `nv`'s own declared field types (`Env.FoldedHeaderFrom`), when the visible
    positions at or above `π` keep their BC view (`hvis`). A visible
    header is read at a position visible in its binding, which the write keeps
    (`EnvWrite.visibleInBinding_iff`), at or above `π` or disjoint from it. A folded header is read
    from the declared field types of a folded value at `π_f`, which is disjoint from `π` or
    strictly above it (the write keeps its header data, `Write.adt_target_inv`, and the
    visibility of the field below it, `Write.visibleAlong_iff`). -/
theorem Env.BCHeaderAt.of_write_core {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω')
    (hvis : ∀ ρ' v', Ω'.VisibleInBinding ρ' → (ρ' = π ∨ ∃ S : PathElems, S ≠ [] ∧ π = ρ' ++ S) →
      EnvRead Ω' ρ' v' → ∃ v, EnvRead Ω ρ' v ∧ v.toBC = v'.toBC)
    {ρ : Path} (hρ : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S))
    {β : Option Lifetime} {P C : BC.Value} (h : Ω'.BCHeaderAt D ρ β P C) :
    Ω.BCHeaderAt D ρ β P C ∨ Env.FoldedHeaderFrom D Ω' π ρ β P C := by
  cases h with
  | visible hv hr' hto =>
      have hv₀ := (hw.visibleInBinding_iff ρ hρ).mp hv
      rcases hw.read_cases hr' with ⟨-, hr₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, old, hold, -⟩
      · exact .inl (.visible hv₀ hr₀ hto)
      · cases S with
        | nil =>
            have hπ : π ++ ([] : PathElems) = π := by
              obtain ⟨p, q⟩ := π
              show (⟨p, q ++ []⟩ : Path) = ⟨p, q⟩
              simp
            obtain ⟨v, hv', he⟩ := hvis _ _ hv (.inl hπ) hr'
            exact .inl (.visible hv₀ hv' (he.trans hto))
        | cons e S => exact absurd rfl (hρ e S)
      · obtain ⟨v, hv', he⟩ := hvis _ _ hv (.inr ⟨S, hSne, hS⟩) hr'
        exact .inl (.visible hv₀ hv' (he.trans hto))
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hrf hk hvisR hd hτf hst =>
      -- `π_f` is not strictly below `π` (else `ρ` would be)
      have hf_nb : ∀ (e : PathElem) (S : PathElems), π_f ≠ π ++ (e :: S) := by
        intro e S h
        apply hρ e (S ++ .field k :: BC.PathElems.toLLBCA R)
        obtain ⟨ρp, ρs⟩ := ρ
        obtain ⟨fp, fs⟩ := π_f
        obtain ⟨pp, ps⟩ := π
        have h1 : fp = pp := congrArg Path.pos h
        have h2 : fs = ps ++ e :: S := congrArg Path.projs h
        change ρp = fp at hpos
        change ρs = fs ++ .field k :: BC.PathElems.toLLBCA R at hprojs
        subst h1 h2 hpos hprojs
        show (⟨ρp, (ps ++ e :: S) ++ .field k :: BC.PathElems.toLLBCA R⟩ : Path) =
          ⟨ρp, ps ++ e :: (S ++ .field k :: BC.PathElems.toLLBCA R)⟩
        simp
      have hvf₀ := (hw.visibleUpToFoldedInBinding_iff π_f hf_nb).mp hvf
      rcases hw.read_cases hrf with ⟨-, hr₀⟩ | ⟨S, hS, hn⟩ | ⟨S, hS, hSne, old, hold, hW⟩
      · exact .inl (.folded hpos hprojs hvf₀ hr₀ hk hvisR hd hτf hst)
      · cases S with
        | nil =>
            obtain rfl := Read.det hn (.base rfl rfl)
            have hS' : π_f = π := by
              rw [hS]
              obtain ⟨p, q⟩ := π
              show (⟨p, q ++ []⟩ : Path) = ⟨p, q⟩
              simp
            subst hS'
            exact .inr ⟨k, R, T, n, αs, θ₀, τs, vs, ηs, φ, v, T_d, τf, hpos, hprojs, hvf, hrf, hk,
              hvisR, hd, hτf, hst⟩
        | cons e S => exact absurd hS (hf_nb e S)
      · cases hW with
        | base hP => exact absurd hP hSne
        | @fieldAdt v₁ v_n out υ_f υ' T' n' cons' αs' τs' υs' ηs' ζ' φ' f projs Pi hv₁ hf hP
            hout hwυ =>
            subst hv₁
            simp only [Value.adt.injEq] at hout
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hout
            subst hP
            by_cases hkf : k = f
            · subst hkf
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hk
              cases hk
              -- `R` is not strictly below the written position inside the field
              have hR : ∀ e S', BC.PathElems.toLLBCA R ≠ Pi ++ e :: S' := by
                intro e S' hRe
                apply hρ e S'
                obtain ⟨ρp, ρs⟩ := ρ
                obtain ⟨fp, fs⟩ := π_f
                obtain ⟨pp, ps⟩ := π
                have h1 : pp = fp := congrArg Path.pos hS
                have h2 : ps = fs ++ .field k :: Pi := congrArg Path.projs hS
                change ρp = fp at hpos
                change ρs = fs ++ .field k :: BC.PathElems.toLLBCA R at hprojs
                subst h1 h2 hpos hprojs
                rw [hRe]
                show (⟨_, fs ++ .field k :: (Pi ++ e :: S')⟩ : Path) =
                  ⟨_, (fs ++ .field k :: Pi) ++ e :: S'⟩
                simp
              exact .inl (.folded hpos hprojs hvf₀ hold hf ((hwυ.visibleAlong_iff _ hR).mp hvisR) hd
                hτf hst)
            · rw [List.getElem?_set_ne (Ne.symm hkf)] at hk
              exact .inl (.folded hpos hprojs hvf₀ hold hk hvisR hd hτf hst)
        | _ => simp_all

/-- **BC headers across a write, at positions not strictly below it** (R27.11.2 item 2;
    `Env.BCHeaderAt.of_write_core`), when the written node is not an unanchored folded value. -/
theorem Env.BCHeaderAt.of_write {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω')
    (hnf : ∀ T n αs θ₀ τs vs ηs φ, nv ≠ .adt T n false (some (αs, θ₀)) τs vs ηs none φ)
    (hvis : ∀ ρ' v', Ω'.VisibleInBinding ρ' → (ρ' = π ∨ ∃ S : PathElems, S ≠ [] ∧ π = ρ' ++ S) →
      EnvRead Ω' ρ' v' → ∃ v, EnvRead Ω ρ' v ∧ v.toBC = v'.toBC)
    {ρ : Path} (hρ : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S))
    {β : Option Lifetime} {P C : BC.Value} (h : Ω'.BCHeaderAt D ρ β P C) :
    Ω.BCHeaderAt D ρ β P C := by
  rcases Env.BCHeaderAt.of_write_core hw hvis hρ h with h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
      -, -, -, hr, -⟩
  · exact h
  · obtain ⟨π₀, π₁⟩ := π
    cases EnvRead.det hr hw.read_written
    exact absurd rfl (hnf _ _ _ _ _ _ _ _)

/-- An activated reserved node is a header barrier, before and after its content is set. -/
theorem Value.actStored_headerBarrier {u : Value} {τ : BC.Value} (h : u.actStored = some τ)
    (c' : Value) : u.HeaderBarrier ∧ (u.actSet c').HeaderBarrier := by
  cases u with
  | activatedResBorrow =>
      exact ⟨Value.HeaderBarrier.activatedResBorrow, Value.HeaderBarrier.activatedResBorrow⟩
  | activatedResLoan =>
      exact ⟨Value.HeaderBarrier.activatedResLoan, Value.HeaderBarrier.activatedResLoan⟩
  | _ => simp [Value.actStored] at h

/-- A write below a header barrier keeps the BC view of the root (as
    `Write.toBC_below_barrier` of `Demote.lean`, which is above this file). -/
private theorem write_toBC_below_barrier {root out K new : Value} {Q P : PathElems}
    {e₀ : PathElem} (hK : Read root Q K) (hKb : K.HeaderBarrier)
    (hw : Write root (Q ++ e₀ :: P) new out) : out.toBC = root.toBC := by
  obtain ⟨K₀, K₀', hrK, hwK, hwo⟩ := Write.split hw
  cases Read.det hrK hK
  obtain ⟨-, K₁', -, -, hwK₁⟩ := Write.split (π₀ := [e₀]) (π₁ := P) hwK
  exact Write.toBC_congr hwo hrK (Write.toBC_container hKb.1 hwK₁)

/-- **A write below a header barrier keeps the BC view of the visible positions at or above it**:
    in the binding `i`, below the barrier `K` read at `Q` (written as the barrier `K'`), a write at
    `Q ++ e₀ :: P` keeps the BC view of every position visible in its binding at or above the
    written one (those are at or above `Q`, since nothing below a barrier is visible). The `hvis` premise of `Env.BCHeaderAt.of_write`. -/
theorem Env.visAbove_of_barrier {Ω : Env} {i : Nat} {b : BC.Binder} {root out K K' nv : Value}
    {Q P : PathElems} {e₀ : PathElem} (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q K) (hKb : K.HeaderBarrier) (hK'b : K'.HeaderBarrier)
    (hwK : Write root Q K' out) (hwAll : Write root (Q ++ e₀ :: P) nv out) :
    ∀ ρ' v', (Ω.update i out).VisibleInBinding ρ' →
      (ρ' = ⟨i, Q ++ e₀ :: P⟩ ∨ ∃ S : PathElems, S ≠ [] ∧ (⟨i, Q ++ e₀ :: P⟩ : Path) = ρ' ++ S) →
      EnvRead (Ω.update i out) ρ' v' → ∃ v, EnvRead Ω ρ' v ∧ v.toBC = v'.toBC := by
  intro ρ' v' hv hρ' hr'
  obtain ⟨ρp, ρs⟩ := ρ'
  have hpos : ρp = i ∧ ∃ S : PathElems, Q ++ e₀ :: P = ρs ++ S := by
    rcases hρ' with h | ⟨S, -, h⟩
    · exact ⟨congrArg Path.pos h, [], by simpa using (congrArg Path.projs h).symm⟩
    · exact ⟨(congrArg Path.pos h).symm, S, congrArg Path.projs h⟩
  obtain ⟨rfl, S, hS⟩ := hpos
  have hget' : (Ω.update ρp out).bindings[ρp]? = some (b, out) := by
    rw [Env.bindings_update Ω ρp out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl : Ω.lookup ρp = some root := by simp [Env.lookup, hget]
  have hl' : (Ω.update ρp out).lookup ρp = some out := by simp [Env.lookup, hget']
  obtain ⟨b', u, hbu, hva⟩ := hv
  change (Ω.update ρp out).bindings[ρp]? = some (b', u) at hbu
  rw [hget'] at hbu
  simp only [Option.some.injEq, Prod.mk.injEq] at hbu
  obtain ⟨-, rfl⟩ := hbu
  change out.VisibleAlong ρs at hva
  have hro : Read out ρs v' := by
    cases hr' with
    | base hl₁ hr₁ =>
        change (Ω.update ρp out).lookup ρp = some _ at hl₁
        rw [hl'] at hl₁
        cases hl₁
        exact hr₁
  have hcase : (∃ c, Q = ρs ++ c) ∨ ∃ a', ρs = Q ++ e₀ :: a' := by
    rcases List.append_eq_append_iff.mp hS with ⟨a, hQ, hrest⟩ | ⟨c, hρ, -⟩
    · cases a with
      | nil => exact .inl ⟨[], by simpa using hQ.symm⟩
      | cons a₀ a' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, -⟩ := hrest
          exact .inr ⟨a', hQ⟩
    · exact .inl ⟨c, hρ⟩
  rcases hcase with ⟨c, rfl⟩ | ⟨a', rfl⟩
  · -- `ρs` is a prefix of `Q`
    obtain ⟨v₀, v₀', hrv, hwv, hwo⟩ := Write.split (π₀ := ρs) (π₁ := c ++ e₀ :: P)
      (by simpa using hwAll)
    obtain ⟨K₀, hK₀, hKc⟩ := Read.split hrK
    obtain rfl := Read.det hK₀ hrv
    obtain rfl := Read.det hro (Write.readback hwo)
    exact ⟨K₀, .base hl hK₀, (write_toBC_below_barrier hKc hKb hwv).symm⟩
  · -- `ρs` extends past `Q`: it enters the barrier, where nothing is visible
    exact absurd (Value.visibleAlong_append_read hva (Write.readback hwK)) (hK'b.2 e₀ a')

/-- **BC headers across a write of a node with the same fold data, at positions strictly below
    it**: a node written in place of one with the same children, entered by the visible, the
    visible up to folded paths only where the old one is (`Value.SameFold`), keeps the BC header of
    every position strictly below it, but for a folded header read from the written node's own
    declared field types (`Env.FoldedHeaderFrom`). -/
theorem Env.BCHeaderAt.of_write_below {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path} {old nv : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nv Ω') (hs : old.SameFold nv)
    {e : PathElem} {S : PathElems} {β : Option Lifetime} {P C : BC.Value}
    (h : Ω'.BCHeaderAt D (π ++ (e :: S)) β P C) :
    Ω.BCHeaderAt D (π ++ (e :: S)) β P C ∨ Env.FoldedHeaderFrom D Ω' π (π ++ (e :: S)) β P C := by
  obtain ⟨b₀, r, out, hb, hb', hW⟩ := hw.binding_cases
  have hrr : Read r π.projs old := by
    cases hr with
    | base hl hrd =>
        unfold Env.lookup at hl
        rw [hb] at hl
        cases hl
        exact hrd
  have hro : Read out π.projs nv := Write.readback hW
  have hnb : ∀ e' S', π.projs ≠ π.projs ++ e' :: S' := fun e' S' h' => by
    have := congrArg List.length h'
    simp at this
  cases h with
  | visible hv hr' hto =>
      obtain ⟨b, root', hb₁, hva⟩ := hv
      change Ω'.bindings[π.pos]? = some (b, root') at hb₁
      rw [hb'] at hb₁
      simp only [Option.some.injEq, Prod.mk.injEq] at hb₁
      obtain ⟨rfl, rfl⟩ := hb₁
      change out.VisibleAlong (π.projs ++ e :: S) at hva
      obtain ⟨hva₁, hva₂⟩ := (hro.visibleAlong_append (e :: S)).mp hva
      have hv₀ : Ω.VisibleInBinding (π ++ (e :: S)) :=
        ⟨b₀, r, hb, (hrr.visibleAlong_append (e :: S)).mpr
          ⟨(hW.visibleAlong_iff π.projs hnb).mp hva₁, hs.visibleAlong hva₂⟩⟩
      obtain ⟨d, hd, hdr⟩ := EnvRead.split (π₀ := π.projs) (π₁ := e :: S) hr'
      obtain rfl := EnvRead.det hd hw.read_written
      have hr₀ : EnvRead Ω (π ++ (e :: S)) _ :=
        EnvRead.append hr (hs.read.mp hdr)
      exact .inl (.visible hv₀ hr₀ hto)
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hrf hk hvisR hd hτf hst =>
      change π.pos = π_f.pos at hpos
      change π.projs ++ e :: S = π_f.projs ++ .field k :: BC.PathElems.toLLBCA R at hprojs
      rcases hw.read_cases hrf with ⟨hdisj, -⟩ | ⟨T₀, hT₀, hn⟩ | ⟨T₀, hT₀, hTne, old_f, hold, hWf⟩
      · -- disjoint: impossible, both are prefixes of the position
        exfalso
        have h₁ : π.projs <+: π.projs ++ e :: S := List.prefix_append _ _
        have h₂ : π_f.projs <+: π.projs ++ e :: S := by
          rw [hprojs]
          exact List.prefix_append _ _
        rcases List.prefix_or_prefix_of_prefix h₁ h₂ with h' | h'
        · exact hdisj.1 ⟨hpos, h'⟩
        · exact hdisj.2 ⟨hpos.symm, h'⟩
      · cases T₀ with
        | nil =>
            have hπf : π_f = π := by
              rw [hT₀]
              obtain ⟨p, q⟩ := π
              show (⟨p, q ++ []⟩ : Path) = ⟨p, q⟩
              simp
            subst hπf
            exact .inr ⟨k, R, T, n, αs, θ₀, τs, vs, ηs, φ, v, T_d, τf, rfl, hprojs.symm ▸ rfl, hvf,
              hrf, hk, hvisR, hd, hτf, hst⟩
        | cons t T' =>
            -- the folded value is strictly below the written node: read through the old one
            have hpf : π_f.projs = π.projs ++ t :: T' := congrArg Path.projs hT₀
            have hrf₀ : EnvRead Ω π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := by
              have h' := EnvRead.append hr (hs.read.mp hn)
              obtain ⟨fp, fs⟩ := π_f
              change π.pos = fp at hpos
              change fs = π.projs ++ t :: T' at hpf
              subst hpos hpf
              exact h'
            have hvf₀ : Ω.VisibleUpToFoldedInBinding π_f := by
              obtain ⟨b, root', hb₁, hva⟩ := hvf
              change Ω'.bindings[π_f.pos]? = some (b, root') at hb₁
              rw [← hpos, hb'] at hb₁
              simp only [Option.some.injEq, Prod.mk.injEq] at hb₁
              obtain ⟨rfl, rfl⟩ := hb₁
              rw [hpf] at hva
              obtain ⟨hva₁, hva₂⟩ := (Read.visibleAlongUpToFolded_append hro (t :: T')).mp hva
              refine ⟨b₀, r, by rw [← hpos]; exact hb, ?_⟩
              rw [hpf]
              exact (Read.visibleAlongUpToFolded_append hrr (t :: T')).mpr
                ⟨(hW.visibleAlongUpToFolded_iff π.projs hnb).mp hva₁,
                  hs.visibleAlongUpToFolded hva₂⟩
            exact .inl (.folded hpos (by
              change π.projs ++ e :: S = π_f.projs ++ .field k :: BC.PathElems.toLLBCA R
              exact hprojs) hvf₀ hrf₀ hk hvisR hd hτf hst)
      · -- the folded value is strictly above the written node
        have hpf : π.projs = π_f.projs ++ T₀ := congrArg Path.projs hT₀
        cases hWf with
        | base hP => exact absurd hP hTne
        | @fieldAdt v₁ v_n out' υ_f υ' T' n' cons' αs' τs' υs' ηs' ζ' φ' f projs Pi hv₁ hf hP
            hout hwυ =>
            subst hv₁
            simp only [Value.adt.injEq] at hout
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hout
            subst hP
            -- the field of the position is the written one
            have hkf : k = f ∧ BC.PathElems.toLLBCA R = Pi ++ e :: S := by
              rw [hpf] at hprojs
              simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
                List.cons.injEq, PathElem.field.injEq] at hprojs
              exact ⟨hprojs.1.symm, hprojs.2.symm⟩
            obtain ⟨rfl, hR⟩ := hkf
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hk
            cases hk
            have hrυ : Read υ_f Pi old := by
              have hr' : EnvRead Ω ⟨π_f.pos, π_f.projs ++ .field k :: Pi⟩ old := by
                obtain ⟨fp, fs⟩ := π_f
                obtain ⟨pp, ps⟩ := π
                change pp = fp at hpos
                change ps = fs ++ .field k :: Pi at hpf
                subst hpos hpf
                exact hr
              obtain ⟨d, hd', hdr⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hd' hold
              obtain ⟨x, hx, hxr⟩ := Read.cons_iff.mp hdr
              simp only [Value.childAt, hf, Option.some.injEq] at hx
              subst hx
              exact hxr
            have hPinb : ∀ e' S', Pi ≠ Pi ++ e' :: S' := fun e' S' h' => by
              have := congrArg List.length h'
              simp at this
            rw [hR] at hvisR
            obtain ⟨hv₁, hv₂⟩ := ((Write.readback hwυ).visibleAlong_append (e :: S)).mp hvisR
            have hvis₀ : υ_f.VisibleAlong (BC.PathElems.toLLBCA R) := by
              rw [hR]
              exact (hrυ.visibleAlong_append (e :: S)).mpr
                ⟨(hwυ.visibleAlong_iff Pi hPinb).mp hv₁, hs.visibleAlong hv₂⟩
            have hπf_nb : ∀ (e' : PathElem) (S' : PathElems), π_f ≠ π ++ (e' :: S') := by
              intro e' S' h'
              have h1 := congrArg (fun p : Path => p.projs.length) h'
              have h2 := congrArg List.length hpf
              simp only [Path.append_projs, List.length_append, List.length_cons] at h1 h2
              omega
            exact .inl (.folded hpos (by
              change π.projs ++ e :: S = π_f.projs ++ .field k :: BC.PathElems.toLLBCA R
              rw [hpf, hR]
              simp) ((hw.visibleUpToFoldedInBinding_iff π_f hπf_nb).mp hvf) hold hf hvis₀ hd hτf
              hst)
        | _ => simp_all

end BorrowCheck.LLBCA

end
