module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXDrop

@[expose] public section

/-! # The TCP-S kit: `Env.TrackedCrossPromise` across the End run (proof layer)

Round m55A (`reports/bc3-wA-m55.md`; package 3 "K-KIT" and the End-run rows of package 5 "K-END"
of `reports/bc3-design-k11.md`). The twins, for the promise half `Env.TrackedCrossPromise` of
`Env.P3DK`, of the TU-D / landing kit (`TrackedUncrossableD*.lean`, `GiveBackLanding.lean`):

* `Value.TCPBack_m55A`: the value-level pull-back of the promise subjects (an exposed borrow of
  the target with a landing subject in its content is promise-landed, or is the image of one of
  the source whose promise landing carries over);
* `Env.TrackedCrossPromise.of_pointwise_m55A`, `.update_m55A`, `.of_bindingsRel_m55A`: the
  environment forms;
* the value-level pull-backs across the writes of the End run.

Unlike TU-D, `Env.TrackedCrossPromise` has no crossing premise: a write above a borrow can only
make it unexposed (or keep it), a write in its content can only change the subjects and the
promise walk below the write. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### The value-level pull-back -/

/-- **The hiding-chain disjunct reads the chains only**: promise landing carries over to an
    environment with larger chains. -/
theorem Value.PromiseLanded.of_chain_m55A {E E' : Env} {root w : Value} {S X : PathElems}
    {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w τ X a)
    (hC : Env.ChainSubTuD E E') : Value.PromiseLanded D E' root S w τ X a := by
  rcases h with h | h | h | h | ⟨Q, e, R, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · refine .inr (.inr (.inr (.inr ⟨Q, e, R, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩)))
    rcases hη with hη | ⟨η, hη, hc⟩
    · exact .inl hη
    · exact .inr ⟨η, hη, hC a hc⟩

/-- Every value pulls back to itself. -/
theorem Value.TCPBack_m55A.refl {N : Lifetime → Prop} {E E' : Env} (hC : Env.ChainSubTuD E E')
    (v : Value) : Value.TCPBack_m55A D N E E' v v :=
  fun S ℓ _ α τ_p_0 τ_p w X a hm hx hl =>
    .inr ⟨S, ℓ, α, τ_p_0, τ_p, w, X, a, hm, .inl rfl, hx, hl, .inl rfl,
      fun h => h.of_chain_m55A hC⟩

/-! ### The environment forms -/

/-- **TCP-S across a step keeping the frame offsets**: every promise subject of a named binding of
    the target outside the current frame at depth `k`, tracked there, is promise-landed, or pulls
    back to a tracked promise subject of the same binding of the source, untracked against
    `Φ k`, whose promise landing carries over (`hback`). The twin of
    `Env.TrackedUncrossableD.of_pointwise`. -/
theorem Env.TrackedCrossPromise.of_pointwise_m55A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.TrackedCrossPromise D L Φ Ω)
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω)
    (hback : ∀ (k j : Nat) (x : String) (v' : Value), Call.Env.outOffset (k + 1) Ω ≤ j →
      Ω'.bindings[j]? = some (.named x, v') →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value) (X : PathElems) (a : Lifetime), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L Φ k α₀ α → v'.ExposedMB D S → w.LandSubjectAt X a → a ∉ Φ k →
        Value.PromiseLanded D Ω' v' S w τ_p X a ∨
        ∃ (v : Value) (S₀ : PathElems) (ℓ' : LoanId) (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty)
          (w₀ : Value) (X₀ : PathElems) (a₀ : Lifetime), Ω.bindings[j]? = some (.named x, v) ∧
          Read v S₀ (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w₀) ∧ Env.TrackedAtD L Φ k α₀ α' ∧
          v.ExposedMB D S₀ ∧ w₀.LandSubjectAt X₀ a₀ ∧ a₀ ∉ Φ k ∧
          (Value.PromiseLanded D Ω v S₀ w₀ τ₂ X₀ a₀ → Value.PromiseLanded D Ω' v' S w τ_p X a)) :
    Env.TrackedCrossPromise D L Φ Ω' := by
  intro d π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hx hl ha
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  rcases hback d _ x root hj hb π.projs ℓ α₀ α τ_p_0 τ_p w X a hr htr hx hl ha with hP |
      ⟨v, S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hb₀, hr₀, htr₀, hx₀, hl₀, ha₀, hlift⟩
  · exact hP
  · refine hlift (h d ⟨π.pos, S₀⟩ x v ℓ' α₀ α' τ₁ τ₂ w₀ X₀ a₀
      (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ htr₀ hx₀ hl₀ ha₀)
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb₀

/-- The tracking of a pulled-back borrow: the same initial lifetime, the same view or none. -/
theorem Env.TrackedAtD.back_m55A {L Φ : Nat → Finset Lifetime} {k : Nat} {α₀ : Lifetime}
    {α α' : Option Lifetime} (h : Env.TrackedAtD L Φ k α₀ α) (hα : α = α' ∨ α = none) :
    Env.TrackedAtD L Φ k α₀ α' := by
  rcases h with h₀ | ⟨b, rfl, hb, hn⟩
  · exact .inl h₀
  · rcases hα with rfl | hα
    · exact .inr ⟨b, rfl, hb, hn⟩
    · cases hα

/-- The subject lifetime of a pull-back is untracked when the target's is and `N` is. -/
theorem Env.untracked_back_m55A {Φ : Nat → Finset Lifetime} {N : Lifetime → Prop} {k : Nat}
    {a a₀ : Lifetime} (hN : ∀ k b, N b → b ∉ Φ k) (ha : a ∉ Φ k) (h : a₀ = a ∨ N a₀) :
    a₀ ∉ Φ k := by
  rcases h with rfl | h
  · exact ha
  · exact hN k a₀ h

/-- **TCP-S across a pointwise binding relation** keeping the frame shape and the binders, whose
    related values pull back (`hR`), the hiding chains growing (`hC`). The twin of
    `Env.P3D.of_bindingsRel_tuD`. -/
theorem Env.TrackedCrossPromise.of_bindingsRel_m55A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {R : Value → Value → Prop} {N : Lifetime → Prop} (h : Env.TrackedCrossPromise D L Φ Ω)
    (hfr : Ω.frames = Ω'.frames)
    (hrel : List.Forall₂ (fun p p' : Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hR : ∀ v v', R v v' → Value.TCPBack_m55A D N Ω Ω' v v') (hN : ∀ k b, N b → b ∉ Φ k) :
    Env.TrackedCrossPromise D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d hfr
  refine h.of_pointwise_m55A hoff ?_
  intro k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w X a hr htr hx hl ha
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  rcases hR _ _ hRv S ℓ α₀ α τ_p_0 τ_p w X a hr hx hl with hP |
      ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hr₀, hα, hx₀, hl₀, ha₀, hlift⟩
  · exact .inl hP
  · exact .inr ⟨v, S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hsrc, hr₀, htr.back_m55A hα, hx₀, hl₀,
      Env.untracked_back_m55A hN ha ha₀, hlift⟩

/-- **TCP-S across the update of one binding**, given the value-level pull-back of its promise
    subjects (`hback`), the hiding chains of the whole environment growing (`hC`). The twin of
    `Env.P3D.update_tuD`. -/
theorem Env.TrackedCrossPromise.update_m55A {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : Binder} {root out : Value} {N : Lifetime → Prop} (h : Env.TrackedCrossPromise D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hback : Value.TCPBack_m55A D N Ω (Ω.update i out) root out) (hN : ∀ k b, N b → b ∉ Φ k)
    (hC : Env.ChainSubTuD Ω (Ω.update i out)) :
    Env.TrackedCrossPromise D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  refine h.of_pointwise_m55A hoff ?_
  intro k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w X a hr htr hx hl' ha
  rw [hbs] at hb
  by_cases hj : j = i
  · subst hj
    rw [List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hback S ℓ α₀ α τ_p_0 τ_p w X a hr hx hl' with hP |
        ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hr₀, hα, hx₀, hl₀, ha₀, hlift⟩
    · exact .inl hP
    · exact .inr ⟨root, S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hget, hr₀, htr.back_m55A hα, hx₀, hl₀,
        Env.untracked_back_m55A hN ha ha₀, hlift⟩
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    exact .inr ⟨v', S, ℓ, α, τ_p_0, τ_p, w, X, a, hb, hr, htr, hx, hl', ha,
      fun hP => hP.of_chain_m55A hC⟩

/-- **TCP-S across an environment write**, given the value-level pull-back at the written
    binding. -/
theorem Env.TrackedCrossPromise.envWrite_m55A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} {N : Lifetime → Prop} (h : Env.TrackedCrossPromise D L Φ Ω)
    (hw : EnvWrite Ω π x Ω') (hN : ∀ k b, N b → b ∉ Φ k) (hC : Env.ChainSubTuD Ω Ω')
    (hback : ∀ root out, Ω.lookup π.pos = some root → Write root π.projs x out →
      Value.TCPBack_m55A D N Ω Ω' root out) :
    Env.TrackedCrossPromise D L Φ Ω' := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      exact h.update_m55A hget (hback _ _ hl hwr) hN hC

/-- **TCP-S for fewer tracked lifetimes and larger frozen sets.** -/
theorem Env.TrackedCrossPromise.mono_m55A {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedCrossPromise D L Φ Ω) (hl : ∀ k, L' k ⊆ L k) (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.TrackedCrossPromise D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hx hs ha
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr ?_ hx hs fun hm => ha (hΦ k hm)
  rcases htr with ⟨hl₀, hn⟩ | ⟨c, hc, hlc, hn⟩
  · exact .inl ⟨hl k hl₀, fun hm => hn (hΦ k hm)⟩
  · exact .inr ⟨c, hc, hl k hlc, fun hm => hn (hΦ k hm)⟩


/-! ### Value-level pieces across a write -/

/-- A path through a borrow's content is a prefix of another one only through the content. -/
theorem PathElems.prefix_deref_cancel_m55A {S Y X : PathElems}
    (h : S ++ .deref :: Y <+: S ++ .deref :: X) : Y <+: X := by
  obtain ⟨T, hT⟩ := h
  rw [List.append_assoc, List.cons_append] at hT
  exact ⟨T, (List.cons.inj (List.append_cancel_left hT)).2⟩

/-- **The exposure pulls back across a write not at or above the borrow**: the spine by the
    reversed write, `¬ BelowBotD` and `¬ InArlArbContent` by the forward ones. -/
theorem Value.ExposedMB.write_back_m55A {root out x u : Value} {W S : PathElems}
    (h : out.ExposedMB D S) (hw : Write root W x out) (hr : Read root W u) (hW : ¬ W <+: S)
    (hxH : x.HoldsLiveRes → u.HoldsLiveRes := by intro h; simpa [Value.HoldsLiveRes] using h) :
    root.ExposedMB D S :=
  ⟨Value.FoldedSpineAlong.write_tuD h.1 (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩,
    fun hb => h.2.1 (hb.write_nh_m284A hw hr hW hxH), fun hi => h.2.2 (hi.write_tuD hw hW)⟩

/-- `Value.ExposedMB.write_back_m55A` at any write, when the node at the borrow's position is not
    a link (`hS`, the borrow itself; round m292A, replacing the parked
    `write_back_park_m284A`): `Value.BelowBotD.write_res_tuD`, row-free. -/
theorem Value.ExposedMB.write_back_nl_m292A {root out x u : Value} {W S : PathElems}
    (h : out.ExposedMB D S) (hw : Write root W x out) (hr : Read root W u) (hW : ¬ W <+: S)
    (hS : ∃ s, Read root S s ∧ ¬ s.IsLink_m288I) :
    root.ExposedMB D S := by
  have ha₀ : ¬ root.InArlArbContent S := fun hi => h.2.2 (hi.write_tuD hw hW)
  exact ⟨Value.FoldedSpineAlong.write_tuD h.1 (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩,
    fun hb => h.2.1 (hb.write_res_tuD hw hW ha₀ hS), ha₀⟩

/- Round m321A: the named propositions `Env.CoversHolderLink_m316A` and `Env.TcpSlotLive_m316A`
   (round m316A) moved to `Call/Frame/P3DResidue.lean`: they are the second and third parts of the
   row `Env.P3DTransportOpen.outerSlotRobust` (its promise twins), `Env.coversHolderLink_m321A`,
   `Env.tcpSlotLive_m321A`; round m333B: no longer in the row (the End run's arrivals take the
   promise-slot premise `Env.PromSafeAt_m333B`), read only by the parked kit. -/

/-- **A promise's `⊥` walk across an arrival strictly below its end** (round m292A restatement,
    `hPW`): `Value.StructAtD.write_tuD` when the written node holds a live reservation only if the
    replaced one does; `Value.StructAtD.coversHolder_closed_m288I` when the walk's end node is not
    a link; the residue `Env.CoversHolderLink_m316A` otherwise (round m316A: the named
    proposition instead of the parked structure). -/
theorem Value.StructAtD.write_res_m55A {v v' x n : Value} {W P : PathElems} {τ u : BC.Ty}
    (hcov : Env.CoversHolderLink_m316A D)
    (h : Value.StructAtD D true v τ P u) (hw : Write v W x v') (hr : Read v W n)
    (hPW : P <+: W) (hW : ¬ W <+: P) : Value.StructAtD D true v' τ P u := by
  by_cases hxn : x.HoldsLiveRes → n.HoldsLiveRes
  · refine h.write_tuD hw (fun e Y he => hW ⟨e :: Y, he.symm⟩) (fun hWP => ?_)
      (fun _ hx m hm => Read.det hr hm ▸ hxn hx)
    subst hWP
    exact absurd (List.prefix_refl W) hW
  · have hx : x.HoldsLiveRes := Classical.byContradiction fun h' => hxn fun h'' => absurd h'' h'
    obtain ⟨T, rfl⟩ := hPW
    obtain ⟨m, hm, -⟩ := Read.split hr
    by_cases hl : m.IsLink_m288I
    · exact hcov h hw hr ⟨T, rfl⟩ hW hm hl hx fun hn => hxn fun _ => hn
    · exact h.coversHolder_closed_m288I hw hW hm hl

/-- **A mutable borrow after a write not at or above it** was a mutable borrow of the same head
    before; the write is outside its content (`¬ S <+: W`), or inside it, at `Y`. -/
theorem Write.mutBorrow_back_m55A {root out x u : Value} {W S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hw : Write root W x out) (hr : Read root W u)
    (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hW : ¬ W <+: S) :
    ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      ((¬ S <+: W ∧ w₀ = w) ∨ ∃ Y, W = S ++ .deref :: Y ∧ Write w₀ Y x w ∧ Read w₀ Y u) := by
  have hwr := Write.reverse_tuD hw hr
  by_cases hSW : S <+: W
  · obtain ⟨Z, rfl⟩ := hSW
    have hZ : Z ≠ [] := by
      rintro rfl
      exact hW (by simp)
    obtain ⟨d, d', hd, hwd, hwd'⟩ := Write.split hwr
    obtain rfl := Read.det hd hm
    obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwd hZ
    have hr₀ : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := hwd'.readback
    obtain ⟨m, hm₁, hm₂⟩ := Read.split hr
    obtain rfl := Read.det hm₁ hr₀
    cases Z with
    | nil => exact absurd rfl hZ
    | cons e Y =>
        obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp hm₂
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            refine ⟨w₀, hr₀, .inr ⟨Y, rfl, ?_, hcu⟩⟩
            have hw' : Write root ((S ++ [.deref]) ++ Y) x out := by
              rw [List.append_assoc, List.singleton_append]
              exact hw
            obtain ⟨c₁, c₁', hc₁, hwc, hwc'⟩ := Write.split hw'
            have hrc : Read root (S ++ [.deref]) w₀ :=
              hr₀.append (Read.cons_iff.mpr ⟨w₀, rfl, .base rfl rfl⟩)
            obtain rfl := Read.det hc₁ hrc
            have hrw : Read out (S ++ [.deref]) w :=
              hm.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
            obtain rfl := Read.det hwc'.readback hrw
            exact hwc
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · obtain ⟨n', hn', hk⟩ := Write.read_not_below_tuD hwr hm hW
    rcases hk with rfl | ⟨Z, hZ, -, -⟩
    · exact ⟨w, hn', .inl ⟨hSW, rfl⟩⟩
    · exact absurd ⟨Z, hZ.symm⟩ hSW

/-- **Promise landing across a write outside the borrow's content**: only the hiding-chain
    disjunct reads the root. -/
theorem Value.PromiseLanded.write_out_m55A {E E' : Env} {root out x w : Value}
    {W S X : PathElems} {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w τ X a)
    (hw : Write root W x out) (hW : ¬ W <+: S ++ .deref :: X) (hC : Env.ChainSubTuD E E') :
    Value.PromiseLanded D E' out S w τ X a := by
  rcases h with h | h | h | h | hc
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · have h' : Value.PromiseLanded D E out S w τ X a := .inr (.inr (.inr (.inr (hc.write_tuD hw hW))))
    exact h'.of_chain_m55A hC

/-- **Promise landing across a write in the borrow's content, not at or above the subject**
    (round m292A: the subject's node is not a link, `hX`; no parked obligation). -/
theorem Value.PromiseLanded.write_in_m55A {E E' : Env} {root out x u w₀ w : Value}
    {S Y X : PathElems} {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w₀ τ X a)
    (hw : Write root (S ++ .deref :: Y) x out) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y u)
    (hY : ¬ Y <+: X) (hX : ∃ s, Read w₀ X s ∧ ¬ s.IsLink_m288I) (hC : Env.ChainSubTuD E E') :
    Value.PromiseLanded D E' out S w τ X a := by
  obtain ⟨s, hrs, hs⟩ := hX
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hc
  · exact .inl ⟨S₁, S₂, B, rfl, hst.coversHolder_below_m292A hwv hY hrs hs⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hwv hrv)
      fun e Z he => hY ⟨e :: Z, he.symm⟩))
  · by_cases hna : w₀.InArlArbContent X
    · exact .inr (.inr (.inr (.inl (hna.write_tuD hwv hY))))
    · exact .inr (.inr (.inl (hbb.writeHolder_closed_m288I hwv hY hna hrs hs)))
  · exact .inr (.inr (.inr (.inl (harl.write_tuD hwv hY))))
  · have h' : Value.PromiseLanded D E out S w τ X a := .inr (.inr (.inr (.inr
      (hc.write_tuD hw fun hp => hY (PathElems.prefix_deref_cancel_m55A hp)))))
    exact h'.of_chain_m55A hC

/-- A write outside the content of a borrow not at or above it is not at or above a path through
    the content. -/
theorem PathElems.not_prefix_content_m55A {W S X : PathElems} (hWS : ¬ W <+: S)
    (hSW : ¬ S <+: W) : ¬ W <+: S ++ .deref :: X := fun h => by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append S _) with h' | h'
  · exact hWS h'
  · exact hSW h'

/-- **The pull-back across the write of a dead end that is neither a loan, a soft node nor a
    mutable borrow** (the kill, keep and cyclic steps of the End run, the `⊥`-wraps): a borrow
    at or below the write is unexposed or no borrow; a subject at or below the write in a
    borrow's content is off-spine or none; the others are kept. -/
theorem Value.TCPBack_m55A.deadEnd {N : Lifetime → Prop} {E E' : Env} {root out x u : Value}
    {W : PathElems} (hw : Write root W x out) (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hxs : ∀ α, ¬ x.SoftNode α)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hC : Env.ChainSubTuD E E') : Value.TCPBack_m55A D N E E' root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨T, rfl⟩ := hWS
    cases T with
    | nil =>
        rw [List.append_nil] at hm
        exact hxM _ _ _ _ _ _ (Read.det hw.readback hm)
    | cons e Y =>
        exact hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hx.1).2)
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hr hm hWS
    have hx₀ := hx.write_back_m55A hw hr hWS
      fun h => absurd h (Value.not_holds_of_noSpine_m284A hxS)
    rcases hk with ⟨hSW, rfl⟩ | ⟨Y, rfl, hwv, hrv⟩
    · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, .inl rfl, hx₀, hl, .inl rfl,
        fun h => h.write_out_m55A hw (PathElems.not_prefix_content_m55A hWS hSW) hC⟩
    · by_cases hYX : Y <+: X
      · left
        obtain ⟨T, rfl⟩ := hYX
        cases T with
        | nil =>
            exfalso
            rw [List.append_nil] at hl
            obtain ⟨n, hn, hnl⟩ := Value.LandSubjectAt.split_tuD hl
            obtain rfl := Read.det hn hwv.readback
            rcases hnl with hh | hs
            · exact Value.not_hardLoanAt_tuD hxL (Value.not_isLiveRes_of_noSpine_tuD hxS) a hh
            · obtain ⟨m, hm', hms⟩ := Value.softLoanAt_iff.mp hs
              obtain rfl := Read.det hm' (.base rfl rfl)
              exact hxs a hms
        | cons e T =>
            exact .inr (.inl fun hs =>
              hxS e T (((Value.FoldedSpineAlong.append_iff_tuD hwv.readback).mp hs).2))
      · have hl₀ : w₀.LandSubjectAt X a := hl.write_tuD (Write.reverse_tuD hwv hrv) hYX
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, .inl rfl, hx₀, hl₀, .inl rfl,
          fun h => h.write_in_m55A hw hwv hrv hYX hl₀.nonLink_m292A hC⟩

/-- **TCP-S across an environment write of a dead end** that is neither a loan, a soft node nor a
    mutable borrow. -/
theorem Env.TrackedCrossPromise.envWrite_deadEnd_m55A {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {x : Value} (h : Env.TrackedCrossPromise D L Φ Ω)
    (hw : EnvWrite Ω π x Ω') (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxL : ∀ α, ¬ x.LoanAt [] α) (hxs : ∀ α, ¬ x.SoftNode α)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hC : Env.ChainSubTuD Ω Ω') : Env.TrackedCrossPromise D L Φ Ω' :=
  h.envWrite_m55A (N := fun _ => False) hw (fun _ _ hf => hf.elim) hC fun _ _ _ hwr => by
    obtain ⟨u, hr⟩ := Write.read_source_tuD hwr
    exact Value.TCPBack_m55A.deadEnd hwr hr hxS hxL hxs hxM hC

/-- **TCP-S across the write of a node no folded spine step leaves**, which is neither a loan,
    a soft node nor a mutable borrow (the kill, keep and cyclic steps of the End phase; the twin
    of `Env.P3D.envWrite_kill_tuD`). -/
theorem Env.TrackedCrossPromise.envWrite_kill_m55A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (h : Env.TrackedCrossPromise D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hS : ∀ e, ¬ x.FoldedSpineAlong [e])
    (h₁ : ∀ vis ℓ α₀ α τ_f τs, x ≠ .mutLoan vis ℓ α₀ α τ_f τs)
    (h₂ : ∀ α₀ α v τ_f τs, x ≠ .virtualMutLoan α₀ α v τ_f τs)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hC : Env.ChainSubTuD Ω Ω')
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.TrackedCrossPromise D L Φ Ω' :=
  h.envWrite_deadEnd_m55A hw (Value.noSpine_tuD fun e _ _ => hS e) (Value.not_loanAt_tuD h₁ h₂)
    hxs hxM hC

/-- **TCP-S across the ending of the hard shared borrows** (`ShrEnvEnd`: kills of shared
    borrows; the twin of `Env.P3D.shrEnvEnd`). -/
theorem Env.TrackedCrossPromise.shrEnvEnd_m55A {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.TrackedCrossPromise D L Φ Ω) (hs : ShrEnvEnd Γ Ω Ω') :
    Env.TrackedCrossPromise D L Φ Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hst ih =>
      cases hst with
      | kill hr _ hw =>
          exact ih.envWrite_kill_m55A hw
            (fun e hs => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ _ he => by cases he)
            (Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl 0)


/-! ### Same-shape rewrites -/

/-- **Promise landing across a same-shape rewrite outside the borrow's content.** -/
theorem Value.PromiseLanded.write_same_out_m55A {E E' : Env} {root out x n w : Value}
    {W S X : PathElems} {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w τ X a)
    (hw : Write root W x out) (hr : Read root W n) (hH : Value.WalkHeadEqTuD n x)
    (hC : Env.ChainSubTuD E E') : Value.PromiseLanded D E' out S w τ X a := by
  rcases h with h | h | h | h | hc
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · have h' : Value.PromiseLanded D E out S w τ X a :=
      .inr (.inr (.inr (.inr (hc.write_same_tuD hw hr hH))))
    exact h'.of_chain_m55A hC

/-- **Promise landing across a same-shape rewrite in the borrow's content** (any position). -/
theorem Value.PromiseLanded.write_same_in_m55A {E E' : Env} {root out x n w₀ w : Value}
    {W S Y X : PathElems} {τ : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w₀ τ X a)
    (hw : Write root W x out) (hr : Read root W n) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hC : Env.ChainSubTuD E E') :
    Value.PromiseLanded D E' out S w τ X a := by
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hc
  · exact .inl ⟨S₁, S₂, B, rfl, hst.write_same_tuD hwv hrv hH⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_same_tuD hs
      (Write.reverse_tuD hwv hrv) hwv.readback hH'))
  · exact .inr (.inr (.inl (hbb.write_same_tuD hwv hrv hH hA)))
  · exact .inr (.inr (.inr (.inl (harl.write_same_tuD hwv hrv hH hA))))
  · have h' : Value.PromiseLanded D E out S w τ X a :=
      .inr (.inr (.inr (.inr (hc.write_same_tuD hw hr hH))))
    exact h'.of_chain_m55A hC

/-- **The pull-back across a same-shape rewrite** (both ways same-shape; the twin of
    `Env.P3D.update_same_tuD`). When the rewritten node is a mutable borrow, it was one of the
    same initial lifetime, promise and content, with the same view unless the new one is `none`
    (`hmb`); a hard loan or soft node keeps its lifetime (`hL`, `hS`). -/
theorem Value.TCPBack_m55A.same {N : Lifetime → Prop} {E E' : Env} {root out x n : Value}
    {W : PathElems} (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α', n = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧ (α = α' ∨ α = none))
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a)
    (hC : Env.ChainSubTuD E E') : Value.TCPBack_m55A D N E E' root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hx₀ : root.ExposedMB D S :=
    ⟨Value.FoldedSpineAlong.write_same_tuD hx.1 hwr hrx hH',
      fun hb => hx.2.1 (hb.write_same_tuD hw hr hH hA),
      fun hi => hx.2.2 (hi.write_same_tuD hw hr hH hA)⟩
  obtain ⟨m', hrm, hk⟩ := Write.read_same_tuD hwr hrx hH'.1 hm
  rcases hk with ⟨-, hxe, hmn⟩ | rfl | ⟨Z, hWZ, hZ, hwZ⟩
  · obtain ⟨α', hn, hα⟩ := hmb ℓ α₀ α τ_p_0 τ_p w hxe.symm
    rw [hmn, hn] at hrm
    exact .inr ⟨S, ℓ, α', τ_p_0, τ_p, w, X, a, hrm, hα, hx₀, hl, .inl rfl,
      fun h => h.write_same_out_m55A hw hr hH hC⟩
  · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w, X, a, hrm, .inl rfl, hx₀, hl, .inl rfl,
      fun h => h.write_same_out_m55A hw hr hH hC⟩
  · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
    subst hWZ
    cases Z with
    | nil => exact absurd rfl hZ
    | cons e Y =>
        obtain ⟨c, c', hc, hwc, he⟩ := Write.cons_tuD hwZ
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            simp only [Value.setChildTuD, Value.mutBorrow.injEq] at he
            obtain ⟨-, -, -, -, -, rfl⟩ := he
            obtain ⟨d, hd, hdx⟩ := Read.split hrx
            obtain rfl := Read.det hd hm
            obtain ⟨c₂, hc₂, hrwx⟩ := Read.cons_iff.mp hdx
            simp only [Value.childAt, Option.some.injEq] at hc₂
            subst hc₂
            have hwv := Write.reverse_tuD hwc hrwx
            have hrv := hwc.readback
            obtain ⟨hl₀, -⟩ := Value.LandSubjectAt.write_back_same_tuD (D := D) (E := E) hwv hrv hH hA hH'
              hA' (hL a) (hS a) hl
            exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, _, X, a, hrm, .inl rfl, hx₀, hl₀, .inl rfl,
              fun h => h.write_same_in_m55A hw hr hwv hrv hH hA hH' hC⟩
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **TCP-S across a same-shape rewrite at an environment path** (the twin of
    `Env.P3D.envWrite_same_tuD`). -/
theorem Env.TrackedCrossPromise.envWrite_same_m55A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {n x : Value} (h : Env.TrackedCrossPromise D L Φ Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π x Ω') (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α', n = .mutBorrow ℓ α₀ α' τ_p_0 τ_p w ∧ (α = α' ∨ α = none))
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hC : Env.ChainSubTuD Ω Ω')
    (hS : ∀ a, x.SoftNode a → n.SoftNode a := by intro _ h; simp [Value.SoftNode] at h) :
    Env.TrackedCrossPromise D L Φ Ω' :=
  h.envWrite_m55A (N := fun _ => False) hw (fun _ _ hf => hf.elim) hC fun root _ hl hwr => by
    cases hr with
    | base hl' hrd =>
        rw [hl] at hl'
        cases hl'
        exact Value.TCPBack_m55A.same hwr hrd hH hA hH' hA' hmb hL hS hC

/-- **TCP-S across a same-shape rewrite of an inert node** (the twin of
    `Env.P3D.envWrite_inert_tuD`). -/
theorem Env.TrackedCrossPromise.envWrite_inert_m55A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {n x : Value} (h : Env.TrackedCrossPromise D L Φ Ω) (hr : EnvRead Ω π n)
    (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = n.childAt e)
    (hs : ∀ e, n.FoldedSpineAlong [e] ↔ x.FoldedSpineAlong [e]) (hn : n.InertTuD)
    (hx : x.InertTuD) (hC : Env.ChainSubTuD Ω Ω')
    (hhold : x.HoldsLiveRes ↔ n.HoldsLiveRes := by exact Iff.rfl)
    (hS : ∀ a, x.SoftNode a → n.SoftNode a := by intro _ h; simp [Value.SoftNode] at h) :
    Env.TrackedCrossPromise D L Φ Ω' := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, -, n₉, n₁₀⟩ := hn
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀⟩ := hx
  exact h.envWrite_same_m55A hr hw
    (Value.WalkHeadEqTuD.of_not_tuD hc (fun e he => (hs e).mp he) n₁ n₂ n₃ n₄ n₅ n₉ x₉ hhold.mp n₁₀)
    (Value.AnchorHeadEqTuD.of_not_tuD (fun T k αs θ₀ => n₅ T k false (some (αs, θ₀))) n₆ n₇)
    (Value.WalkHeadEqTuD.of_not_tuD (fun e => (hc e).symm) (fun e he => (hs e).mpr he)
      x₁ x₂ x₃ x₄ x₅ x₉ n₉ hhold.mpr x₁₀)
    (Value.AnchorHeadEqTuD.of_not_tuD (fun T k αs θ₀ => x₅ T k false (some (αs, θ₀))) x₆ x₇)
    (fun _ _ _ _ _ _ he => absurd he (x₃ _ _ _ _ _ _))
    (fun a hl => absurd hl (Value.not_hardLoanAt_tuD x₈ x₉ a)) hC hS


/-! ### The End run's steps -/

/-- **TCP-S across `ReorgEnd-EnlargeCyclicSets`**: both writes are of cyclic nodes. -/
theorem Env.TrackedCrossPromise.enlargeCyclicSets_m55A {L Φ : Nat → Finset Lifetime} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.TrackedCrossPromise D L Φ Ω) (hE : EnlargeCyclicSets Γ Ω Ω') : Env.TrackedCrossPromise D L Φ Ω' := by
  induction hE with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          refine (ih.envWrite_kill_m55A hw₁ (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h) (Env.ChainSubTuD.iterate_of_envWrite hb hw₁ rfl rfl 0)).envWrite_kill_m55A hw₂
            (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h) (Env.ChainSubTuD.iterate_of_envWrite hl₁ hw₂ rfl rfl 0)
      | reserved hl hb _ _ hw₁ hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          refine (ih.envWrite_inert_m55A hl hw₁
            (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl)
            Value.inert_cyclicResLoan_tuD Value.inert_cyclicResLoan_tuD
            (Env.ChainSubTuD.iterate_of_envWrite hl hw₁ rfl rfl 0) Iff.rfl
            fun _ h => h).envWrite_kill_m55A hw₂
            (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h) (Env.ChainSubTuD.iterate_of_envWrite hb₁ hw₂ rfl rfl 0)

/-- **TCP-S across one End-phase step** (`DirectReorgEnd`), given P3D across it when it is a
    give-back (`hgb`). The twin of `DirectReorgEnd.p3D`. -/
theorem DirectReorgEnd.tcp_m55A {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hs : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' → Env.TrackedCrossPromise D L Φ Ω → Env.TrackedCrossPromise D L Φ Ω')
    (hC : Env.ChainSubTuD Ω Ω')
    (h : Env.TrackedCrossPromise D L Φ Ω) : Env.TrackedCrossPromise D L Φ Ω' := by
  cases hs with
  | deadMutBorrow _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | pinnedMutBorrowReset _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | deadShrBorrow _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | shrBorrowKeep _ _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | shrBorrowKill _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | shrLoan hr _ hw =>
      exact h.envWrite_inert_m55A hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD hC
  | mutBorrowKeep hr _ _ hw =>
      exact h.envWrite_same_m55A hr hw Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨_, rfl, .inr rfl⟩)
        (fun α hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) α)) hC
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) h
  | fakeMutLoan hr _ hw =>
      exact h.envWrite_inert_m55A hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD hC
  | cyclicMutBorrowKeep _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | cyclicMutLoan _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) h
  | resBorrowKeep _ _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) h
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) h
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) h
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) h
  | cyclicResBorrowKeep _ _ _ hw =>
      exact h.envWrite_kill_m55A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) hC
  | activatedResBorrow hr _ _ hw =>
      obtain ⟨hH, hA⟩ := Value.headEq_activatedResBorrow_tuD
      obtain ⟨hH', hA'⟩ := Value.headEq_activatedResBorrow_tuD
      exact h.envWrite_same_m55A hr hw hH hA hH' hA' (fun _ _ _ _ _ _ he => by cases he)
        (fun α hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) α)) hC
  | resLoanKeep hr _ _ hw =>
      exact h.envWrite_same_m55A hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
        Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
        (fun _ _ _ _ _ _ he => by cases he) Value.headEq_resLoan_tuD.2.2.1 hC
        Value.headEq_resLoan_tuD.2.2.2
  | activatedResLoan hr _ _ hw =>
      obtain ⟨hH, hA⟩ := Value.headEq_activatedResLoan_tuD
      obtain ⟨hH', hA'⟩ := Value.headEq_activatedResLoan_tuD
      exact h.envWrite_same_m55A hr hw hH hA hH' hA' (fun _ _ _ _ _ _ he => by cases he)
        (fun α hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) α)) hC
  | enlargeCyclicSets hE => exact h.enlargeCyclicSets_m55A hE

/-- **TCP-S across the End phase's runtime cleanup**, given P3D across its give-back steps. The
    twin of `ReorgEnd.Checked.p3D`. -/
theorem ReorgEnd.Checked.tcp_m55A {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hgb : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd.GiveBack D Δ Γ a b →
      Env.TrackedCrossPromise D L Φ a → Env.TrackedCrossPromise D L Φ b)
    (hC : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd D Δ Γ a b →
      Env.ChainSubTuD a b)
    (h : Env.TrackedCrossPromise D L Φ Ω) : Env.TrackedCrossPromise D L Φ Ω' := by
  induction hc with
  | refl => exact h
  | tail hprefix hlast ih =>
      exact hlast.2.2.1.tcp_m55A (fun hg => hgb _ _ hprefix hg) (hC _ _ hprefix hlast.2.2.1) ih


/-! ### Promise landing read in a fixed environment (the give-backs' intermediate states) -/

/-- Proof-only (round m55A): `Env.TrackedCrossPromise` with the hiding chains read in `E` (the
    give-back's source), for the intermediate states of a give-back (the twin of
    `Env.OuterLoansLandedIn`). At `E = Ω` it is `Env.TrackedCrossPromise`. -/
def Env.TrackedCrossPromiseIn_m55A (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω E : Env) :
    Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ Φ k →
    Value.PromiseLanded D E root π.projs w τ_p X a

/-- `Env.TrackedCrossPromise` is the fixed-environment form at its own environment. -/
theorem Env.TrackedCrossPromise.toIn_m55A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedCrossPromise D L Φ Ω) : Env.TrackedCrossPromiseIn_m55A D L Φ Ω Ω := h

/-- The fixed-environment form gives `Env.TrackedCrossPromise` when the chains grow. -/
theorem Env.TrackedCrossPromiseIn_m55A.toTCP {L Φ : Nat → Finset Lifetime} {Ω E : Env}
    (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E) (hC : Env.ChainSubTuD E Ω) :
    Env.TrackedCrossPromise D L Φ Ω :=
  fun k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hx hl ha =>
    (h k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hx hl ha).of_chain_m55A hC

/-- **The fixed-environment form across the update of one binding**, given the value-level
    pull-back where it is a named binding outside the current frame. -/
theorem Env.TrackedCrossPromiseIn_m55A.update_outer {L Φ : Nat → Finset Lifetime}
    {Ω E E' : Env} {i : Nat} {b : Binder} {root out : Value} {N : Lifetime → Prop}
    (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E) (hget : Ω.bindings[i]? = some (b, root))
    (hback : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i → ∀ xn, b = .named xn →
      Value.TCPBack_m55A D N E E' root out)
    (hN : ∀ k c, N c → c ∉ Φ k) (hC : Env.ChainSubTuD E E') :
    Env.TrackedCrossPromiseIn_m55A D L Φ (Ω.update i out) E' := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro d π x root' ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hx hl' ha
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hji : π.pos + Call.Env.outOffset d Ω = i
  · rw [hji, List.getElem?_set_self hlt] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hback d (by omega) x rfl π.projs ℓ α₀ α τ_p_0 τ_p w X a hr hx hl' with hP |
        ⟨S₀, ℓ', α', τ₁, τ₂, w₀, X₀, a₀, hr₀, hα, hx₀, hl₀, ha₀, hlift⟩
    · exact hP
    · refine hlift (h d ⟨π.pos, S₀⟩ x root ℓ' α₀ α' τ₁ τ₂ w₀ X₀ a₀
        (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ (Env.TrackedAtD.back_m55A htr hα) hx₀ hl₀
        (Env.untracked_back_m55A hN ha ha₀))
      rw [Call.Env.iterate_outFrames_getElem?, hji]
      exact hget
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    refine (h d π x root' ℓ α₀ α τ_p_0 τ_p w X a
      (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr htr hx hl' ha).of_chain_m55A hC
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

/-- **The fixed-environment form across the write of a dead end** that is neither a loan, a soft
    node nor a mutable borrow (a give-back's first write, the borrow's kill). -/
theorem Env.TrackedCrossPromiseIn_m55A.envWrite_deadEnd {L Φ : Nat → Finset Lifetime}
    {Ω Ω' E : Env} {π : Path} {x : Value} (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E)
    (hw : EnvWrite Ω π x Ω') (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxL : ∀ α, ¬ x.LoanAt [] α) (hxs : ∀ α, ¬ x.SoftNode α)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedCrossPromiseIn_m55A D L Φ Ω' E := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      obtain ⟨u, hr⟩ := Write.read_source_tuD hwr
      exact h.update_outer (N := fun _ => False) hget
        (fun _ _ _ _ => Value.TCPBack_m55A.deadEnd hwr hr hxS hxL hxs hxM fun _ _ hc => hc)
        (fun _ _ hf => hf.elim) fun _ _ hc => hc

/-! ### Give-backs at a hard slot -/

/-- A landing subject node has no conditional child. -/
theorem Value.LandSubjectAt.childAt_ite_none_m55A {y : Value} {a : Lifetime}
    (h : y.LandSubjectAt [] a) : y.childAt .ifThenElse = none := by
  rcases h with h | h
  · exact h.childAt_ite_none_tuD
  · obtain ⟨m, hm, hs⟩ := Value.softLoanAt_iff.mp h
    have hmy : m = y := Read.det hm (.base rfl rfl)
    rw [hmy] at hs
    cases y with
    | resLoan => rfl
    | cyclicResLoan => rfl
    | _ => simp [Value.SoftNode] at hs

/-- Activated contents extend below a written node inside them. -/
theorem Value.InArlArbContent.arrival_m55A {root root' x : Value} {W X : PathElems}
    (h : root.InArlArbContent W) (hw : Write root W x root') :
    root'.InArlArbContent (W ++ X) := by
  obtain ⟨Q₀, R, u, hW, hru, hu⟩ := h
  have hWQ : ¬ W <+: Q₀ := fun h' => by
    have := h'.length_le
    rw [hW] at this
    simp at this
    omega
  obtain ⟨u', hru', hk⟩ := Write.read_not_below_tuD hw hru hWQ
  refine ⟨Q₀, R ++ X, u', by simp [hW], hru', ?_⟩
  rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact hu
  · rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨α, τ_p, β, τ_f, c', rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩

/-- **G-SLOT in a borrow's content** (the promise twin of `Value.BelowBotD.write_slot_tuD`): a
    promise walk reaching `⊥` exactly at the written slot, or a deep `⊥` there from an anchor in
    the content, extends below the arrived value along `Z`; at a live reservation on the way,
    through the open obligation `Env.TcpSlotLive_m316A` (round m316A: the named proposition, the
    parked field `Env.P3DParked_m132D.tcpSlotLive_m55A`'s statement). -/
theorem Value.slotCover_m55A {w₀ w x : Value} {Y Z : PathElems} {τ : BC.Ty}
    (hlive : Env.TcpSlotLive_m316A D)
    (hwv : Write w₀ Y x w) (hX : ∃ y, Read x Z y)
    (hcov : (∃ B, Value.StructAtD D true w₀ τ Y (.bot B)) ∨ w₀.BelowBotD D Y) :
    Value.PromiseCovers D w τ (Y ++ Z) ∨ w.BelowBotD D (Y ++ Z) := by
  by_cases hnl : ∀ Z' z, Z' <+: Z → Read x Z' z → z.HoldsLiveRes →
      ∃ Z'' z', Z'' <+: Z' ∧ Z'' ≠ Z' ∧ Read x Z'' z' ∧ z'.childAt .ifThenElse = none
  · have hxH : ¬ x.HoldsLiveRes := fun hl => by
      obtain ⟨Z', z', hZ', hne, -, -⟩ := hnl [] x List.nil_prefix (.base rfl rfl) hl
      exact hne (List.eq_nil_of_prefix_nil hZ')
    rcases hcov with ⟨B, hst⟩ | hbb
    · obtain ⟨B', hst'⟩ := hst.write_end_tuD (X := Z)
        (fun _ _ _ hn₀ => hn₀.reroute_tuD Z x hX hnl) hxH rfl hwv
      exact .inl ⟨Y ++ Z, [], B', by simp, hst'⟩
    · exact .inr (hbb.write_slot_tuD hwv hX hnl)
  · push Not at hnl
    exact hlive hwv hX hcov hnl

/-- **The arrivals below a slot inherit the slot's promise landing** (a dying hard loan in the
    content of an exposed borrow; design §3.1 row G, "inheritance"): every disjunct of
    `Value.PromiseLanded` at the slot is prefix-closed, but the hiding chain (`hnc`, the slot's
    lifetime is not hidden). -/
theorem Value.PromiseLanded.slot_m55A {E E' : Env} {root out x n w₀ w : Value}
    (hcov : Env.CoversHolderLink_m316A D) (hlive : Env.TcpSlotLive_m316A D)
    {S Y Z : PathElems} {τ : BC.Ty} {a_s a : Lifetime}
    (h : Value.PromiseLanded D E root S w₀ τ Y a_s) (hwv : Write w₀ Y x w) (hrv : Read w₀ Y n)
    (hnc : ¬ root.InsideFoldedHidingChainAlong E (S ++ .deref :: Y) a_s)
    (hX : ∃ y, Read x Z y) :
    Value.PromiseLanded D E' out S w τ (Y ++ Z) a := by
  rcases h with ⟨S₁, S₂, B, hY, hst⟩ | hns | hbb | harl | hc
  · by_cases hS₂ : S₂ = []
    · subst hS₂
      rw [List.append_nil] at hY
      subst hY
      rcases Value.slotCover_m55A hlive hwv hX (.inl ⟨B, hst⟩) with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inl h'))
    · have hnp : ¬ Y <+: S₁ := fun hp => hS₂ (by
        have h1 := hp.length_le
        rw [hY, List.length_append] at h1
        exact List.eq_nil_of_length_eq_zero (by omega))
      exact .inl ⟨S₁, S₂ ++ Z, B, by rw [hY, List.append_assoc], hst.write_res_m55A hcov hwv hrv
        ⟨S₂, hY.symm⟩ hnp⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD
      (Value.FoldedSpineAlong.of_append_tuD hs) (Write.reverse_tuD hwv hrv)
      fun e T he => by simpa using congrArg List.length he))
  · rcases Value.slotCover_m55A hlive hwv hX (.inr hbb) with h' | h'
    · exact .inl h'
    · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr (.inl (harl.arrival_m55A hwv))))
  · exact absurd hc hnc

/-- **The pull-back across a give-back's write at a dying hard-loan slot** (`hn`), landed
    chain-free at the root (`hfree`): an arrived borrow is unexposed (`hbbW`, G-SLOT at the root);
    an arrival in the content of an exposed borrow inherits the slot's promise landing (the slot,
    a hard loan of the unhidden `a_s`, is the witness); the others are kept. -/
theorem Value.TCPBack_m55A.slot {E E' : Env} {root out x n : Value} {W : PathElems}
    (hcov : Env.CoversHolderLink_m316A D) (hlive : Env.TcpSlotLive_m316A D)
    {a_s : Lifetime} (hw : Write root W x out) (hr : Read root W n) (hn : n.LandSubjectAt [] a_s)
    (hfree : root.LandedFreeD D W)
    (hbbW : root.FoldedSpineAlong W → ¬ root.InArlArbContent W → root.BelowBotD D W →
      ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → out.BelowBotD D (W ++ Z))
    (hnc : ∀ P, ¬ root.InsideFoldedHidingChainAlong E P a_s)
    (hC : Env.ChainSubTuD E E') : Value.TCPBack_m55A D (fun c => c = a_s) E E' root out := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨Z, rfl⟩ := hWS
    obtain ⟨m, hm₁, hm₂⟩ := Read.split hm
    obtain rfl := Read.det hm₁ hw.readback
    rcases hfree.arrival_tuD hw hr (fun hsp hna hb => hbbW hsp hna hb Z ℓ α₀ α τ_p_0 τ_p w hm₂) with h | h | h
    · exact h hx.1
    · exact hx.2.1 h
    · exact hx.2.2 h
  · obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A hw hr hm hWS
    have hx₀ := hx.write_back_nl_m292A hw hr hWS ⟨_, hm₀, fun h => h.elim⟩
    rcases hk with ⟨hSW, rfl⟩ | ⟨Y, rfl, hwv, hrv⟩
    · exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, .inl rfl, hx₀, hl, .inl rfl,
        fun h => h.write_out_m55A hw (PathElems.not_prefix_content_m55A hWS hSW) hC⟩
    · by_cases hYX : Y <+: X
      · obtain ⟨Z, rfl⟩ := hYX
        obtain ⟨y, hy, -⟩ := Value.LandSubjectAt.split_tuD hl
        obtain ⟨m, hm₁, hm₂⟩ := Read.split hy
        obtain rfl := Read.det hm₁ hwv.readback
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, Y, a_s, hm₀, .inl rfl, hx₀,
          Value.LandSubjectAt.of_read_tuD hrv hn, .inr rfl,
          fun h => h.slot_m55A hcov hlive hwv hrv (hnc _) ⟨y, hm₂⟩⟩
      · have hl₀ : w₀.LandSubjectAt X a := hl.write_tuD (Write.reverse_tuD hwv hrv) hYX
        exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, .inl rfl, hx₀, hl₀, .inl rfl,
          fun h => h.write_in_m55A hw hwv hrv hYX hl₀.nonLink_m292A hC⟩

/-- **The fixed-environment form across a give-back's write at a dying hard-loan slot**
    (`hn`, of the lifetime `a_s`, untracked and unhidden), where it is a named binding outside the
    current frame landed chain-free (`hslot`; G-SLOT at the root through
    `Env.P3DTransportOpen.outerSlotRobust` at a live reservation until round m328B, now the slot
    premise `hsafe` and `Value.BelowBotD.arrivalT_m328B`, as
    `Env.OuterLoansLandedIn.slotWrite`). -/
theorem Env.TrackedCrossPromiseIn_m55A.slotWrite {L Φ : Nat → Finset Lifetime} {Ω Ω' E : Env}
    (hcov : Env.CoversHolderLink_m316A D) (hlive : Env.TcpSlotLive_m316A D)
    {π_l : Path} {x n : Value} {a_s : Lifetime} (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E)
    (hw : EnvWrite Ω π_l x Ω') (hr : EnvRead Ω π_l n) (hn : n.LandSubjectAt [] a_s)
    (haΦ : ∀ k, a_s ∉ Φ k) (hah : a_s ∉ Ω.hidden) (haE : a_s ∉ E.hidden)
    (hslot : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) → root.LandedFreeD D π_l.projs)
    (hsafe : Env.SlotSafeAt_m328B D Ω π_l x) :
    Env.TrackedCrossPromiseIn_m55A D L Φ Ω' E := by
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      have hrn : Read root₀ W n := by
        cases hr with
        | base hl' hr' =>
            rw [hl] at hl'
            cases hl'
            exact hr'
      refine h.update_outer (N := fun c => c = a_s) hget (fun k hk xn hbx => ?_)
        (fun k c hc => hc ▸ haΦ k) fun _ _ hc => hc
      subst hbx
      refine Value.TCPBack_m55A.slot hcov hlive hwr hrn hn (hslot k xn root₀ hk hget)
        (fun hsp hna hbb Z ℓ α₀ α τ_p_0 τ_p w hZ => ?_) (fun P hP => ?_) fun _ _ hc => hc
      · exact Value.BelowBotD.arrivalT_m328B (hsafe k xn root₀ hk hget) hwr ⟨_, hZ⟩ hsp hna hbb
      · obtain ⟨Q, e, R, T, m, αs, τs, υs, ηs, ζ, φ, -, hrQ, hη⟩ := hP
        rcases hη with hη | ⟨η, -, hc⟩
        · exact hah (Env.mem_hidden_of_lookup hl a_s
            (hrQ.hidden_subset a_s (by simp [Value.hidden, hη])))
        · rw [Env.mem_chain] at hc
          cases hc with
          | single hs => exact haE (Env.mem_hidden_of_mem_anchors hs.1)
          | tail _ hs => exact haE (Env.mem_hidden_of_mem_anchors hs.1)

/-- A write adds no hidden lifetime but those of the written value (a copy of
    `EnvWrite.hidden_mem`, `CallCarry.lean`, which this file does not import). -/
theorem EnvWrite.hidden_mem_m55A {Ω Ω' : Env} {π : Path} {w : Value} (h : EnvWrite Ω π w Ω') :
    ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden ∨ a ∈ w.hidden := by
  cases h with
  | base hl hwr hΩ =>
      subst hΩ
      intro a ha
      rcases Env.mem_hidden_update a ha with h | h
      · exact .inl h
      · rcases hwr.hidden_subset a h with h | h
        · exact .inl (Env.mem_hidden_of_lookup hl a h)
        · exact .inr h

/-- Proof-only (round m316A): **the parked field `Env.P3DParked_m132D.tcpGiveBackSoft_m55A` as a
    named proposition** (its statement verbatim): TCP-S across the five give-backs at a soft slot
    or with a reserved node. UNKNOWN as stated (`cyclicResBorrow`, soft slots deep below `⊥` of an
    anchor above the borrow); round m316A proves the five cases from a run-carried soft-slot
    promise fact instead (`Call/Frame/EndPromise316.lean`). -/
def Env.TcpGiveBackSoft_m316A (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {G : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
    {a b : Env} {F : Finset Lifetime},
    DirectReorgEnd.GiveBack D Δ G a b → Env.TrackedCrossPromise D L Φ a →
    Env.OuterLoansLandedD D (fun _ => G.live) a → (∀ k, Φ k ⊆ G.live) →
    (∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
      a.curFrame.bindings.length ≤ i → a.bindings[i]? = some (.named x, root) → Read root P n →
      n.SoftSlotD F → ¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P) →
    (∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) →
    (Env.ChainSubTuD a b) →
    Env.TrackedCrossPromise D L Φ b

/-- **TCP-S across a give-back** (the promise half of design §3.1 row G): the three give-backs at
    a dying hard-loan slot (ReorgEnd-MutableBorrow-Kill, -PinnedMutableBorrow-Kill, the borrow's
    node becoming a dead end first; ReorgEnd-VirtualMutableLoan) by
    `Env.TrackedCrossPromiseIn_m55A.slotWrite` (the slot is landed chain-free,
    `Env.DyingOuterLanded.slot_tuD`, and is a promise subject of its lifetime, dying, so
    untracked, `hΦG`, and unhidden, `hG`); the five others (soft slots, reserved nodes) through
    the open obligation `Env.TcpGiveBackSoft_m316A` (round m316A: the named propositions
    `hcov`, `hlive`, `hsoft` instead of the parked structure; `Env.TrackedCrossPromise.giveBack_m55A`
    is this lemma at the fields of `Env.P3DParked_m132D`). -/
theorem Env.TrackedCrossPromise.giveBackH_m316A {Δ : TyVarCtx} {G : BC.LftCtx}
    (hcov : Env.CoversHolderLink_m316A D) (hlive : Env.TcpSlotLive_m316A D)
    (hsoft : Env.TcpGiveBackSoft_m316A D)
    {L Φ : Nat → Finset Lifetime} {a b : Env} (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (h : Env.TrackedCrossPromise D L Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hΦG : ∀ k, Φ k ⊆ G.live)
    (hC : Env.ChainSubTuD a b)
    {F : Finset Lifetime} (hsl : Env.SoftSlotsLanded D F a) (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.TrackedCrossPromise D L Φ b := by
  have hIn : Env.TrackedCrossPromiseIn_m55A D L Φ a a := h.toIn_m55A
  have hdeadD : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → α₀ ∉ G.live := fun hd => by
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn
  have hΦd : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → ∀ k, α₀ ∉ Φ k :=
    fun hd k hm => hdeadD hd (hΦG k hm)
  have hdS : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (e : PathElem) (Y : PathElems),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).FoldedSpineAlong (e :: Y) := fun e Y hs => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs
  have hdL : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (β : Lifetime),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).LoanAt [] β :=
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
  have hhid₁ : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
      {a_s : Lifetime}, EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → a_s ∉ a.hidden →
      a_s ∉ Ω₁.hidden := fun hw ha hh => by
    rcases EnvWrite.hidden_mem_m55A hw _ hh with hh | hh
    · exact ha hh
    · simp [Value.hidden] at hh
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      exact ((hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)).slotWrite hcov hlive hw₂ ((hw₁.read_disjoint hdisj).mpr hl)
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hΦd hdead) (hhid₁ hw₁ hha) hha
        (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim)).toTCP hC
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      exact ((hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)).slotWrite hcov hlive hw₂ ((hw₁.read_disjoint hdisj).mpr hl)
        (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) (hΦd hdead) (hhid₁ hw₁ hha) hha
        (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim)).toTCP hC
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      have hha := hG _ (hdeadD hdead)
      exact (hIn.slotWrite hcov hlive hw hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) (hΦd hdead) hha hha
        (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)) hdead) (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead)).toTCP hC
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hsoft (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) h hdl hΦG hsl hG hC
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hsoft (Δ := Δ)
        (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) h hdl hΦG hsl hG hC
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hsoft
        (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) h hdl hΦG hsl hG hC
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hsoft (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) h hdl hΦG hsl hG hC
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hsoft
        (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) h hdl hΦG hsl hG hC

/-- **TCP-S across a give-back, from the parked structure** (round m55A; round m316A: the
    instance of `Env.TrackedCrossPromise.giveBackH_m316A` at the fields of
    `Env.P3DParked_m132D`). -/
theorem Env.TrackedCrossPromise.giveBack_m55A {Δ : TyVarCtx} {G : BC.LftCtx}
    (hpark : Env.P3DParked_m132D D)
    {L Φ : Nat → Finset Lifetime} {a b : Env} (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (h : Env.TrackedCrossPromise D L Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hΦG : ∀ k, Φ k ⊆ G.live)
    (hC : Env.ChainSubTuD a b)
    {F : Finset Lifetime} (hsl : Env.SoftSlotsLanded D F a) (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.TrackedCrossPromise D L Φ b :=
  h.giveBackH_m316A hpark.coversHolder hpark.tcpSlotLive_m55A hpark.tcpGiveBackSoft_m55A hg hdl
    hG hΦG hC hsl hds

/-! ### The dead-hidden cleanup (round m58A) -/

/-- **The pull-backs compose** (the view and lifetime alternatives compose: a `none` view stays
    `none`, an `N`-lifetime stays one). -/
theorem Value.TCPBack_m55A.trans_m58A {N : Lifetime → Prop} {E₁ E₂ E₃ : Env} {a b c : Value}
    (h₁ : Value.TCPBack_m55A D N E₁ E₂ a b) (h₂ : Value.TCPBack_m55A D N E₂ E₃ b c) :
    Value.TCPBack_m55A D N E₁ E₃ a c := by
  intro S ℓ α₀ α τ_p_0 τ_p w X x hm hx hl
  rcases h₂ S ℓ α₀ α τ_p_0 τ_p w X x hm hx hl with hp |
      ⟨S₁, ℓ₁, α₁, τ₁, τ₂, w₁, X₁, a₁, hm₁, hα₁, hx₁, hl₁, ha₁, hc₁⟩
  · exact .inl hp
  · rcases h₁ S₁ ℓ₁ α₀ α₁ τ₁ τ₂ w₁ X₁ a₁ hm₁ hx₁ hl₁ with hp |
        ⟨S₀, ℓ₀, α₂, τ₃, τ₄, w₀, X₀, a₀, hm₀, hα₀, hx₀, hl₀, ha₀, hc₀⟩
    · exact .inl (hc₁ hp)
    · refine .inr ⟨S₀, ℓ₀, α₂, τ₃, τ₄, w₀, X₀, a₀, hm₀, ?_, hx₀, hl₀, ?_, fun h => hc₁ (hc₀ h)⟩
      · rcases hα₁ with rfl | rfl
        · exact hα₀
        · exact .inr rfl
      · rcases ha₀ with rfl | hN
        · exact ha₁
        · exact .inr hN

/-- **Promise landing pulls back across a shared loan node inserted in the borrow's content**
    (`w'` is `w` with `SL(vis, ℓ, α, m)` inserted at `W₁`, the root `x'` is `x` with it inserted at
    `S ++ deref :: W₁`; `X'` corresponds to `X` and is read in `w'`): the walks of the promise
    cover and of the deep-⊥ landing back by the shift kit (the promise cover with no edge since
    (R-a′), round m237A), the spine forward, the activated contents and the hiding folds back.
    Round m289A (port of m285I's `Value.PromiseLanded.slIn_m285I`, `reports/bc3-wI-m285.md`
    cp. 4): at the E2 edge (the inserted node is the child of an activated reserved loan) the
    deep-⊥ case is closed by the R-ARL disjunct (the subject at or below the inserted node) or by
    `Value.BelowBotD.write_tuD` across the removal (the subject off it), with no hypothesis; the
    parked field `Env.P3DParked_m132D.tcpSlEdge_m58A` (FALSE as a bare proposition) is deleted. -/
theorem Value.PromiseLanded.slIn_m58A {E : Env} {x x' w w' m : Value} {S W₁ X X' : PathElems}
    {τ : BC.Ty} {a : Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hrx : Read x (S ++ .deref :: W₁) m)
    (hwx : Write x (S ++ .deref :: W₁) (.shrLoan vis ℓ α m) x')
    (hr : Read w W₁ m) (hw : Write w W₁ (.shrLoan vis ℓ α m) w')
    (hX : PathElems.ShiftTuD W₁ X X') (hrX : ∃ y, Read w' X' y)
    (h : Value.PromiseLanded D E x' S w' τ X' a) : Value.PromiseLanded D E x S w τ X a := by
  have hE0 : ∀ e Y, X' = W₁ ++ e :: Y → e = .loan := fun e Y he => by
    obtain ⟨y, hy⟩ := hrX
    rw [he] at hy
    exact Read.slStep_tuD hw hy
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hc
  · obtain ⟨P, hP, hst'⟩ := hst.slBack_tuD hr hw fun _ e Y he => by
      obtain ⟨y, hy⟩ := hrX
      obtain ⟨y₁, hy₁, -⟩ := Read.split hy
      rw [he] at hy₁
      exact Read.slStep_tuD hw hy₁
    obtain ⟨S₂', hS₂'⟩ := hP.prefix_back_tuD hX (List.prefix_append S₁ S₂)
    exact .inl ⟨P, S₂', B, hS₂'.symm, hst'⟩
  · exact .inr (.inl fun hs => hns (hs.slFwd_tuD hr hw hX))
  · by_cases hE : ∀ Z, W₁ = Z ++ [.loan] →
        ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
          (c : Value), Read w Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)
    · exact .inr (.inr (.inl (hbb.slBack_tuD hr hw hX hE0 hE)))
    · push Not at hE
      obtain ⟨Z, rfl, α₁, τ_p, τ_c, β, τ_f, c, hA⟩ := hE
      by_cases hWX : (Z ++ [.loan]) <+: X
      · exact .inr (.inr (.inr (.inl (Value.inArl_of_below_m285I hA hWX))))
      · /- off the removed node: `X = X'`, and the removal is a plain write there -/
        have hXX : X = X' := by
          rcases hX.eq_or_tuD with ⟨hxx, -⟩ | ⟨Y, hY, -⟩
          · exact hxx
          · exact absurd ⟨Y, hY.symm⟩ hWX
        subst hXX
        have hrev : Write w' (Z ++ [.loan]) m w := Write.reverse_tuD hw hr
        exact .inr (.inr (.inl (hbb.write_tuD hrev hWX fun hx n hn => by
          obtain rfl := Read.det hw.readback hn
          exact hx)))
  · exact .inr (.inr (.inr (.inl (harl.slBack_tuD hr hw hX))))
  · have hs : PathElems.ShiftTuD (S ++ .deref :: W₁) (S ++ .deref :: X) (S ++ .deref :: X') := by
      have h₁ := hX.append_left_tuD (S ++ [.deref])
      simp only [List.append_assoc, List.singleton_append] at h₁
      exact h₁
    exact .inr (.inr (.inr (.inr (hc.slBack_tuD hrx hwx hs))))

/-- **The promise subjects pull back across the removal of one shared loan node** (read back as
    its insertion in `big`): a borrow at or below the node, or off it, is the borrow of `big` at
    the corresponding path (`Value.ExposedMB.slFwd_m24`; its edge E1, the former row
    `Env.SimKitOpen.p3xSlEdge`, deleted by (R-a′) in round m237A), with the same content, or with
    the node inserted in its content (`Value.PromiseLanded.slIn_m58A`). -/
theorem Value.SlRemoveTuD.tcpBack_m58A {N : Lifetime → Prop} {E : Env} {big small : Value}
    (h : Value.SlRemoveTuD big small) : Value.TCPBack_m55A D N E E big small := by
  obtain ⟨W, m, vis, ℓ', α', hr, hw⟩ := h
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  by_cases hWS : W <+: S
  · obtain ⟨Y, rfl⟩ := hWS
    have hx' : big.ExposedMB D (W ++ .loan :: Y) :=
      hx.slFwd_m24 hr hw (.thru Y) (fun _ => ⟨Y, rfl, rfl⟩)
    refine .inr ⟨W ++ .loan :: Y, ℓ, α, τ_p_0, τ_p, w, X, a, (Read.slThru_iff_tuD hr hw).mp hm,
      .inl rfl, hx', hl, .inl rfl, fun hp => ?_⟩
    rcases hp with hp | hp | hp | hp | hc
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · have hs : PathElems.ShiftTuD W ((W ++ Y) ++ .deref :: X)
          ((W ++ .loan :: Y) ++ .deref :: X) := by
        simpa using PathElems.ShiftTuD.thru (W := W) (Y ++ .deref :: X)
      exact .inr (.inr (.inr (.inr (hc.slBack_tuD hr hw hs))))
  · have hx' : big.ExposedMB D S :=
      hx.slFwd_m24 hr hw (.out (PathElems.not_thru_of_not_prefix_tuD hWS))
        fun h' => absurd h' hWS
    obtain ⟨w₀, hm₀, hk⟩ := Write.mutBorrow_back_m55A (Write.reverse_tuD hw hr) hw.readback hm hWS
    rcases hk with ⟨hSW, rfl⟩ | ⟨W₁, rfl, hwv, hrv⟩
    · refine .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X, a, hm₀, .inl rfl, hx', hl, .inl rfl,
        fun hp => ?_⟩
      rcases hp with hp | hp | hp | hp | hc
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr (.inl hp))
      · exact .inr (.inr (.inr (.inl hp)))
      · exact .inr (.inr (.inr (.inr (hc.slBack_tuD hr hw (.out
          (PathElems.not_thru_of_not_prefix_tuD (PathElems.not_prefix_content_m55A hWS hSW)))))))
    · have hrw : Read w W₁ m := hwv.readback
      have hww : Write w W₁ (.shrLoan vis ℓ' α' m) w₀ := Write.reverse_tuD hwv hrv
      obtain ⟨X', hX, hl'⟩ := Value.LandSubjectAt.slFwd_tuD hrw hww hl
      obtain ⟨y, hy, -⟩ := hl'.split_tuD
      exact .inr ⟨S, ℓ, α, τ_p_0, τ_p, w₀, X', a, hm₀, .inl rfl, hx', hl', .inl rfl,
        fun hp => Value.PromiseLanded.slIn_m58A hr hw hrw hww hX ⟨y, hy⟩ hp⟩

/-- **The promise subjects pull back across removals of shared loan nodes.** -/
theorem Value.tcpBack_slRemove_rtg_m58A {N : Lifetime → Prop} {E E' : Env}
    (hC : Env.ChainSubTuD E E') {a b : Value} (h : Relation.ReflTransGen Value.SlRemoveTuD a b) :
    Value.TCPBack_m55A D N E E' a b := by
  induction h with
  | refl => exact Value.TCPBack_m55A.refl hC _
  | tail _ hbc ih => exact ih.trans_m58A (hbc.tcpBack_m58A (E := E'))

/-- **The promise subjects pull back across the dead-hidden cleanup** (formerly the open
    obligation `tcpDropDeadHidden_m55A`; its edges were the parked field `tcpSlEdge_m58A`, deleted
    in round m289A: `Value.PromiseLanded.slIn_m58A` needs no edge hypothesis). -/
theorem Value.tcpBack_dropDeadHidden_m58A {N : Lifetime → Prop} {E E' : Env}
    (hC : Env.ChainSubTuD E E') (v : Value) : Value.TCPBack_m55A D N E E' v v.dropDeadHidden :=
  Value.tcpBack_slRemove_rtg_m58A hC (Value.dropDeadHidden_chain_tuD v)

/-! ### The metadata End (round m58A) -/

/-- The metadata End's inversion at a mutable borrow of the target. -/
theorem Value.EndLifetimes.mutBorrow_right_m58A {Γ : LftCtx} {x w : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (h : Value.EndLifetimes D Γ x (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ σ₀ σ w₀, x = .mutBorrow ℓ α₀ α σ₀ σ w₀ ∧ σ₀.EndLifetimes D Γ τ_p_0 ∧
      σ.EndLifetimes D Γ τ_p ∧ Value.EndLifetimes D Γ w₀ w := by
  cases h with
  | mutBorrow h₁ h₂ h₃ h₄ h₅ => cases h₂; exact ⟨_, _, _, h₁, h₃, h₄, h₅⟩
  | _ => contradiction

/-- **The promise subjects pull back across the metadata End** (formerly the open obligation
    `tcpEndLifetimes_m55A`): End keeps every constructor, child and head, so the borrow is the
    source's borrow at the same path with the same lifetimes (`mutBorrow_right_m58A`), exposed
    there (spines back, `BelowBotD` / activated contents forward: w3's END-KIT,
    `EndLandShape.lean`), with the subject at the same path; the promise walk is carried forward
    to the ended promise, of the same landing shape (`Value.StructAtD.endShape`), as are the deep
    `⊥`, the activated contents and the hiding folds. -/
theorem Value.EndLifetimes.tcpBack_m58A {Γ : LftCtx} {N : Lifetime → Prop} {E E' : Env}
    {v v' : Value} (h : Value.EndLifetimes D Γ v v') (hC : Env.ChainSubTuD E E') :
    Value.TCPBack_m55A D N E E' v v' := by
  intro S ℓ α₀ α τ_p_0 τ_p w X a hm hx hl
  obtain ⟨x, hx₀, hxx⟩ := h.read_back_tu S hm
  obtain ⟨σ₀, σ, w₀, rfl, -, hσ, hw⟩ := hxx.mutBorrow_right_m58A
  have hex : v.ExposedMB D S := ⟨h.foldedSpineAlong_back_tu S hx.1,
    fun hb => hx.2.1 (hb.endShape h), fun hi => hx.2.2 (hi.endShape h)⟩
  refine .inr ⟨S, ℓ, α, σ₀, σ, w₀, X, a, hx₀, .inl rfl, hex, hl.endBack_m58A hw, .inl rfl,
    fun hp => ?_⟩
  rcases hp with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hc
  · obtain ⟨u', hu', hsu⟩ := hst.endShape hw hσ.landShape_eq
    simp only [BC.Ty.landShape] at hsu
    obtain ⟨B', rfl⟩ := BC.Ty.eq_bot_of_landShape hsu
    exact .inl ⟨S₁, S₂, B', rfl, hu'⟩
  · exact .inr (.inl fun hs => hns (hw.foldedSpineAlong_back_tu X hs))
  · exact .inr (.inr (.inl (hbb.endShape hw)))
  · exact .inr (.inr (.inr (.inl (harl.endShape hw))))
  · exact .inr (.inr (.inr (.inr (hc.endShape h fun b _ hη => hC b hη))))

/-! ### The metadata End, the dead-hidden cleanup and the End phase -/

/-- **TCP-S across the metadata End** (`Env.EndLifetimes`; the twin of `Env.P3D.endLifetimes`),
    by `Value.EndLifetimes.tcpBack_m58A` (round m58A; before: the open obligation
    `tcpEndLifetimes_m55A`). -/
theorem Env.TrackedCrossPromise.endLifetimes_m55A {L Φ : Nat → Finset Lifetime} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.TrackedCrossPromise D L Φ Ω) (hE : Env.EndLifetimes D Γ Ω Ω')
    (hC : Env.ChainSubTuD Ω Ω') : Env.TrackedCrossPromise D L Φ Ω' :=
  h.of_bindingsRel_m55A (R := Value.EndLifetimes D (Env.hctx Γ Ω)) (N := fun _ => False) hE.1 hE.2.1
    (fun _ _ hR => hR.tcpBack_m58A hC)
    (fun _ _ hf => hf.elim)

/-- **TCP-S across the dead-hidden cleanup** (the twin of `Env.P3D.dropDeadHidden`), by
    `Value.tcpBack_dropDeadHidden_m58A` (round m58A; before: the open obligation
    `tcpDropDeadHidden_m55A`). -/
theorem Env.TrackedCrossPromise.dropDeadHidden_m55A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedCrossPromise D L Φ Ω) : Env.TrackedCrossPromise D L Φ Ω.dropDeadHidden :=
  h.of_bindingsRel_m55A (R := fun v v' => v' = Value.dropDeadHidden v) (N := fun _ => False)
    (Env.mapValuesTuD_frames Value.dropDeadHidden Ω).symm
    ((Env.mapValuesTuD_forall₂ Value.dropDeadHidden Ω).imp fun _ _ h => h)
    (fun v _ he => he ▸
      Value.tcpBack_dropDeadHidden_m58A (Env.chainSub_dropDeadHidden_tuD Ω 0) v)
    (fun _ _ hf => hf.elim)

/-- **TCP-S at the start of the post-phase walk** (the promise half of `Env.P3DK` there; the twin
    of `Env.P3D.endPhase`): carried across the ending of the hard shared borrows, the runtime
    cleanup (its give-backs the premise `hgb`), the metadata End and the dead-hidden cleanup. -/
theorem Env.TrackedCrossPromise.endPhase_m55A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hP : Env.TrackedCrossPromise D L Φ Ω)
    (hgb : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.TrackedCrossPromise D L Φ a → Env.TrackedCrossPromise D L Φ b)
    (hCc : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.ChainSubTuD a b)
    (hCm : Env.ChainSubTuD Ω_f Ω') :
    Env.TrackedCrossPromise D L Φ Ω'.dropDeadHidden := by
  have hs : Env.TrackedCrossPromise D L Φ (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    hP.shrEnvEnd_m55A (Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
      (fun _ hα => BC.LftDead.dead rfl hα) Ω)
  exact ((hchecked.tcp_m55A hgb hCc hs).endLifetimes_m55A hmetadata hCm).dropDeadHidden_m55A

end BorrowCheck.LLBCA

end
