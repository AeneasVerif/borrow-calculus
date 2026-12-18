module

public import BorrowCheck.BL.Spec.HerBuild

@[expose] public section

/-! FL-2 (`hereditary-order-on-paper.md` §3.2, with the reader's heads of `frozen-mode-on-paper.md` §2.5): the flat
order and `FundedH` give `LeHf` against a type no owner's and no reader's head of which is ever `edit`. -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

def Head.IsEdit : Head A K B → Prop
  | .edit .. => True
  | _ => False

/-- The structural components of a head: fields, alternatives, pointee. -/
def Head.SComp : Head A K B → Share A K B → Prop
  | .tuple σs, x => x ∈ σs
  | .variant _ alts, x => ∃ a ∈ alts, x ∈ a.2
  | .ex _ _ alts, x => ∃ a ∈ alts, x ∈ a.2
  | .nom _ nalts, x => ∃ alt ∈ nalts, ∃ γs : Fin alt.exCount → A, x ∈ alt.inst γs
  | .ptr _ σ, x => x = σ
  | _, _ => False

omit [LeafLe W K] in
omit [Leaf K B] in
theorem Head.corr_scomp {h h' : Head A K B} {x y : Share A K B} (hc : h.Corr h' x y) (hne : ¬ h'.IsEdit) :
    h.SComp x ∧ h'.Comp y := by
  cases h <;> cases h' <;> simp only [Corr] at hc
  case edit.edit => exact (hne trivial).elim
  case tuple.tuple =>
    obtain ⟨_, h1, h2⟩ := hc; exact ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  case variant.variant =>
    obtain ⟨a, ha, a', ha', _, _, h1, h2⟩ := hc
    exact ⟨⟨a, ha, List.mem_of_getElem? h1⟩, ⟨a', ha', List.mem_of_getElem? h2⟩⟩
  case ex.ex =>
    obtain ⟨a, ha, a', ha', _, _, h1, h2⟩ := hc
    exact ⟨⟨a, ha, List.mem_of_getElem? h1⟩, ⟨a', ha', List.mem_of_getElem? h2⟩⟩
  case ex.nom =>
    obtain ⟨a, ha, alt, halt, _, γs, _, h1, h2⟩ := hc
    exact ⟨⟨a, ha, List.mem_of_getElem? h1⟩, ⟨alt, halt, γs, List.mem_of_getElem? h2⟩⟩
  case variant.nom =>
    obtain ⟨a, ha, alt, halt, _, h0, _, h1, h2⟩ := hc
    rw [NomAlt.inst0] at h2
    exact ⟨⟨a, ha, List.mem_of_getElem? h1⟩, ⟨alt, halt, _, List.mem_of_getElem? h2⟩⟩
  case nom.nom =>
    obtain ⟨alt, halt, alt', halt', _, hm, γs, _, h1, h2⟩ := hc
    exact ⟨⟨alt, halt, γs, List.mem_of_getElem? h1⟩, ⟨alt', halt', hm ▸ γs, List.mem_of_getElem? h2⟩⟩
  case ptr.ptr => exact hc

omit [LeafLe W K] in
/-- The dues of a structural component of the owner's head are dues of the share, kind and pair kept. -/
theorem Share.duesP_of_scomp {d : A → Bool} :
    ∀ (σ : Share A K B) {x : Share A K B}, (σ.hd d).SComp x →
      ∀ (d' : A → Bool) (z : List PStep × DKind × (Share A K B × Share A K B)), z ∈ x.duesP d' →
        ∃ z' ∈ σ.duesP d', z'.2 = z.2
  | .tuple σs, x, hx, d', ⟨π, k, o⟩, hz => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (show x ∈ σs from hx)
    exact ⟨_, Share.DueP.tuple hi hz, rfl⟩
  | .variant _ [], _, hx, _, _, _ => hx.elim
  | .variant b (c :: cs), x, hx, d', ⟨π, k, o⟩, hz => by
    obtain ⟨a, ha, hxa⟩ := (show ∃ a ∈ c :: cs, x ∈ a.2 from hx)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hxa
    exact ⟨_, Share.DueP.variant (show (a.1, a.2) ∈ c :: cs from ha) hj hz, rfl⟩
  | .ptr b σ, x, hx, d', ⟨π, k, o⟩, hz => by
    have e : x = σ := hx
    subst e
    exact ⟨_, Share.DueP.ptr hz, rfl⟩
  | .pin y σ, x, hx, d', z, hz => by
    obtain ⟨z', hz', e⟩ := Share.duesP_of_scomp σ (by simpa [Share.hd] using hx) d' z hz
    exact ⟨z', Share.DueP.pin hz', e⟩
  | .life π a σ, x, hx, d', z, hz => by
    by_cases ha : d a = true
    · rw [Share.hd_dead ha] at hx
      obtain ⟨z', hz', e⟩ := Share.duesP_of_scomp σ hx d' z hz
      exact ⟨z', Share.DueP.cont hz', e⟩
    · rw [Share.hd_alive (Bool.eq_false_iff.2 ha)] at hx
      cases π <;> simp only [Access.head] at hx <;> (try split at hx) <;> exact hx.elim
  | .nom b kc as σs, x, hx, d', ⟨π, k, o⟩, hz => by
    simp only [Share.hd] at hx
    cases e : Leaf.unfoldEx b kc as σs with
    | nil => rw [e] at hx; exact hx.elim
    | cons c cs =>
      rw [e] at hx
      simp only [Head.ofNomAlts] at hx
      split_ifs at hx with hzero
      · obtain ⟨a, ha, hxa⟩ := (show ∃ a ∈ NomAlt.toPlain (c :: cs), x ∈ a.2 from hx)
        obtain ⟨alt, halt, h0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hxa
        exact ⟨_, Share.DueP.nom0 (e ▸ halt) h0 hj hz, rfl⟩
      · obtain ⟨alt, halt, γs, hxa⟩ := (show ∃ alt ∈ c :: cs, ∃ γs, x ∈ alt.inst γs from hx)
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hxa
        rcases Nat.eq_zero_or_pos alt.exCount with h0 | hpos
        · rw [NomAlt.inst_zero h0] at hj
          exact ⟨_, Share.DueP.nom0 (e ▸ halt) h0 hj hz, rfl⟩
        · exact ⟨_, Share.DueP.nomEx (e ▸ halt) hpos hj hz, rfl⟩
  | .ex as σ, x, hx, d', ⟨π, k, o⟩, hz => by
    simp only [Share.hd] at hx
    cases e : σ.hd d <;> rw [e] at hx <;> simp only [Head.ofEx, Head.SComp] at hx
    obtain ⟨z', hz', eqz⟩ := Share.duesP_of_scomp σ (by rw [e]; exact hx) d' (π, k, o) hz
    exact ⟨(.ex (as.all fun a => !d' a) :: z'.1, z'.2), Share.DueP.ex hz', eqz⟩
  | .val _, _, hx, _, _, _ | .empty _, _, hx, _, _, _ | .none _, _, hx, _, _, _ | .fn _ _ _, _, hx, _, _, _ =>
    hx.elim

theorem Head.matchS_matchSf {X Y Z : Rel W A K B} {v : W} {h h' : Head A K B} (hne : ¬ h'.IsEdit)
    (hY : ∀ x y, Z v x y → Y v x y) (hR : ∀ x y, Z v x y → v ⊩ x ≤ʳ y) (m : h.MatchS Z v h') :
    h.MatchSf X Y v h' := by
  cases h <;> cases h' <;> simp only [MatchS, MatchSf, MatchSfQ] at m ⊢
  case edit.edit => exact (hne trivial).elim
  case tuple.tuple => exact m.imp hY
  case variant.variant => exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp hY⟩⟩
  case ptr.ptr => exact ⟨m.1, m.2.1, m.2.2.imp_left (hY _ _)⟩
  case read.read => exact ⟨m.1, hR _ _ m.2⟩
  case ex.ex => exact ⟨m.1, m.2.1, fun a ha => (m.2.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp hY⟩⟩
  case ex.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp fun _ g => ⟨g.1, g.2.imp hY⟩⟩⟩
  case variant.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f => f.imp hY⟩⟩
  case nom.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f γs => (f γs).imp hY⟩⟩
  all_goals exact m

/-- A predicate closed as FL-2 asks: at every later world neither the owner's nor the reader's head is `edit`, and
    the components of both heads satisfy it there. -/
def EditFreeCl (E : W → Share A K B → Prop) : Prop :=
  ∀ w τ, E w τ → ∀ v, w ≤ v → ¬ (τ.hd (dead v)).IsEdit ∧ ¬ (τ.hdR (dead v)).IsEdit ∧
    (∀ y, (τ.hd (dead v)).Comp y → E v y) ∧ (∀ y, (τ.hdR (dead v)).Comp y → E v y)

/-- **FL-2** with the frozen amendment. -/
theorem leHf_of_le_of_fundedH (E : W → Share A K B → Prop) (hE : EditFreeCl E) {w : W} {σ τ : Share A K B}
    (h : w ⊩ σ ≤ τ) (hf : σ.FundedH w) (he : E w τ) : w ⊩ σ ≤ₕ τ := by
  let X : Rel W A K B := fun u x y => LeHf u x y ∨ (u ⊩ x ≤ y ∧ x.FundedH u ∧ E u y)
  let Y : Rel W A K B := fun u x y => LeF LeHf u x y ∨ (u ⊩ x ≤ʳ y ∧ E u y)
  have hXH : LeHf ≤ X := fun _ _ _ g => .inl g
  have hYF : LeF LeHf ≤ Y := fun _ _ _ g => .inl g
  have rf : ∀ {u : W} {x y : Share A K B}, u ⊩ x ≤ʳ y → E u y →
      ∀ v, u ≤ v → (x.hdR (dead v)).MatchRf X Y v (y.hdR (dead v)) := by
    intro u x y g e v hv
    obtain ⟨-, hne, -, hc⟩ := hE u y e v hv
    rcases leR_iff.1 g v hv with m | m
    · exact .inl m
    · exact .inr (Head.matchS_matchSf (Z := fun u x y => u ⊩ x ≤ʳ y ∧ E u y) hne (fun _ _ g => .inr g)
        (fun _ _ g => g.1) (Head.matchS_imp_on (fun _ y _ hy g => ⟨g, hc y hy⟩) m))
  refine (leHf_coind₂ (X := X) (Y := Y) ?_ ?_).1 w σ τ (.inr ⟨h, hf, he⟩)
  · rintro u x y (g | ⟨g, gf, ge⟩)
    · exact StepHY.mono hXH hYF _ _ _ (leHf_iff.1 g)
    · refine ⟨fun v hv => ⟨?_, rf (leR_of_le g) ge v hv⟩, fun v hv π k C P hm => .inl (.inl (gf v hv π k C P hm))⟩
      obtain ⟨hne, -, hc, -⟩ := hE u y ge v hv
      refine Head.match_imp_corr (fun x' y' hcr g' => ?_) (le_match g hv)
      obtain ⟨hs, hy⟩ := Head.corr_scomp hcr hne
      refine .inr ⟨g', fun u' hu' π k C P hm => ?_, hc y' hy⟩
      obtain ⟨⟨π', k', o'⟩, hz', e⟩ := Share.duesP_of_scomp x hs (dead u') _ hm
      cases e
      exact gf u' (hv.trans hu') π' k C P hz'
  · rintro u x y (g | ⟨g, ge⟩)
    · exact fun v hv => Head.matchRf_mono hXH hYF (leF_iff.1 g v hv)
    · exact rf g ge

end BorrowCheck.BL
