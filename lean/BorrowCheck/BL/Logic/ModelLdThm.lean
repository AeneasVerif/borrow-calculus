module

public import BorrowCheck.BL.Logic.ModelLdPres
public import BorrowCheck.BL.Logic.ModelLdBracket

@[expose] public section

/-! THEOREM N (`complete-proof-final.md` §1.7): every step of the lodger's model keeps the invariants. The table's
    invariant is read with its recorded views forgotten, and a view only names a shown island (`lodger-r12.md`
    §4.1): `PartLog.views`' `req q i.code` is not kept by a check-in. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Seat
open Islands (IWorld)
open Islands.IWorld (dead)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

/-- The table with its recorded views forgotten. -/
def St.noViews (st : St W C) : St W C := { st with views := [] }

theorem Seat.Locked.congr {st st' : St W C} (hg : ∀ t, st'.get t = st.get t) (hw : st'.w = st.w) {t : Slot}
    {u : Finset Atom} (h : Locked st t u) : Locked st' t u := by
  induction h with
  | root hi hk hc => exact .root (by rw [hg]; exact hi) hk hc
  | key _ hi hc hj hk he ih => exact .key ih (by rw [hg]; exact hi) hc (by rw [hg]; exact hj) hk he
  | shown _ hi hc hj hk he ih => exact .shown ih (by rw [hg]; exact hi) hc (by rw [hg]; exact hj) hk he
  | claim _ hi hc he hd ih => exact .claim ih (by rw [hg]; exact hi) hc he (by rw [hw]; exact hd)

theorem InvLog.noViews {st : St W C} {L : Slot → C → Prop} (hI : InvLog st L) : InvLog st.noViews L where
  part := { hI.part with views := fun _ _ h => by cases h }
  bound := hI.bound
  wf := hI.wf
  deadCode := hI.deadCode
  live := hI.live
  rd := hI.rd.transfer rfl (fun _ _ i hi => ⟨i, hi, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩) hI.rd.shown
  gone := hI.gone
  exact := hI.exact

namespace Lodger

variable [Liens W C]

/-- A recorded view names a shown island. -/
def ViewsShow (st : St W C) : Prop := ∀ s q, (s, q) ∈ st.views → ∃ i, st.get s = some i ∧ i.kind = .show

def LSt.nv (ls : LSt W C) : LSt W C := ls.withSt ls.st.noViews

/-- The invariants of THEOREM N. -/
structure LInvV (ls : LSt W C) : Prop where
  base : LInv ls.nv
  views : ViewsShow ls.st

theorem LInv.nv {ls : LSt W C} (hL : LInv ls) : LInv ls.nv :=
  ⟨hL.inv.noViews, hL.exactAll, hL.log, hL.finSat, hL.clProm, hL.root,
    fun z hz hn hd => (hL.z1 z hz hn hd).imp fun _ ⟨hi, hc, hl⟩ => ⟨hi, hc, Seat.Locked.congr (st := ls.st) (st' := ls.nv.st) (fun _ => rfl) rfl hl⟩,
    hL.idx, hL.issTab, hL.cap⟩

/-- A step, read on the table without views. -/
theorem LStep.nv {ls ls' : LSt W C} (h : LStep ls ls') :
    ∃ ls₁, (LStep ls.nv ls₁ ∨ ls₁ = ls.nv) ∧ ls₁.nv = ls'.nv := by
  cases h with
  | lend a c p f hp => exact ⟨_, .inl (.lend a c p f hp), rfl⟩
  | lendShow a c f hp => exact ⟨_, .inl (.lendShow a c f hp), rfl⟩
  | take s i P c₀ f hp => exact ⟨_, .inl (.take s i P c₀ f hp), rfl⟩
  | put s i P c₀ f c' f' hp => exact ⟨_, .inl (.put s i P c₀ f c' f' hp), rfl⟩
  | retag s i m hp => exact ⟨_, .inl (.retag s i m hp), rfl⟩
  | drop s i hp => exact ⟨_, .inl (.drop s i hp), rfl⟩
  | dropClaim s p hp => exact ⟨_, .inl (.dropClaim s p hp), rfl⟩
  | dropShow s i hp => exact ⟨_, .inl (.dropShow s i hp), rfl⟩
  | addView s c _ => exact ⟨_, .inr rfl, rfl⟩
  | kill A hp => exact ⟨_, .inl (.kill A hp), rfl⟩
  | constrain a b hp => exact ⟨_, .inl (.constrain a b hp), rfl⟩
  | gout s i c f hp => exact ⟨_, .inl (.gout s i c f hp), rfl⟩
  | gin s i c' f' hp => exact ⟨_, .inl (.gin s i c' f' hp), rfl⟩
  | issueRoot t i c f hi hk hc => exact ⟨_, .inl (.issueRoot t i c f hi hk hc), rfl⟩
  | issueChild z e t d j c f hz he hc hj hjc => exact ⟨_, .inl (.issueChild z e t d j c f hz he hc hj hjc), rfl⟩
  | finFz z hz hd => exact ⟨_, .inl (.finFz z hz hd), rfl⟩
  | finIn z t k j c₁ f hz he hd hj hc => exact ⟨_, .inl (.finIn z t k j c₁ f hz he hd hj hc), rfl⟩
  | finCl t p j c f hl hd hj hc => exact ⟨_, .inl (.finCl t p j c f hl hd hj hc), rfl⟩

section Laws

variable [Laws W C]

/-- A shown island stays shown. -/
theorem show_kept {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') {t : Slot} {j : Isl C}
    (hj : ls.st.get t = some j) (hk : j.kind = .show) : ∃ j', ls'.st.get t = some j' ∧ j'.kind = .show := by
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, -⟩
  · obtain ⟨j', h', -, hk'⟩ := TabStep.prom (hL.tab hs) hj; exact ⟨j', h', hk' hk⟩
  · obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    obtain ⟨j₁, h₁, -, hk₁⟩ := TabStep.prom (stepRL_tab (stepRL_of h1) hL.inv.part) hj
    obtain ⟨j', h', -, hk'⟩ := TabStep.prom (stepRL_tab (stepRL_of h2) (lend_inv hL.inv hp).part) h₁
    exact ⟨j', h', hk' (hk₁ hk)⟩
  · show ∃ j', (ls.st.take s i .key c f).get t = some j' ∧ _
    rw [get_take _ _ _ hp.2.1]
    by_cases ht : t = s
    · rw [ite_eq_left ht]; rw [ht, hp.2.1] at hj; cases hj; exact ⟨_, rfl, hk⟩
    · rw [ite_eq_right ht]; exact ⟨j, hj, hk⟩
  · show ∃ j', (ls.st.put s i .key c' c' f').get t = some j' ∧ _
    rw [get_put _ _ _ _ hp.1]
    by_cases ht : t = s
    · rw [ite_eq_left ht]; rw [ht, hp.1] at hj; cases hj; exact ⟨_, rfl, hk⟩
    · rw [ite_eq_right ht]; exact ⟨j, hj, hk⟩
  · rw [hst]; exact ⟨j, hj, hk⟩

/-- `InvLog` at the registry's log across every step from a table without views, the bracket included. -/
theorem invLog_step_nv {ls ls' : LSt W C} (hL : LInv ls) (hv : ls.st.views = []) (h : LStep ls ls') :
    InvLog ls'.st ls'.Lg := by
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, -, -, ⟨hF, -⟩ | ⟨-, t, c, f, hF, -⟩⟩
  · exact stepXL_invLog hL.inv hL.exactAll hs
  · obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    exact stepXL_invLog (stepXL_invLog hL.inv hL.exactAll h1) (stepXL_exactAll hL.exactAll h1) h2
  · exact gout_inv hL.inv hp
  · exact gin_inv hL.inv hp fun q hq => by rw [hv] at hq; cases hq
  · show InvLog ls'.st (LJ ls'.F); rw [hst, hF]; exact hL.inv
  · show InvLog ls'.st (LJ ls'.F); rw [hst, hF]; exact hL.inv.mono (LJ.mono (Set.subset_insert _ _))

theorem lInv_step_nv [LienLaws W C] {ls ls' : LSt W C} (hL : LInv ls) (hv : ls.st.views = [])
    (h : LStep ls ls') : LInv ls' := by
  obtain ⟨hE, hlog, hfs, hcp, hr, hz, hi, hit, hc⟩ := hL.step_parts h
  exact ⟨invLog_step_nv hL hv h, hE, hlog, hfs, hcp, hr, hz, hi, hit, hc⟩

theorem views_step {ls ls' : LSt W C} (hL : LInvV ls) (h : LStep ls ls') : ViewsShow ls'.st := by
  obtain ⟨ls₁, h₁, he⟩ := h.nv
  have hk : ∀ t j, ls.st.get t = some j → j.kind = .show → ∃ j', ls'.st.get t = some j' ∧ j'.kind = .show := by
    intro t j hj hkj
    have hg : ls₁.nv.st.get t = ls'.nv.st.get t := congrArg (fun l : LSt W C => l.st.get t) he
    change ls₁.st.get t = ls'.st.get t at hg
    rw [← hg]
    rcases h₁ with h₁ | rfl
    · exact show_kept hL.base h₁ hj hkj
    · exact ⟨j, hj, hkj⟩
  have hold : ∀ s q, (s, q) ∈ ls.st.views → ∃ i, ls'.st.get s = some i ∧ i.kind = .show := fun s q hq => by
    obtain ⟨j, hj, hkj⟩ := hL.views s q hq; exact hk s j hj hkj
  cases h with
  | addView s c hp =>
    intro t q hq
    rcases List.mem_cons.1 hq with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨i, hi, -, he', -⟩ := hL.base.inv.part.show_agree _ _ (.inl hp)
      refine ⟨i, hi, ?_⟩
      cases hk : i.kind
      · simp [Isl.keyEnd, hk] at he'
      · rfl
    · exact hold t q h
  | lendShow a c f hp =>
    intro t q hq
    rcases List.mem_cons.1 hq with h | h
    · rw [(Prod.mk.inj h).1]
      have h0 : (ls.st.lend a c c c f).get ⟨a, ls.st.next⟩ = some (St.shownIsl c f) := by
        rw [St.get_lend, ite_eq_left rfl]; rfl
      refine ⟨{ St.shownIsl c f with kind := .show }, ?_, rfl⟩
      show ((ls.st.lend a c c c f).share ⟨a, ls.st.next⟩ (St.shownIsl c f)).get _ = _
      rw [St.get_upd (st' := (ls.st.lend a c c c f).share ⟨a, ls.st.next⟩ (St.shownIsl c f)) h0 rfl, ite_eq_left rfl]
    · exact hold t q h
  | _ => exact hold

/-- Weakened `theorem_N` for `kill A`: needs only the weakened `kill_inv_weak` premises. -/
theorem theorem_N_kill_weak [LienLaws W C] {ls : LSt W C} {A : Finset Atom} (hL : LInvV ls)
    (hbusy : ∀ s, End.busy s ∈ ls.st.O → ¬ Islands.Newly ls.st.w (IWorld.kill ls.st.w A.toList) s.atom)
    (hslots : ∀ s i, ls.st.get s = some i → i.stage ≠ .gone → i.stage ≠ .opened → i.keyed = true →
      Islands.Newly ls.st.w (IWorld.kill ls.st.w A.toList) s.atom →
      (i.kind = .key .edit → Sat ls.Lg (dead ls.st.w) (IWorld.kill ls.st.w A.toList) i.code i.prom) ∧
      (i.kind = .key .own → ∃ R, Codes.unf (W := W) ls.Lg (dead ls.st.w) i.code R ∧
        Codes.le (IWorld.kill ls.st.w A.toList) R i.prom ∧
        ∀ v', IWorld.le (IWorld.kill ls.st.w A.toList) v' → Codes.settles v' R)) :
    LInvV (ls.withSt (ls.st.kill A)) := by
  have hwv : IWorld.le ls.st.w (IWorld.kill ls.st.w A.toList) := IWorld.le_kill _ _
  have hD : ∀ a, dead ls.st.w a → dead (IWorld.kill ls.st.w A.toList) a := fun _ h => IWorld.dead_mono hwv h
  have hB := hL.base
  have hnv : (ls.withSt (ls.st.kill A)).nv = ls.nv.withSt (ls.nv.st.kill A) := rfl
  refine ⟨?_, fun s q hq => hL.views s q hq⟩
  rw [hnv]
  refine ⟨kill_inv_weak hB.inv hbusy hslots, hB.exactAll,
    ⟨hB.log.1, fun t c f hm => (hB.log.2 t c f hm).imp fun i ⟨hi, h⟩ =>
      ⟨hi, h.imp_right fun ⟨hd, hs⟩ => ⟨hD _ hd, hs⟩⟩⟩,
    fun t c f hm i hi hk => (hB.finSat t c f hm i hi hk).mono (fun _ _ x => x) hD hwv,
    clProm_kill A hB.clProm,
    fun z hz hfl hnd => (hB.root z hz hfl fun hd => hnd (hD _ hd)).imp fun i ⟨hi, hk, hg, hs⟩ =>
      ⟨hi, hk, hg, LienLaws.same_mono (fun _ _ x => x) hD hs⟩,
    fun z hz hn hl => (hB.z1 z hz hn fun a ha hd => hl a ha (hD _ hd)).imp fun i ⟨hi, hhs, hlk⟩ =>
      ⟨hi, hhs, by
        have hlk_mono : ∀ {t B}, Locked ls.nv.st t B → Locked (ls.nv.st.kill A) t B := by
          intro t B h
          induction h with
          | root hi hk hc => exact .root hi hk hc
          | key _ hi hc hj hk he ih => exact .key ih hi hc hj hk he
          | shown _ hi hc hj hk he ih => exact .shown ih hi hc hj hk he
          | claim _ hi hc he hd ih => exact .claim ih hi hc he (hD _ hd)
        exact hlk_mono hlk⟩,
    hB.idx, hB.issTab, hB.cap⟩

/-- THEOREM N. -/
theorem theorem_N [LienLaws W C] {ls ls' : LSt W C} (hL : LInvV ls) (h : LStep ls ls') : LInvV ls' := by
  refine ⟨?_, views_step hL h⟩
  obtain ⟨ls₁, h₁ | rfl, he⟩ := h.nv
  · rw [← he]; exact (lInv_step_nv hL.base rfl h₁).nv
  · rw [← he]; exact hL.base.nv

end Laws

end Lodger

end BorrowCheck.BL.Islands2
