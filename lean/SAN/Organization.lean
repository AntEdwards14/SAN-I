import SAN.RoleFamily

set_option linter.style.header false

/-! # Part I. A finite library of tied read/write assignments.

The task is known before the input. A used label has one assignment, each
task has its own real core, and the bound must hold for every input.
-/

namespace SAN.Roles
noncomputable section
open Matrix Module

variable {N I : Type*} [Fintype N]

/-- Absolute Euclidean operator error, expressed without a choice of matrix norm instance. -/
def Fits (T Y : Matrix N N ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x : N → ℝ, ∑ i, (((T - Y) *ᵥ x) i) ^ 2 ≤ ε ^ 2 * ∑ i, (x i) ^ 2

theorem fits_zero (T Y : Matrix N N ℝ) : Fits T Y 0 ↔ Y = T := by
  classical
  constructor
  · intro h
    have e : T - Y = 0 := by
      ext i j
      have a := h.2 (Pi.single j 1)
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at a
      have b := (Finset.single_le_sum (f := fun k => (((T - Y) *ᵥ Pi.single j 1) k) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
        (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))
    exact (sub_eq_zero.mp e).symm
  · rintro rfl
    simp [Fits]

/-- A common assignment for the entire indexed group. -/
def GroupFits (T : I → Matrix N N ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (S : SoftAssignment N K),
    Fintype.card K ≤ m ∧ ∀ i, ∃ C, Fits (T i) (effective S C) ε

/-- Only occupied labels consume a template. Empty labels impose no constraints. -/
def Feasible (T : I → Matrix N N ℝ) (m L : ℕ) (ε : ℝ) : Prop :=
  ∃ g : I → Fin L, ∀ j, Nonempty {i // g i = j} →
    GroupFits (fun i : {i // g i = j} => T i.val) m ε

theorem feasible_exact [Nonempty N] (T : I → Matrix N N ℝ) (m L : ℕ) :
    Feasible T m L 0 ↔ ∃ g : I → Fin L, ∀ j, Nonempty {i // g i = j} →
      finrank ℝ (familySpace (fun i : {i // g i = j} => T i.val)) ≤ m := by
  unfold Feasible
  apply exists_congr
  intro g
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  simpa only [GroupFits, fits_zero] using
    static_budget (fun i : {i // g i = j} => T i.val) m

theorem feasible_mono {T : I → Matrix N N ℝ} {m m' L L' : ℕ} {ε ε' : ℝ}
    (h : Feasible T m L ε) (hm : m ≤ m') (hl : L ≤ L') (he : ε ≤ ε') :
    Feasible T m' L' ε' := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun i => Fin.castLE hl (g i), ?_⟩
  rintro j ⟨⟨i, rfl⟩⟩
  obtain ⟨K, fk, S, hk, hs⟩ := hg (g i) ⟨⟨i, rfl⟩⟩
  refine ⟨K, fk, S, hk.trans hm, ?_⟩
  rintro ⟨k, hki⟩
  obtain ⟨C, hc⟩ := hs ⟨k, Fin.ext (congrArg (fun t : Fin L' => t.val) hki)⟩
  refine ⟨C, hc.1.trans he, fun x => (hc.2 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 he 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable [Nonempty N]

theorem full_budget (T : I → Matrix N N ℝ) {L : ℕ} {ε : ℝ}
    (hl : 0 < L) (he : 0 ≤ ε) : Feasible T (Fintype.card N) L ε := by
  apply feasible_mono (L := L) (m := Fintype.card N) (ε := 0) _ le_rfl le_rfl he
  apply (feasible_exact ..).mpr
  refine ⟨fun _ => ⟨0, hl⟩, fun j _ => ?_⟩
  simpa only [finrank_pi] using
    (Submodule.finrank_le (familySpace (fun i : {_i : I // (⟨0, hl⟩ : Fin L) = j} => T i.val)))

open scoped Classical in
/-- Minimum per-template role budget. The hypotheses exclude an empty library and negative error. -/
def roleBudget (T : I → Matrix N N ℝ) {L : ℕ} {ε : ℝ} (hl : 0 < L) (he : 0 ≤ ε) : ℕ :=
  Nat.find (show ∃ m, Feasible T m L ε from ⟨_, full_budget T hl he⟩)

theorem roleBudget_le (T : I → Matrix N N ℝ) {L : ℕ} {ε : ℝ}
    (hl : 0 < L) (he : 0 ≤ ε) (m : ℕ) :
    roleBudget T hl he ≤ m ↔ Feasible T m L ε := by
  classical
  let ex : ∃ k, Feasible T k L ε := ⟨_, full_budget T hl he⟩
  exact ⟨fun h => feasible_mono (Nat.find_spec ex) h le_rfl le_rfl,
    fun h => Nat.find_min' ex h⟩

theorem roleBudget_bounds [Nonempty I] (T : I → Matrix N N ℝ) {L : ℕ} {ε : ℝ}
    (hl : 0 < L) (he : 0 ≤ ε) :
    1 ≤ roleBudget T hl he ∧ roleBudget T hl he ≤ Fintype.card N := by
  refine ⟨?_, (roleBudget_le T hl he _).mpr (full_budget T hl he)⟩
  obtain ⟨g, hg⟩ := (roleBudget_le T hl he _).mp le_rfl
  let i := Classical.arbitrary I
  obtain ⟨K, fk, S, hk, _⟩ := hg (g i) ⟨⟨i, rfl⟩⟩
  apply le_trans _ hk
  apply Fintype.card_pos_iff.mpr
  by_contra! h
  have := S.row_sum (Classical.arbitrary N)
  simp at this

theorem roleBudget_antitone (T : I → Matrix N N ℝ) {L L' : ℕ} {ε ε' : ℝ}
    (hl : 0 < L) (he : 0 ≤ ε) (h : L ≤ L') (e : ε ≤ ε') :
    roleBudget T (hl.trans_le h) (he.trans e) ≤ roleBudget T hl he :=
  (roleBudget_le ..).mpr (feasible_mono ((roleBudget_le T hl he _).mp le_rfl) le_rfl h e)

end
end SAN.Roles
