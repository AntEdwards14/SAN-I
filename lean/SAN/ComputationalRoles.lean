import SAN.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

set_option linter.style.header false

/-!
# Chapter 4.1. Which nodes can share a computational role?

Equal node weights, one shared hard assignment, and a free real latent matrix.
The target T acts on column vectors. Row i describes the output at i, while
column i describes the response to a unit input at i.
-/

namespace SAN.Roles
noncomputable section
open scoped Classical

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Complete input and output behavior of a node under T. -/
def signature (T : Matrix N N ℝ) (i : N) : (N → ℝ) × (N → ℝ) :=
  (fun j => T i j, fun j => T j i)

omit [Fintype N] in
theorem signature_eq_iff (T : Matrix N N ℝ) (i j : N) :
    signature T i = signature T j ↔ (∀ k, T i k = T j k) ∧ (∀ k, T k i = T k j) := by
  simp only [signature, Prod.mk.injEq, funext_iff]

/-- The shared encoder and decoder use the same nonempty groups. -/
def hard (π : N → M) (hs : Function.Surjective π) : SoftAssignment N M where
  P i k := if π i = k then 1 else 0
  nonneg i k := by split <;> norm_num
  row_sum i := by simp
  col_mass_pos k := by
    obtain ⟨i, hi⟩ := hs k
    apply Finset.sum_pos'
    · intro j _
      split <;> norm_num
    · exact ⟨i, Finset.mem_univ i, by simp [hi]⟩

/-- Entries of P C D⁻¹ Pᵀ, where D contains the column masses of P. -/
def effective (S : SoftAssignment N M) (C : Matrix M M ℝ) : Matrix N N ℝ :=
  fun i j => ∑ a, S.P i a * ∑ b, C a b * (S.colMass b)⁻¹ * S.P j b

lemma hard_entry (π : N → M) (hs : Function.Surjective π) (C : Matrix M M ℝ) (i j : N) :
    effective (hard π hs) C i j = C (π i) (π j) * ((hard π hs).colMass (π j))⁻¹ := by
  simp [effective, hard]

/-- Pick one representative per group and undo the averaging of input group b. -/
def compress (T : Matrix N N ℝ) (π : N → M) (hs : Function.Surjective π) :
    Matrix M M ℝ :=
  fun a b => T (Function.surjInv hs a) (Function.surjInv hs b) * (hard π hs).colMass b

/-- Exact formula even when the partition is lossy. -/
lemma compress_entry (T : Matrix N N ℝ) (π : N → M) (hs : Function.Surjective π)
    (i j : N) :
    effective (hard π hs) (compress T π hs) i j =
      T (Function.surjInv hs (π i)) (Function.surjInv hs (π j)) := by
  have h : (hard π hs).colMass (π j) ≠ 0 := ((hard π hs).col_mass_pos (π j)).ne'
  rw [hard_entry]
  unfold compress
  rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

/-- Theorem 4.1. A partition works exactly iff it only merges equal signatures. -/
theorem exact_iff (T : Matrix N N ℝ) (π : N → M) (hs : Function.Surjective π) :
    (∃ C, effective (hard π hs) C = T) ↔
      ∀ i j, π i = π j → signature T i = signature T j := by
  constructor
  · rintro ⟨C, rfl⟩ i j hij
    rw [signature_eq_iff]
    constructor <;> intro k <;> simp only [hard_entry, hij]
  · intro h
    refine ⟨compress T π hs, ?_⟩
    ext i j
    rw [compress_entry]
    have he (k : N) := (signature_eq_iff T _ k).mp
      (h _ k (Function.surjInv_eq hs (π k)))
    exact ((he i).1 _).trans ((he j).2 _)

/-- Occupied roles, indexed by the distinct row/column pairs. -/
abbrev Role (T : Matrix N N ℝ) := Set.range (signature T)

def role (T : Matrix N N ℝ) (i : N) : Role T := ⟨signature T i, i, rfl⟩

omit [Fintype N] in
theorem role_surjective (T : Matrix N N ℝ) : Function.Surjective (role T) := by
  rintro ⟨_, i, rfl⟩
  exact ⟨i, rfl⟩

theorem role_exact (T : Matrix N N ℝ) :
    ∃ C, effective (hard (role T) (role_surjective T)) C = T := by
  apply (exact_iff T _ _).mpr
  exact fun _ _ h => congrArg Subtype.val h

/-- Every exact partition admits a unique map onto the canonical roles. -/
theorem factors_through (T : Matrix N N ℝ) (π : N → M) (hs : Function.Surjective π)
    (h : ∃ C, effective (hard π hs) C = T) :
    ∃! f : M → Role T, ∀ i, f (π i) = role T i := by
  have hh := (exact_iff T π hs).mp h
  refine ⟨fun a => role T (Function.surjInv hs a), ?_, ?_⟩
  · intro i
    exact Subtype.ext (hh _ i (Function.surjInv_eq hs _))
  · intro g hg
    funext a
    simpa only [Function.surjInv_eq] using hg (Function.surjInv hs a)

/-- The number of distinct signatures is the minimum hard-assignment width. -/
theorem role_minimal (T : Matrix N N ℝ) (π : N → M) (hs : Function.Surjective π)
    (h : ∃ C, effective (hard π hs) C = T) :
    Fintype.card (Role T) ≤ Fintype.card M := by
  obtain ⟨f, hf, _⟩ := factors_through T π hs h
  apply Fintype.card_le_of_surjective f
  intro a
  obtain ⟨i, rfl⟩ := role_surjective T a
  exact ⟨π i, hf i⟩

/-- Compare all incoming and outgoing coefficients within each group. -/
def closeRoles (T : Matrix N N ℝ) (π : N → M) (δ : ℝ) : Prop :=
  ∀ i j, π i = π j → ∀ k, |T i k - T j k| ≤ δ ∧ |T k i - T k j| ≤ δ

/-- Necessary condition for entrywise accuracy ε. -/
theorem close_of_approx (T : Matrix N N ℝ) (π : N → M) (hs : Function.Surjective π)
    (C : Matrix M M ℝ) (ε : ℝ)
    (h : ∀ i j, |effective (hard π hs) C i j - T i j| ≤ ε) :
    closeRoles T π (2 * ε) := by
  intro i j hij k
  let U := effective (hard π hs) C
  obtain ⟨hr, hc⟩ := (signature_eq_iff U i j).mp
    ((exact_iff U π hs).mp ⟨C, rfl⟩ i j hij)
  have bound (a b c : ℝ) (ha : |c - a| ≤ ε) (hb : |c - b| ≤ ε) : |a - b| ≤ 2 * ε := by
    rw [two_mul]
    exact (abs_sub_le a c b).trans (add_le_add ((abs_sub_comm a c).trans_le ha) hb)
  constructor
  · apply bound _ _ (U i k) (h i k)
    rw [hr k]
    exact h j k
  · apply bound _ _ (U k i) (h k i)
    rw [hc k]
    exact h k j

/-- Sufficient condition. One representative per group gives entrywise error ≤ 2δ. -/
theorem approx_of_close (T : Matrix N N ℝ) (π : N → M) (hs : Function.Surjective π)
    (δ : ℝ) (h : closeRoles T π δ) (i j : N) :
    |effective (hard π hs) (compress T π hs) i j - T i j| ≤ 2 * δ := by
  rw [compress_entry, two_mul]
  have he (a b : N) := h _ a (Function.surjInv_eq hs (π a)) b
  exact (abs_sub_le _ (T i (Function.surjInv hs (π j))) _).trans
    (add_le_add (he i _).1 (he j i).2)

/-! ### 4.2. A separation on the very same target matrix -/

/-- A scalar mixing coordinate strictly between zero and one. -/
def twoRoles [Nonempty N] (u : N → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, u i < 1) :
    SoftAssignment N Bool where
  P i k := if k then u i else 1 - u i
  nonneg i k := by cases k <;> simp [le_of_lt (hu i), le_of_lt (hv i)]
  row_sum i := by simp
  col_mass_pos k := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    cases k <;> simp [hu i, hv i]

/-- The rank-one target u uᵀ admits a two-slot soft realization. -/
theorem soft_two_exact [Nonempty N] (u : N → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, u i < 1) :
    ∃ C, effective (twoRoles u hu hv) C = (fun i j => u i * u j : Matrix N N ℝ) := by
  let S := twoRoles u hu hv
  have h : S.colMass true ≠ 0 := (S.col_mass_pos true).ne'
  refine ⟨fun a b => if a = true ∧ b = true then S.colMass true else 0, ?_⟩
  ext i j
  change effective S _ i j = u i * u j
  simp only [effective, Fintype.sum_bool, and_self, Bool.false_eq_true, and_false,
    false_and, ite_true, ite_false, zero_mul, mul_zero, add_zero, mul_inv_cancel₀ h, one_mul]
  rfl

/-- Distinct positive coordinates force any exact hard realization to use ≥ N slots. -/
theorem hard_needs_all (u : N → ℝ) (hu : ∀ i, 0 < u i) (hinj : Function.Injective u)
    (π : N → M) (hs : Function.Surjective π)
    (h : ∃ C, effective (hard π hs) C = (fun i j => u i * u j : Matrix N N ℝ)) :
    Fintype.card N ≤ Fintype.card M := by
  apply Fintype.card_le_of_injective π
  intro i j hij
  have he := ((signature_eq_iff _ i j).mp ((exact_iff _ π hs).mp h i j hij)).1 i
  exact hinj (mul_right_cancel₀ (hu i).ne' he)

end
end SAN.Roles
