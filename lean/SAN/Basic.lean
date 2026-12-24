import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.style.header false

/-!
# Soft Assignment Networks (SAN) — Core Definitions & Basic Properties

This file formalizes fixed soft assignment matrices `P ∈ ℝ^{N×M}` and
the induced smoothing kernel `K = P D⁻¹ Pᵀ`.
-/

namespace SAN

noncomputable section

/-- A fixed soft assignment matrix `P ∈ ℝ^{N×M}` with nonnegative entries,
row sums equal to 1, and strictly positive column masses. -/
structure SoftAssignment (N M : Type*) [Fintype N] [Fintype M] where
  P : Matrix N M ℝ
  nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j : M, P i j = 1
  col_mass_pos : ∀ j, 0 < ∑ i : N, P i j

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Column mass vector `c = Pᵀ 1`. -/
def SoftAssignment.colMass (S : SoftAssignment N M) (j : M) : ℝ :=
  ∑ i : N, S.P i j

/-- Induced smoothing kernel `K = P D⁻¹ Pᵀ`. -/
def SoftAssignment.kernel (S : SoftAssignment N M) : Matrix N N ℝ :=
  fun i i' => ∑ j : M, S.P i j * (S.colMass j)⁻¹ * S.P i' j

/-- `K` is symmetric. -/
theorem SoftAssignment.kernel_symm (S : SoftAssignment N M) :
    S.kernel.transpose = S.kernel := by
  ext i i'
  simp only [Matrix.transpose_apply, kernel]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `K` is entrywise nonnegative. -/
theorem SoftAssignment.kernel_nonneg (S : SoftAssignment N M) (i i' : N) :
    0 ≤ S.kernel i i' := by
  refine Finset.sum_nonneg fun j _ => ?_
  have hc : 0 ≤ (S.colMass j)⁻¹ := inv_nonneg.mpr (le_of_lt (S.col_mass_pos j))
  exact mul_nonneg (mul_nonneg (S.nonneg i j) hc) (S.nonneg i' j)

/-- Row sums of `K` equal 1 (`K 1 = 1`). -/
theorem SoftAssignment.kernel_row_sum (S : SoftAssignment N M) (i : N) :
    ∑ i' : N, S.kernel i i' = 1 := by
  simp only [kernel]
  rw [Finset.sum_comm]
  have hterm : ∀ j : M, ∑ i' : N, S.P i j * (S.colMass j)⁻¹ * S.P i' j = S.P i j := by
    intro j
    rw [← Finset.mul_sum]
    have hne : S.colMass j ≠ 0 := ne_of_gt (S.col_mass_pos j)
    change S.P i j * (S.colMass j)⁻¹ * S.colMass j = S.P i j
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  simp_rw [hterm]
  exact S.row_sum i

/-- Column sums of `K` equal 1 (`1ᵀ K = 1ᵀ`), making `K` doubly stochastic. -/
theorem SoftAssignment.kernel_col_sum (S : SoftAssignment N M) (i' : N) :
    ∑ i : N, S.kernel i i' = 1 := by
  have hsymm : ∀ i : N, S.kernel i i' = S.kernel i' i := by
    intro i
    have h := congr_fun (congr_fun S.kernel_symm i') i
    simpa [Matrix.transpose_apply] using h
  simp_rw [hsymm]
  exact S.kernel_row_sum i'

end

end SAN
