import SAN.RoleSpace
import Mathlib.LinearAlgebra.Matrix.Trace

set_option linter.style.header false

/-!
# Chapter 4.4. Optimal computation for a fixed assignment

Equal node weights and an unrestricted real latent map. No rank assumption.
-/

namespace SAN.Roles
noncomputable section
open Matrix

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Orthogonal projection specified by symmetry, image containment and
identity on all assignment columns. -/
structure RoleProjector (S : SoftAssignment N M) (Q : Matrix N N ℝ) : Prop where
  symm : Qᵀ = Q
  into : Q.mulVecLin.range ≤ S.P.mulVecLin.range
  fixes : Q * S.P = S.P

theorem roleProjector_exists (S : SoftAssignment N M) :
    ∃ Q, RoleProjector S Q := by
  let P := S.P
  let K := Pᵀ * P
  obtain ⟨G, hg⟩ := recover K
  have hk := hg K le_rfl
  let Q := P * G * Pᵀ
  have hf : Q * P = P := by
    have h : P * (G * K) = P := by
      apply Matrix.mulVec_injective
      funext x
      rw [← mulVec_mulVec, ← sub_eq_zero, ← Matrix.mulVec_sub]
      change _ ∈ P.mulVecLin.ker
      rw [← Matrix.ker_mulVecLin_transpose_mul_self]
      change K *ᵥ ((G * K) *ᵥ x - x) = 0
      rw [Matrix.mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hk, sub_self]
    simpa only [Q, K, Matrix.mul_assoc] using h
  have ht : Q * Qᵀ = Qᵀ := by
    have e : Qᵀ = P * (P * G)ᵀ := by rw [show Q = P * G * Pᵀ from rfl,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [e, ← Matrix.mul_assoc, hf]
  have hs := congrArg Matrix.transpose ht
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ht] at hs
  refine ⟨Q, hs, ?_, hf⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨G *ᵥ Pᵀ *ᵥ x, by change P *ᵥ _ = Q *ᵥ x; rw [mulVec_mulVec, mulVec_mulVec]⟩

variable {S : SoftAssignment N M} {Q : Matrix N N ℝ}

private lemma left_iff (h : RoleProjector S Q) (X : Matrix N N ℝ) :
    Q * X = X ↔ X.mulVecLin.range ≤ S.P.mulVecLin.range := by
  constructor
  · intro e
    rintro _ ⟨x, rfl⟩
    exact h.into ⟨X *ᵥ x, by change Q *ᵥ _ = X *ᵥ x; rw [mulVec_mulVec, e]⟩
  · intro r
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y, hy⟩ := r ⟨x, rfl⟩
    change S.P *ᵥ y = X *ᵥ x at hy
    rw [← mulVec_mulVec, ← hy, mulVec_mulVec, h.fixes]

theorem RoleProjector.idem (h : RoleProjector S Q) : Q * Q = Q :=
  (left_iff h Q).mpr h.into

theorem projected_iff (h : RoleProjector S Q) (X : Matrix N N ℝ) :
    (∃ C, effective S C = X) ↔ Q * X = X ∧ X * Q = X := by
  have e : X * Q = X ↔ Q * Xᵀ = Xᵀ := by
    rw [← Matrix.transpose_inj (A := X * Q), Matrix.transpose_mul, h.symm]
  rw [exact_space_iff, shared, sup_le_iff, sup_le_iff, e, left_iff h, left_iff h]
  exact and_iff_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (one_mem S)))

/-- Squared Frobenius norm. -/
def sqF (X : Matrix N N ℝ) : ℝ := (Xᵀ * X).trace

theorem sqF_entries (X : Matrix N N ℝ) :
    sqF X = ∑ j, ∑ i, (X i j) ^ 2 := by
  simp [sqF, Matrix.trace, Matrix.mul_apply, pow_two]

theorem sqF_nonneg (X : Matrix N N ℝ) : 0 ≤ sqF X := by
  rw [sqF_entries]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqF_eq_zero (X : Matrix N N ℝ) : sqF X = 0 ↔ X = 0 := by
  rw [sqF_entries]
  constructor
  · intro e
    ext i j
    have a := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp e j (Finset.mem_univ j)
    have b := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp a i (Finset.mem_univ i)
    simpa using b
  · rintro rfl
    simp

lemma left_split (h : RoleProjector S Q) (X Y : Matrix N N ℝ)
    (hy : Q * Y = Y) :
    sqF (X - Y) = sqF (X - Q * X) + sqF (Q * X - Y) := by
  let A := X - Q * X
  let B := Q * X - Y
  have hb : Q * B = B := by
    unfold B
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h.idem, hy]
  have hab : Aᵀ * B = 0 := by
    unfold A
    rw [Matrix.transpose_sub, Matrix.transpose_mul, h.symm, Matrix.sub_mul,
      Matrix.mul_assoc, hb, sub_self]
  have hba := congrArg Matrix.transpose hab
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at hba
  have e : X - Y = A + B := (sub_add_sub_cancel X (Q * X) Y).symm
  change sqF (X - Y) = sqF A + sqF B
  rw [e, sqF, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hab, hba, add_zero, zero_add, Matrix.trace_add]
  rfl

private lemma sqF_transpose (X : Matrix N N ℝ) : sqF Xᵀ = sqF X := by
  rw [sqF, Matrix.transpose_transpose, Matrix.trace_mul_comm, sqF]

lemma right_split (h : RoleProjector S Q) (X Y : Matrix N N ℝ)
    (hy : Y * Q = Y) :
    sqF (X - Y) = sqF (X - X * Q) + sqF (X * Q - Y) := by
  have e := congrArg Matrix.transpose hy
  rw [Matrix.transpose_mul, h.symm] at e
  rw [← sqF_transpose (X - Y), ← sqF_transpose (X - X * Q),
    ← sqF_transpose (X * Q - Y)]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, h.symm]
  exact left_split h _ _ e

theorem projected_attained (h : RoleProjector S Q) (T : Matrix N N ℝ) :
    ∃ C, effective S C = Q * T * Q := by
  apply (projected_iff h _).mpr
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.idem]
  · rw [Matrix.mul_assoc (Q * T), h.idem]

/-- First discard the invisible input, then the inaccessible output on
the retained input. The two contributions do not double count. -/
theorem routing_loss (h : RoleProjector S Q) (T : Matrix N N ℝ) :
    sqF (T - Q * T * Q) = sqF (T - T * Q) + sqF (T * Q - Q * T * Q) :=
  right_split h T _ (by rw [Matrix.mul_assoc (Q * T), h.idem])

/-- The excess error of any latent matrix is exactly its squared distance
in node space from the projected operator. -/
theorem projection_loss (h : RoleProjector S Q) (T : Matrix N N ℝ) (C : Matrix M M ℝ) :
    sqF (T - effective S C) =
      sqF (T - Q * T * Q) + sqF (Q * T * Q - effective S C) := by
  obtain ⟨hl, hr⟩ := (projected_iff h _).mp ⟨C, rfl⟩
  rw [right_split h T _ hr, left_split h (T * Q) _ hl,
    ← Matrix.mul_assoc, routing_loss h, add_assoc]

/-- Theorem 4.4. The minimum is attained. All minimizers induce the same map. -/
theorem optimal_latent (h : RoleProjector S Q) (T : Matrix N N ℝ) :
    (∃ C, effective S C = Q * T * Q) ∧
    ∀ C, (∀ B, sqF (T - effective S C) ≤ sqF (T - effective S B)) ↔
      effective S C = Q * T * Q := by
  obtain ⟨D, hd⟩ := projected_attained h T
  refine ⟨⟨D, hd⟩, fun C => ⟨fun hc => ?_, fun he B => ?_⟩⟩
  · have e := hc D
    rw [hd, projection_loss h, add_le_iff_nonpos_right] at e
    exact (sub_eq_zero.mp ((sqF_eq_zero _).mp (le_antisymm e (sqF_nonneg _)))).symm
  · rw [he, projection_loss h T B]
    exact le_add_of_nonneg_right (sqF_nonneg _)

/-- The fixed-width objective for Section 4.5. -/
theorem retained_energy (h : RoleProjector S Q) (T : Matrix N N ℝ) :
    sqF T = sqF (T - Q * T * Q) + sqF (Q * T * Q) := by
  have e := right_split h T 0 (Matrix.zero_mul _)
  rw [sub_zero, sub_zero] at e
  have f := left_split h (T * Q) 0 (Matrix.mul_zero _)
  rw [sub_zero, sub_zero, ← Matrix.mul_assoc] at f
  rw [routing_loss h T, add_assoc, ← f]
  exact e

/-- A single lift G works for all targets. -/
theorem lift_exists (h : RoleProjector S Q) :
    ∃ G : Matrix M N ℝ, S.P * G = Q := by
  obtain ⟨L, hl⟩ := recover S.P
  exact ⟨L * Q, by rw [← Matrix.mul_assoc, hl Q h.into]⟩

/-- The column mass factor on the right undoes aggregation normalization. -/
theorem latent_formula (h : RoleProjector S Q) (T : Matrix N N ℝ)
    (G : Matrix M N ℝ) (hg : S.P * G = Q) :
    effective S (Matrix.of fun a b => (G * T * Gᵀ) a b * S.colMass b) = Q * T * Q := by
  let B := G * T * Gᵀ
  have e : effective S (Matrix.of fun a b => B a b * S.colMass b) = S.P * (B * S.Pᵀ) := by
    ext i j
    simp only [effective, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have cancel (b : M) (x : ℝ) : S.colMass b * ((S.colMass b)⁻¹ * x) = x := by
      have hc : S.colMass b ≠ 0 := (S.col_mass_pos b).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    simp only [mul_assoc, cancel]
  have ht := congrArg Matrix.transpose hg
  rw [Matrix.transpose_mul, h.symm] at ht
  rw [e]
  unfold B
  rw [Matrix.mul_assoc (G * T), ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg]

end
end SAN.Roles
