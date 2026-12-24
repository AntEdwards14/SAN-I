import SAN.RoleProjection
import Mathlib.LinearAlgebra.Trace

set_option linter.style.header false

/-!
# Chapter 4.5. Choosing a shared computational subspace

A spectral certificate for the sum of input and output losses. The true
two-sided squared loss is within a factor two, and exact for a commuting
certified projector. The constant direction is mandatory.
-/

namespace SAN.Roles
noncomputable section
open Matrix LinearMap

variable {N M K : Type*} [Fintype N] [Fintype M] [Fintype K]
variable {S : SoftAssignment N M} {R : SoftAssignment N K}
variable {Q V : Matrix N N ℝ}

def loss (T Q : Matrix N N ℝ) := sqF (T - Q * T * Q)

def joint (T : Matrix N N ℝ) := T * Tᵀ + Tᵀ * T

def marginal (T Q : Matrix N N ℝ) := sqF (T - Q * T) + sqF (T - T * Q)

private lemma left_energy (h : RoleProjector S Q) (X : Matrix N N ℝ) :
    sqF X = sqF (X - Q * X) + sqF (Q * X) := by
  simpa using left_split h X 0 (Matrix.mul_zero _)

private lemma right_energy (h : RoleProjector S Q) (X : Matrix N N ℝ) :
    sqF X = sqF (X - X * Q) + sqF (X * Q) := by
  simpa using right_split h X 0 (Matrix.zero_mul _)

private lemma gram (h : RoleProjector S Q) (X : Matrix N N ℝ) :
    (Q * (X * Xᵀ)).trace = sqF (Q * X) := by
  rw [sqF, Matrix.transpose_mul, h.symm,
    ← Matrix.mul_assoc (Xᵀ * Q), Matrix.mul_assoc Xᵀ Q Q, h.idem,
    Matrix.trace_mul_cycle Xᵀ Q X, Matrix.trace_mul_comm Q]

theorem marginal_trace (h : RoleProjector S Q) (T : Matrix N N ℝ) :
    marginal T Q = 2 * sqF T - (Q * joint T).trace := by
  have e : (Q * (Tᵀ * T)).trace = sqF (T * Q) := by
    have a := gram h Tᵀ
    rw [Matrix.transpose_transpose] at a
    rw [a, sqF, sqF, Matrix.transpose_mul, Matrix.transpose_transpose, h.symm,
      Matrix.transpose_mul, h.symm, Matrix.trace_mul_comm (T * Q)]
  unfold marginal joint
  rw [Matrix.mul_add, Matrix.trace_add, gram h, e]
  linarith only [left_energy h T, right_energy h T]

/-- The marginal objective counts the block invisible on both sides twice. -/
theorem double_count (h : RoleProjector S Q) (T : Matrix N N ℝ) :
    marginal T Q = loss T Q + sqF ((T - Q * T) - (T - Q * T) * Q) := by
  have e := right_energy h (T - Q * T)
  rw [Matrix.sub_mul] at e
  rw [marginal, loss, routing_loss h, Matrix.sub_mul]
  linarith only [e]

theorem marginal_bounds (h : RoleProjector S Q) (T : Matrix N N ℝ) :
    loss T Q ≤ marginal T Q ∧ marginal T Q ≤ 2 * loss T Q := by
  constructor
  · rw [double_count h]
    exact le_add_of_nonneg_right (sqF_nonneg _)
  · have e := right_energy h (Q * T)
    rw [marginal, loss]
    linarith only [e, left_energy h T, retained_energy h T, routing_loss h T,
      sqF_nonneg (Q * T - Q * T * Q), sqF_nonneg (T * Q - Q * T * Q)]

theorem commuting_loss (h : RoleProjector S Q) (T : Matrix N N ℝ)
    (hc : Q * T = T * Q) : marginal T Q = 2 * loss T Q := by
  rw [marginal, loss, hc, Matrix.mul_assoc, h.idem, two_mul]

theorem projector_trace (h : RoleProjector S Q) : Q.trace = (Q.rank : ℝ) := by
  classical
  have e : IsIdempotentElem Q.toLin' := by
    change Q.toLin' ∘ₗ Q.toLin' = Q.toLin'
    rw [← Matrix.toLin'_mul, h.idem]
  rw [← Matrix.trace_toLin'_eq, e.isProj_range.trace]
  rfl

/-- The constant mode is present for every admissible competitor. -/
def constantRows (a : N → ℝ) : Matrix N N ℝ := Matrix.of fun _ j => a j

private lemma constant_fixed (h : RoleProjector S Q) (a : N → ℝ) :
    Q * constantRows a = constantRows a := by
  let B : Matrix M N ℝ := Matrix.of fun _ j => a j
  have e : S.P * B = constantRows a := by
    ext i j
    simp [Matrix.mul_apply, B, constantRows, ← Finset.sum_mul, S.row_sum]
  rw [← e, ← Matrix.mul_assoc, h.fixes]

/-- A checkable threshold decomposition. B contains the selected positive
excess above the threshold, F the rejected deficit. The two constant-row
terms allow arbitrary coupling of the constant mode to its complement. -/
structure Threshold [DecidableEq N] (T Q : Matrix N N ℝ) (c : ℝ)
    (a : N → ℝ) (B F : Matrix N N ℝ) : Prop where
  nonneg : 0 ≤ c
  decomp : joint T = c • (1 : Matrix N N ℝ) + (constantRows a + (constantRows a)ᵀ)
    + B * Bᵀ - F * Fᵀ
  keep : Q * B = B
  drop : Q * F = 0

variable [DecidableEq N] {T B F : Matrix N N ℝ} {c : ℝ} {a : N → ℝ}

private lemma score (h : RoleProjector S Q)
    (hd : joint T = c • (1 : Matrix N N ℝ) + (constantRows a + (constantRows a)ᵀ)
      + B * Bᵀ - F * Fᵀ) :
    (Q * joint T).trace = c * (Q.rank : ℝ) + ((constantRows a).trace +
      (constantRows a).trace) + sqF (Q * B) - sqF (Q * F) := by
  have ht : (Q * (constantRows a)ᵀ).trace = (constantRows a).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.trace_transpose ((constantRows a)ᵀ * Q),
      Matrix.transpose_mul, h.symm, Matrix.transpose_transpose, constant_fixed h]
  rw [hd, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    projector_trace h, constant_fixed h, ht, gram h, gram h]

/-- Spectral selection minimizes the sum of the two marginal losses. -/
theorem threshold_min (h : RoleProjector S Q) (v : RoleProjector R V)
    (cert : Threshold T Q c a B F) (budget : V.rank ≤ Q.rank) :
    marginal T Q ≤ marginal T V := by
  rw [marginal_trace h, marginal_trace v, score h cert.decomp, score v cert.decomp,
    cert.keep, cert.drop, show sqF (0 : Matrix N N ℝ) = 0 from (sqF_eq_zero _).mpr rfl]
  have hr : (V.rank : ℝ) ≤ Q.rank := by exact_mod_cast budget
  linarith only [mul_le_mul_of_nonneg_left hr cert.nonneg, left_energy v B,
    sqF_nonneg (B - V * B), sqF_nonneg (V * F)]

/-- At most twice the squared error of any competitor of no greater rank. -/
theorem threshold_two (h : RoleProjector S Q) (v : RoleProjector R V)
    (cert : Threshold T Q c a B F) (budget : V.rank ≤ Q.rank) :
    loss T Q ≤ 2 * loss T V :=
  (marginal_bounds h T).1.trans ((threshold_min h v cert budget).trans (marginal_bounds v T).2)

/-- Exact in the commuting case, including symmetric targets with the
constant vector as an eigenvector and a spectral choice on its complement. -/
theorem threshold_exact (h : RoleProjector S Q) (v : RoleProjector R V)
    (cert : Threshold T Q c a B F) (budget : V.rank ≤ Q.rank)
    (hc : Q * T = T * Q) : loss T Q ≤ loss T V := by
  linarith only [commuting_loss h T hc, threshold_min h v cert budget, (marginal_bounds v T).2]

/-- Measure the missed interactions between retained and discarded modes. -/
def crossing (X W : Matrix N N ℝ) :=
  sqF (W * X - W * X * W) + sqF (X * W - W * X * W)

omit [DecidableEq N] in
theorem crossing_identity (h : RoleProjector S Q) (X : Matrix N N ℝ) :
    2 * loss X Q = marginal X Q + crossing X Q := by
  unfold loss marginal crossing
  linarith only [left_energy h X, right_energy h (Q * X), retained_energy h X,
    routing_loss h X]

/-- A posteriori additive bound, even without commutation. -/
theorem threshold_gap (h : RoleProjector S Q) (v : RoleProjector R V)
    (cert : Threshold T Q c a B F) (budget : V.rank ≤ Q.rank) :
    loss T Q - loss T V ≤ crossing T Q / 2 := by
  linarith only [crossing_identity h T, threshold_min h v cert budget,
    (marginal_bounds v T).2]

/-- Width version against every latent matrix of every competing assignment. -/
theorem width_comparison (h : RoleProjector S Q) (cert : Threshold T Q c a B F)
    (budget : Fintype.card K ≤ Q.rank) (C : Matrix K K ℝ) :
    ∃ D, sqF (T - effective S D) ≤ 2 * sqF (T - effective R C) := by
  obtain ⟨V, v⟩ := roleProjector_exists R
  obtain ⟨D, hd⟩ := projected_attained h T
  have hr : V.rank ≤ Q.rank :=
    (Submodule.finrank_mono v.into).trans (R.P.rank_le_card_width.trans budget)
  refine ⟨D, ?_⟩
  rw [hd, projection_loss v T C]
  have e := threshold_two h v cert hr
  unfold loss at e
  linarith only [e, sqF_nonneg (V * T * V - effective R C)]

end
end SAN.Roles
