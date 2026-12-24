import Mathlib.LinearAlgebra.Basis.VectorSpace
import SAN.ComputationalRoles
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.style.header false

/-!
# Chapters 4.2–4.3. Positive stochastic bases and exact latent width

The assignment is shared by both sides. Nodes have equal weight. The latent
matrix is unrestricted and no bound on its norm is assumed.
-/

namespace SAN.Roles
noncomputable section
open Matrix Module

variable {N M : Type*} [Fintype N] [Fintype M]

theorem one_mem (S : SoftAssignment N M) :
    (1 : N → ℝ) ∈ S.P.mulVecLin.range := by
  refine ⟨1, ?_⟩
  ext i
  simp [mulVec, dotProduct, S.row_sum]

variable [Nonempty N]

/-- Centered variations spanning the nonconstant directions. -/
private lemma variations (U : Submodule ℝ (N → ℝ)) (h : (1 : N → ℝ) ∈ U) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (v : K → U),
      Fintype.card K = finrank ℝ U ∧ (∑ k, v k) = 0 ∧
      ∀ W : Submodule ℝ (N → ℝ), (1 : N → ℝ) ∈ W → (∀ k, (v k).val ∈ W) → U ≤ W := by
  classical
  let i := Classical.arbitrary N
  let e : U →ₗ[ℝ] ℝ := (LinearMap.proj i).domRestrict U
  let u : U := ⟨1, h⟩
  have he : e u = 1 := rfl
  have hr : e.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    exact ⟨t • u, by rw [map_smul, he, smul_eq_mul, mul_one]⟩
  let _ : Module.Free ℝ e.ker := Module.Free.of_divisionRing ℝ e.ker
  let b := finBasis ℝ e.ker
  let K := Fin (finrank ℝ e.ker)
  let v : Option K → U := fun k => k.elim (-(∑ a, (b a).val)) (fun a => (b a).val)
  refine ⟨Option K, inferInstance, inferInstance, v, ?_, ?_, ?_⟩
  · have H := e.finrank_range_add_finrank_ker
    rw [hr, finrank_top, finrank_self] at H
    simp [K, ← H, add_comm]
  · rw [Fintype.sum_option]
    exact neg_add_cancel _
  · intro W hw hv x hx
    let y : U := ⟨x, hx⟩
    let z : e.ker := ⟨y - e y • u, by
      rw [LinearMap.mem_ker, map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]⟩
    let L := U.subtype.comp e.ker.subtype
    have hz : L z ∈ W := by
      rw [← b.sum_repr z, map_sum]
      exact W.sum_mem fun k _ => by
        rw [map_smul]
        exact W.smul_mem _ (hv (some k))
    change x - e y • (1 : N → ℝ) ∈ W at hz
    simpa using W.add_mem hz (W.smul_mem (e y) hw)

/-- Every subspace containing constants admits a strictly positive stochastic
basis with exactly as many columns as its dimension. -/
theorem positive_basis (U : Submodule ℝ (N → ℝ)) (h : (1 : N → ℝ) ∈ U) :
    ∃ (K : Type) (_ : Fintype K) (S : SoftAssignment N K),
      Fintype.card K = finrank ℝ U ∧ (∀ i k, 0 < S.P i k) ∧ S.P.mulVecLin.range = U := by
  classical
  obtain ⟨K, fk, nk, v, hc, hz, hv⟩ := variations U h
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : N × K => -(v p.2).val p.1) Finset.univ_nonempty
  let t := |(v p.2).val p.1| + 1
  have ht : 0 < t := by unfold t; positivity
  let a := ((Fintype.card K : ℝ) * t)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ht)
  let B : Matrix N K ℝ := fun i k => a * (t + (v k).val i)
  have pos (i : N) (k : K) : 0 < B i k := by
    apply mul_pos ha
    have hh : -(v k).val i ≤ -(v p.2).val p.1 := hp (i,k) (Finset.mem_univ _)
    unfold t
    linarith [neg_le_abs ((v p.2).val p.1)]
  have row (i : N) : ∑ k, B i k = 1 := by
    have hh := congrArg (fun x : U => x.val i) hz
    have h0 : ∑ k, (v k).val i = 0 := by
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply] using hh
    simp only [B, ← Finset.mul_sum, Finset.sum_add_distrib, h0, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel₀ (ne_of_gt (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ht))
  let S : SoftAssignment N K := ⟨B, fun i k => (pos i k).le, row,
    fun k => Finset.sum_pos (fun i _ => pos i k) Finset.univ_nonempty⟩
  have col (k : K) : S.P.col k = a • (t • (1 : N → ℝ) + (v k).val) := by
    ext i
    change a * (t + (v k).val i) = a * (t * 1 + (v k).val i)
    rw [mul_one]
  refine ⟨K, fk, S, hc, pos, le_antisymm ?_ ?_⟩
  · rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [col]
    exact U.smul_mem a (U.add_mem (U.smul_mem t h) (v k).property)
  · apply hv _ (one_mem S)
    intro k
    let W := S.P.mulVecLin.range
    have hk : a • (t • (1 : N → ℝ) + (v k).val) ∈ W := by
      rw [← col]
      change S.P.col k ∈ S.P.mulVecLin.range
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span (Set.mem_range_self k)
    simpa only [add_sub_cancel_left] using
      W.sub_mem ((W.smul_mem_iff ha.ne').mp hk) (W.smul_mem t (one_mem S))

/-- The smallest common space needed by both sides and the row-sum constraint. -/
def shared (T : Matrix N N ℝ) : Submodule ℝ (N → ℝ) :=
  T.mulVecLin.range ⊔ Tᵀ.mulVecLin.range ⊔ Submodule.span ℝ {1}

def width (T : Matrix N N ℝ) := finrank ℝ (shared T)

omit [Nonempty N] in
private lemma factor (S : SoftAssignment N M) (C : Matrix M M ℝ) :
    effective S C = S.P * (Matrix.of fun a b => C a b * (S.colMass b)⁻¹) * S.Pᵀ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [effective, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]

omit [Nonempty N] in
private lemma range_product (P : Matrix N M ℝ) (B : Matrix M N ℝ) :
    (P * B).mulVecLin.range ≤ P.mulVecLin.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨B *ᵥ x, mulVec_mulVec _ _ _⟩

omit [Nonempty N] in
/-- A single linear decoder that recovers every vector in the column space.
No full-column-rank assumption is needed. -/
lemma recover (P : Matrix N M ℝ) :
    ∃ G : Matrix M N ℝ, ∀ T : Matrix N N ℝ,
      T.mulVecLin.range ≤ P.mulVecLin.range → P * G * T = T := by
  classical
  let f := P.mulVecLin
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l, hl⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' l, ?_⟩
  intro T h
  apply Matrix.mulVec_injective
  funext x
  let y : f.range := ⟨T *ᵥ x, h ⟨x, rfl⟩⟩
  have he : l y.val = g y := DFunLike.congr_fun hl y
  have hr : f (g y) = y.val := congrArg Subtype.val (DFunLike.congr_fun hg y)
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    ← Matrix.toLin'_apply (LinearMap.toMatrix' l), Matrix.toLin'_toMatrix']
  exact (congrArg f he).trans hr

omit [Nonempty N] in
/-- A fixed assignment can implement exactly the maps whose two ranges it covers. -/
theorem exact_space_iff (S : SoftAssignment N M) (T : Matrix N N ℝ) :
    (∃ C, effective S C = T) ↔ shared T ≤ S.P.mulVecLin.range := by
  unfold shared
  rw [sup_le_iff, sup_le_iff]
  constructor
  · rintro ⟨C, rfl⟩
    rw [factor]
    refine ⟨⟨?_, ?_⟩, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (one_mem S))⟩
    · rw [Matrix.mul_assoc]
      exact range_product _ _
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact range_product _ _
  · rintro ⟨⟨ht, hu⟩, _⟩
    obtain ⟨G, hG⟩ := recover S.P
    let B := G * T * Gᵀ
    refine ⟨Matrix.of fun a b => B a b * S.colMass b, ?_⟩
    rw [factor]
    have hb : (Matrix.of fun a b => B a b * S.colMass b * (S.colMass b)⁻¹) = B := by
      ext a b
      have hc : S.colMass b ≠ 0 := (S.col_mass_pos b).ne'
      simp only [Matrix.of_apply, mul_assoc, mul_inv_cancel₀ hc, mul_one]
    change S.P * (Matrix.of fun a b => B a b * S.colMass b * (S.colMass b)⁻¹) * S.Pᵀ = T
    rw [hb]
    have he := congrArg Matrix.transpose (hG Tᵀ hu)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul] at he
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG T ht, Matrix.mul_assoc]
    exact he

omit [Nonempty N] in
theorem width_lower (T : Matrix N N ℝ) (S : SoftAssignment N M)
    (h : ∃ C, effective S C = T) : width T ≤ Fintype.card M :=
  (Submodule.finrank_mono ((exact_space_iff S T).mp h)).trans S.P.rank_le_card_width

/-- The minimum is attained with strictly positive assignments. -/
theorem width_attained (T : Matrix N N ℝ) :
    ∃ (K : Type) (_ : Fintype K) (S : SoftAssignment N K) (C : Matrix K K ℝ),
      Fintype.card K = width T ∧ (∀ i k, 0 < S.P i k) ∧ effective S C = T := by
  have h : (1 : N → ℝ) ∈ shared T :=
    (show Submodule.span ℝ {(1 : N → ℝ)} ≤ shared T from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨K, fk, S, hc, hp, hr⟩ := positive_basis (shared T) h
  obtain ⟨C, he⟩ := (exact_space_iff S T).mpr hr.ge
  exact ⟨K, fk, S, C, hc, hp, he⟩

/-- Theorem 4.3. A budget of at most m roles suffices precisely at this threshold. -/
theorem budget_iff (T : Matrix N N ℝ) (m : ℕ) :
    (∃ (K : Type) (_ : Fintype K) (S : SoftAssignment N K) (C : Matrix K K ℝ),
      Fintype.card K ≤ m ∧ effective S C = T) ↔ width T ≤ m := by
  constructor
  · rintro ⟨K, fk, S, C, hc, he⟩
    exact (width_lower T S ⟨C, he⟩).trans hc
  · intro h
    obtain ⟨K, fk, S, C, hc, _, he⟩ := width_attained T
    exact ⟨K, fk, S, C, hc.le.trans h, he⟩

/-! ### Conditioning: the price of nearly identical roles -/

def blend (t : ℝ) (ht : 0 < t) (hu : t < 1) : SoftAssignment Bool Bool where
  P i k := if i = k then (1 + t) / 2 else (1 - t) / 2
  nonneg i k := by split <;> linarith
  row_sum i := by cases i <;> simp <;> ring
  col_mass_pos k := by cases k <;> simp <;> linarith

def contrast (C : Matrix Bool Bool ℝ) : ℝ :=
  C true true - C true false - C false true + C false false

/-- The assignment attenuates the difference mode twice. -/
theorem blend_contrast (t : ℝ) (ht : 0 < t) (hu : t < 1) (C : Matrix Bool Bool ℝ) :
    contrast (effective (blend t ht hu) C) = t ^ 2 * contrast C := by
  have hm (k : Bool) : (blend t ht hu).colMass k = 1 := by
    cases k <;> simp [SoftAssignment.colMass, blend] <;> ring
  simp only [contrast, effective, hm, inv_one, mul_one, Fintype.sum_bool]
  simp [blend]
  ring

/-- The identity is attainable for every positive t, but its latent contrast
must grow like the inverse square of the separation. -/
theorem blend_identity (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    (∃ C, effective (blend t ht hu) C = 1) ∧
    ∀ C, effective (blend t ht hu) C = 1 → contrast C = 2 / t ^ 2 := by
  constructor
  · apply (exact_space_iff _ _).mpr
    apply le_trans (le_top : _ ≤ ⊤)
    rw [top_le_iff, LinearMap.range_eq_top]
    intro y
    let z := fun i : Bool => ((1 + t) * y i - (1 - t) * y (!i)) / (2 * t)
    refine ⟨z, ?_⟩
    ext i
    change (∑ j, (blend t ht hu).P i j * z j) = y i
    cases i <;> simp [blend, z] <;> field_simp <;> ring
  · intro C he
    have h := blend_contrast t ht hu C
    rw [he, show contrast 1 = 2 by norm_num [contrast, Matrix.one_apply]] at h
    exact (eq_div_iff (pow_ne_zero 2 ht.ne')).mpr ((mul_comm _ _).trans h.symm)

end
end SAN.Roles
