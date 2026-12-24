import SAN.TemplateGains

set_option linter.style.header false

/-! # C3. From SAN feasibility to a two-dimensional discarded plane. -/
namespace SAN.Roles.Cover.Graph
noncomputable section
open Matrix Module Finset

abbrev V := Fin 6
def triangles : V → Finset V := ![{0,1}, {1,2}, {0,2}, {3,4}, {4,5}, {3,5}]
def cycle : V → Finset V := ![{0,3}, {1,3}, {1,4}, {2,4}, {2,5}, {0,5}]

variable {N J I : Type*} [Fintype N] [Fintype J] [Nonempty N]
  {Z : Matrix N J ℝ} {ε : ℝ} {m : ℕ}

open LinearMap in
lemma missing_dim {Q : Matrix N N ℝ} (h : Modes Z) (hq : Admissible Q m) :
    Fintype.card J + 1 ≤ m + finrank ℝ (Q.mulVecLin.comp Z.mulVecLin).ker := by
  classical
  let f := Q.mulVecLin.comp Z.mulVecLin
  have hr : f.range < Q.mulVecLin.range := by
    refine lt_of_le_of_ne (LinearMap.range_comp_le_range _ _) ?_
    intro e
    obtain ⟨w, hw⟩ := (show (1 : N → ℝ) ∈ f.range by rw [e]; exact ⟨1, hq.2.2.1⟩)
    change Q *ᵥ (Z *ᵥ w) = 1 at hw
    have d : (1 : N → ℝ) ⬝ᵥ (1 : N → ℝ) = 0 := by
      calc
        _ = (Z *ᵥ w) ⬝ᵥ (Qᵀ *ᵥ 1) := by rw [dotProduct_transpose_mulVec, hw]
        _ = 0 := by rw [hq.1, hq.2.2.1, dotProduct_comm, ← dotProduct_transpose_mulVec,
          h.centered, dotProduct_zero]
    exact one_ne_zero (dotProduct_self_eq_zero.mp d)
  have ht : Q.trace = (Q.rank : ℝ) := by
    have e : IsIdempotentElem Q.toLin' := by
      change Q.toLin' ∘ₗ Q.toLin' = Q.toLin'
      rw [← Matrix.toLin'_mul, hq.2.1]
    rw [← Matrix.trace_toLin'_eq, e.isProj_range.trace]
    rfl
  have b := hq.2.2.2
  rw [ht] at b
  have r : Q.rank ≤ m := by exact_mod_cast b
  have dim := (Submodule.finrank_lt_finrank_of_lt hr).trans_le r
  have c := f.finrank_range_add_finrank_ker
  rw [finrank_pi] at c
  change _ ≤ m + finrank ℝ f.ker
  omega

private lemma unit_vec (U : Submodule ℝ (J → ℝ)) (hu : 0 < finrank ℝ U) :
    ∃ u ∈ U, u ⬝ᵥ u = 1 := by
  have : Nontrivial U := Module.finrank_pos_iff.mp hu
  obtain ⟨v,hv⟩ := exists_ne (0 : U)
  have ne : (v : J → ℝ) ≠ 0 := by exact fun e => hv (Subtype.ext e)
  have pos : 0 < v.val ⬝ᵥ v.val :=
    lt_of_le_of_ne (by simpa [dotProduct, sq] using
      (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (v.val j)))
    (Ne.symm (mt dotProduct_self_eq_zero.mp ne))
  refine ⟨(Real.sqrt (v.val ⬝ᵥ v.val))⁻¹ • v.val, U.smul_mem _ v.property, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']

lemma pair_basis (U : Submodule ℝ (J → ℝ)) (hu : 2 ≤ finrank ℝ U) :
    ∃ u ∈ U, ∃ v ∈ U, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 := by
  obtain ⟨u,mem,huu⟩ := unit_vec U (by omega)
  let l : U →ₗ[ℝ] ℝ := {
    toFun := fun v => u ⬝ᵥ v.val
    map_add' := fun a b => dotProduct_add ..
    map_smul' := fun a b => dotProduct_smul .. }
  have eq := l.finrank_range_add_finrank_ker
  have small := Submodule.finrank_le l.range
  rw [finrank_self] at small
  let W := l.ker.map U.subtype
  have hw : 0 < finrank ℝ W := by
    unfold W
    rw [Submodule.finrank_map_subtype_eq]
    omega
  obtain ⟨v,⟨w,hw',rfl⟩,hvv⟩ := unit_vec W hw
  exact ⟨u,mem,w.val,w.property,huu,hvv,hw'⟩

variable [DecidableEq J]

theorem missing_plane (h : Modes Z) {s : I → Finset J}
    (fit : GroupFits (tasks Z s) m ε) (dim : m < Fintype.card J) :
    ∃ u v : J → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
      ∀ i (a b : ℝ), ∑ j ∈ s i, (a * u j + b * v j) ^ 2 ≤ ε ^ 2 * (a ^ 2 + b ^ 2) := by
  obtain ⟨Q,Y,hq,hy⟩ := (group_geometry ..).mp fit
  have d := missing_dim h hq
  let U := (Q.mulVecLin.comp Z.mulVecLin).ker
  obtain ⟨u,hu,v,hv,uu,vv,uv⟩ := pair_basis U (by unfold U; omega)
  refine ⟨u,v,uu,vv,uv,fun i a b => ?_⟩
  let w := a • u + b • v
  have zero : Q *ᵥ (Z *ᵥ w) = 0 := U.add_mem (U.smul_mem a hu) (U.smul_mem b hv)
  have y : Y i *ᵥ (Z *ᵥ w) = 0 := by
    rw [← (hy i).2.1, ← mulVec_mulVec, zero, mulVec_zero]
  have bound := (hy i).2.2.2 (Z *ᵥ w)
  have energy (x : N → ℝ) : ∑ j, x j ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
  have e : w ⬝ᵥ w = a ^ 2 + b ^ 2 := by
    simp [w, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
      dotProduct_comm v u, uv, uu, vv, sq]
  rw [energy, energy, sub_mulVec, y, sub_zero, tasks, ← mulVec_mulVec,
    ← mulVec_mulVec, h.iso, h.preserve, h.preserve, mask_sq, e] at bound
  exact bound

lemma det_nonneg {A B C : ℝ}
    (h : ∀ a b : ℝ, 0 ≤ A * a ^ 2 + 2 * B * a * b + C * b ^ 2) :
    0 ≤ A * C - B ^ 2 := by
  have ha : 0 ≤ A := by linarith [h 1 0]
  have hc : 0 ≤ C := by linarith [h 0 1]
  rcases ha.eq_or_lt with he | hp
  · subst A
    rcases hc.eq_or_lt with he | hp
    · subst C
      linarith [h 1 (-B)]
    · apply nonneg_of_mul_nonneg_left _ hp
      linarith [h C (-B)]
  · apply nonneg_of_mul_nonneg_left _ hp
    linarith [h (-B) A]

def Edge (t x y u v : ℝ) : Prop :=
  ∀ a b : ℝ, (a * x + b * y) ^ 2 + (a * u + b * v) ^ 2 ≤ t * (a ^ 2 + b ^ 2)

private lemma minor {t x y u v : ℝ} (h : Edge t x y u v) :
    0 ≤ (t - x ^ 2 - u ^ 2) * (t - y ^ 2 - v ^ 2) - (-(x * y + u * v)) ^ 2 := by
  apply det_nonneg
  intro a b
  linarith [h a b]

/-- Summing the three pair determinants rules out trace above 2t. -/
theorem triangle {t x y u v p q : ℝ}
    (a : Edge t x y u v) (b : Edge t u v p q) (c : Edge t x y p q) :
    x ^ 2 + y ^ 2 + u ^ 2 + v ^ 2 + p ^ 2 + q ^ 2 ≤ 2 * t := by
  let S := x ^ 2 + y ^ 2 + u ^ 2 + v ^ 2 + p ^ 2 + q ^ 2
  have small : S ≤ 3 * t := by
    unfold S
    linarith [a 1 0, a 0 1, b 1 0, b 0 1, c 1 0, c 0 1]
  have bound : 0 ≤ (2 * t-S) * (6 * t-S) := by
    unfold S
    linarith only [minor a, minor b, minor c,
      sq_nonneg (x ^ 2 + u ^ 2 + p ^ 2 - y ^ 2 - v ^ 2 - q ^ 2), sq_nonneg (x * y + u * v + p * q)]
  change S ≤ _
  by_contra! h
  exact (not_lt_of_ge bound) (mul_neg_of_neg_of_pos (by linarith) (by linarith))

theorem triangles_lower {X : Matrix N V ℝ} (h : Modes X)
    (fit : Feasible (tasks X triangles) 5 1 ε) : 1 / 2 ≤ ε ^ 2 := by
  obtain ⟨u,v,uu,vv,_,edges⟩ := missing_plane h ((single_library ..).mp fit) (by decide)
  have pair (i j k : V) (e : triangles i = {j,k}) (ne : j ≠ k) :
      Edge (ε ^ 2) (u j) (v j) (u k) (v k) := by
    intro a b
    simpa [e, ne] using edges i a b
  have l := triangle (pair 0 0 1 rfl (by decide)) (pair 1 1 2 rfl (by decide))
    (pair 2 0 2 rfl (by decide))
  have r := triangle (pair 3 3 4 rfl (by decide)) (pair 4 4 5 rfl (by decide))
    (pair 5 3 5 rfl (by decide))
  simp [dotProduct,V,Fin.sum_univ_succ] at uu vv
  linarith

/-- Two tasks sharing a template must have union size below m at small error. -/
theorem union_bound (h : Modes Z) {s : I → Finset J} (fit : GroupFits (tasks Z s) m ε)
    (small : ε ^ 2 < 1 / 2) (i j : I) : (s i ∪ s j).card < m := by
  obtain ⟨Q,Y,hq,hy⟩ := (group_geometry ..).mp fit
  let U := (Q.mulVecLin.comp Z.mulVecLin).ker
  let A := s i ∪ s j
  let f : U →ₗ[ℝ] (↥(Aᶜ) → ℝ) := {
    toFun := fun w k => w.val k.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have ker : f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have eq : f w = 0 := hw
    have energy (x : N → ℝ) : ∑ k, x k ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    have ub (r : I) : ∑ k ∈ s r, w.val k ^ 2 ≤ ε ^ 2 * (w.val ⬝ᵥ w.val) := by
      have zero : Q *ᵥ (Z *ᵥ w.val) = 0 := w.property
      have y : Y r *ᵥ (Z *ᵥ w.val) = 0 := by
        rw [← (hy r).2.1, ← mulVec_mulVec, zero, mulVec_zero]
      have b := (hy r).2.2.2 (Z *ᵥ w.val)
      rw [energy, energy, sub_mulVec, y, sub_zero, tasks, ← mulVec_mulVec,
        ← mulVec_mulVec, h.iso, h.preserve, h.preserve, mask_sq] at b
      exact b
    have total : w.val ⬝ᵥ w.val = ∑ k ∈ A, w.val k ^ 2 := by
      rw [show w.val ⬝ᵥ w.val = ∑ k, w.val k ^ 2 by simp [dotProduct, sq]]
      symm
      apply sum_subset (subset_univ _)
      intro k _ hk
      have e : w.val k = 0 := congrFun eq ⟨k, mem_compl.mpr hk⟩
      simp [e]
    have cap : (∑ k ∈ s i ∪ s j, w.val k ^ 2) + (∑ k ∈ s i ∩ s j, w.val k ^ 2) =
        (∑ k ∈ s i, w.val k ^ 2) + (∑ k ∈ s j, w.val k ^ 2) := sum_union_inter
    have pos : 0 ≤ ∑ k ∈ s i ∩ s j, w.val k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    change w = 0
    apply Subtype.ext
    apply dotProduct_self_eq_zero.mp
    change w.val ⬝ᵥ w.val = 0
    have nn : 0 ≤ w.val ⬝ᵥ w.val := total.symm ▸ sum_nonneg fun _ _ => sq_nonneg _
    by_contra ne
    have a := mul_lt_mul_of_pos_right small (nn.lt_of_ne (Ne.symm ne))
    unfold A at total
    linarith [ub i, ub j]
  have d := missing_dim h hq
  have dim := f.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le f.range
  rw [ker, finrank_bot] at dim
  rw [finrank_pi, Fintype.card_coe, card_compl] at cap
  have hA := card_le_univ A
  change A.card < m
  change Fintype.card J + 1 ≤ m + finrank ℝ U at d
  omega

private theorem three {X : Matrix N V ℝ} (h : Modes X) {s : V → Finset V}
    (fit : Feasible (tasks X s) m 2 ε) (small : ε ^ 2 < 1 / 2)
    (a b c : V) (ab : m ≤ (s a ∪ s b).card) (ac : m ≤ (s a ∪ s c).card)
    (bc : m ≤ (s b ∪ s c).card) : False := by
  obtain ⟨g,hg⟩ := fit
  have ne (i j : V) (big : m ≤ (s i ∪ s j).card) : g i ≠ g j := by
    intro eq
    let r := fun k : {k // g k = g i} => s k.val
    exact (not_lt_of_ge big) (union_bound h (s := r) (hg (g i) ⟨⟨i,rfl⟩⟩)
      small ⟨i,rfl⟩ ⟨j,eq.symm⟩)
  have x := ne a b ab
  have y := ne a c ac
  have z := ne b c bc
  omega

theorem cycle_two_lower {X : Matrix N V ℝ} (h : Modes X) (small : ε ^ 2 < 1 / 2) :
    ¬ Feasible (tasks X cycle) 4 2 ε := fun f =>
  three h f small 0 2 4 (by decide) (by decide) (by decide)

theorem triangles_two_lower {X : Matrix N V ℝ} (h : Modes X) (small : ε ^ 2 < 1 / 2) :
    ¬ Feasible (tasks X triangles) 3 2 ε := fun f =>
  three h f small 0 1 2 (by decide) (by decide) (by decide)

end
end SAN.Roles.Cover.Graph
