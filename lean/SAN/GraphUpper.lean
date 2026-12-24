import SAN.GraphLower
set_option linter.style.header false

/-! # C3. Witnesses via equal projection angles, and the exact reversal. -/
namespace SAN.Roles.Cover.Graph
noncomputable section
open Matrix Module Finset

variable {J I N : Type*} [Fintype J] [DecidableEq J] [Fintype N] [Nonempty N]
  {Z : Matrix N J ℝ} {ε : ℝ} {m : ℕ}

omit [DecidableEq J] in
private lemma cubic_bound (E : Matrix J J ℝ) (et : Eᵀ = E)
    {t : ℝ} (ht : 0 ≤ t) (cub : E * E * E = t • E) (x : J → ℝ) :
    (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ t * (x ⬝ᵥ x) := by
  let y := E *ᵥ x
  have a : x ⬝ᵥ (E *ᵥ y) = y ⬝ᵥ y := by
    rw [← dotProduct_transpose_mulVec, et]
  have b : (E *ᵥ y) ⬝ᵥ (E *ᵥ y) = t * (y ⬝ᵥ y) := by
    rw [← dotProduct_transpose_mulVec, et]
    have g : E *ᵥ (E *ᵥ y) = t • y := by
      unfold y
      rw [mulVec_mulVec, mulVec_mulVec, cub, smul_mulVec]
    rw [g, dotProduct_smul, smul_eq_mul]
  have cs : (x ⬝ᵥ (E *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * ((E *ᵥ y) ⬝ᵥ (E *ᵥ y)) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x (E *ᵥ y)
  rw [a,b] at cs
  change y ⬝ᵥ y ≤ _
  by_cases hp : 0 < y ⬝ᵥ y
  · apply le_of_mul_le_mul_left _ hp
    linarith
  · exact le_trans (le_of_not_gt hp) (mul_nonneg ht (by
      simp only [dotProduct]
      exact sum_nonneg fun _ _ => mul_self_nonneg _))

omit [DecidableEq J] in
private lemma projected_error {D P : Matrix J J ℝ} {c t : ℝ}
    (dd : D * D = D) (pp : P * P = P)
    (dp : D * P * D = (1 - t) • D) (ct : c * (1 - t) = 1) :
    let Y := c • (P * D * P)
    (D-Y) * (D-Y) * (D-Y) = t • (D-Y) := by
  intro Y
  have dy : D * Y = D * P := by
    unfold Y
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dp, Matrix.smul_mul,
      smul_smul, ct, one_smul]
  have py : P * Y = Y := by
    unfold Y
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have d : D * Y * D = (1 - t) • D := by rw [dy, dp]
  have y : Y * D * Y = (1 - t) • Y := by
    rw [Matrix.mul_assoc, dy]
    unfold Y
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P D P,
      Matrix.mul_assoc P (D * P) D, dp, Matrix.mul_smul, Matrix.smul_mul, smul_comm,
      Matrix.mul_assoc]
  have yy : Y * Y = Y := by
    change c • (P * D * P) * Y = Y
    rw [Matrix.smul_mul, Matrix.mul_assoc, py, Matrix.mul_assoc, dy, ← Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.mul_sub, dd, yy, d, y,
    Matrix.mul_assoc D Y Y, Matrix.mul_assoc Y D D]
  module

open LinearMap in
private lemma realize (h : Modes Z) (s : I → Finset J) (P : Matrix J J ℝ)
    (pt : Pᵀ = P) (pp : P * P = P) (rank : P.trace + 1 ≤ (m : ℝ))
    (he : 0 ≤ ε) {t c : ℝ} (ht : 0 ≤ t) (le : t ≤ ε ^ 2) (ct : c * (1 - t) = 1)
    (iso : ∀ i, mask (s i) * P * mask (s i) = (1 - t) • mask (s i)) :
    GroupFits (tasks Z s) m ε := by
  let R := P.mulVecLin.range.map Z.mulVecLin
  let U := R ⊔ Submodule.span ℝ {(1 : N → ℝ)}
  have hu : (1 : N → ℝ) ∈ U := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have small : finrank ℝ U ≤ m := by
    have e : IsIdempotentElem P.toLin' := by
      change P.toLin' ∘ₗ P.toLin' = P.toLin'
      rw [← Matrix.toLin'_mul, pp]
    have tr : P.trace = (P.rank : ℝ) := by
      rw [← Matrix.trace_toLin'_eq, e.isProj_range.trace]
      rfl
    rw [tr] at rank
    have b : P.rank + 1 ≤ m := by exact_mod_cast rank
    have a : finrank ℝ R ≤ P.rank := Submodule.finrank_map_le _ _
    have d := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℝ {(1 : N → ℝ)})
    rw [finrank_span_singleton (by exact one_ne_zero)] at d
    unfold U
    omega
  obtain ⟨K, fk, S, hk, _, hr⟩ := positive_basis U hu
  refine ⟨K, fk, S, hk.le.trans small, fun i => ?_⟩
  let D := mask (s i)
  let A := c • (P * D * P)
  let Y := Z * A * Zᵀ
  have dt : Dᵀ = D := by simp [D, mask]
  have dd : D * D = D := by
    ext a b
    by_cases ha : a ∈ s i <;> simp [D, mask, diagonal_apply, ha]; grind
  have at' : Aᵀ = A := by simp [A, transpose_mul, dt, pt, Matrix.mul_assoc]
  have yt : Yᵀ = Y := by simp [Y, transpose_mul, at', Matrix.mul_assoc]
  have pa : P * A = A := by
    unfold A
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp]
  have yr : Y.mulVecLin.range ≤ U := by
    rintro _ ⟨x, rfl⟩
    apply Submodule.mem_sup_left
    refine ⟨A *ᵥ (Zᵀ *ᵥ x), ⟨A *ᵥ (Zᵀ *ᵥ x), ?_⟩, ?_⟩
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec _ P A, pa]
    · simp only [Y, Matrix.mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]
  obtain ⟨C,hc⟩ := (exact_space_iff S Y).mpr (by
    rw [hr, shared, yt]
    exact sup_le (sup_le yr yr) le_sup_right)
  refine ⟨C, ?_⟩
  rw [hc]
  refine ⟨he, fun x => ?_⟩
  have energy (z : N → ℝ) : ∑ k, z k ^ 2 = z ⬝ᵥ z := by simp [dotProduct, sq]
  rw [energy, energy, show tasks Z s i - Y = Z * (D-A) * Zᵀ by
        simp [tasks, Y, D, Matrix.mul_sub, Matrix.sub_mul],
      ← mulVec_mulVec, ← mulVec_mulVec, h.preserve]
  have cb := cubic_bound (D-A) (by rw [transpose_sub, dt, at']) ht
    (projected_error dd pp (iso i) ct) (Zᵀ *ᵥ x)
  exact cb.trans (mul_le_mul le (h.contract x)
    (by simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _) (sq_nonneg _))

variable {X : Matrix N V ℝ}

private def block : Matrix V V ℝ :=
  Matrix.of fun i j => if i.val < 3 ↔ j.val < 3 then 1 / 3 else 0

private lemma idem : block * block = block := by
  ext a b
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
    norm_num [block, Matrix.mul_apply, V, Fin.sum_univ_succ, ha, hb]

private lemma separated (i : V) :
    mask (cycle i) * (1 - block) * mask (cycle i) = (1 - (1 / 3:ℝ)) • mask (cycle i) := by
  have sep : ∀ i a b : V, a ∈ cycle i → b ∈ cycle i →
      (a.val < 3 ↔ b.val < 3) → a = b := by decide
  ext a b
  simp only [mask, mul_diagonal, diagonal_mul, block,
    Matrix.smul_apply, smul_eq_mul, diagonal_apply]
  by_cases ha : a ∈ cycle i
  · by_cases hb : b ∈ cycle i
    · by_cases e : a = b
      · subst b
        norm_num [ha]
      · have ne := mt (sep i a b ha hb) e
        simp [ha, hb, e, ne]
    · have ne : a ≠ b := by grind
      simp [hb,ne]
  · simp [ha]

theorem cycle_upper (h : Modes X) (he : 0 ≤ ε) (low : 1 / 3 ≤ ε ^ 2) :
    Feasible (tasks X cycle) 5 1 ε := by
  rw [single_library]
  apply realize h cycle (1 - block) _ _ _ he (by norm_num : (0:ℝ) ≤ 1 / 3) low
    (by norm_num : (3 / 2:ℝ) * (1 - 1 / 3) = 1) separated
  · suffices blockᵀ = block by rw [transpose_sub, transpose_one, this]
    ext i j
    simp only [block, transpose_apply, of_apply]
    split_ifs <;> tauto
  · rw [Matrix.sub_mul, Matrix.mul_sub block, idem, Matrix.mul_one, Matrix.one_mul,
      sub_self, sub_zero]
  · norm_num [trace_sub, trace_one, block, trace, V, Fin.sum_univ_succ, Matrix.one_apply]

theorem triangles_upper (h : Modes X) (he : 0 ≤ ε) (low : 1 / 3 ≤ ε ^ 2) :
    Feasible (tasks X triangles) 6 1 ε := by
  apply (mass_iff h triangles he).mpr
  refine ⟨fun _ => 1 / 6, fun _ => by norm_num, by norm_num [V], fun i => ?_⟩
  apply le_trans _ low
  fin_cases i <;> norm_num [triangles]

private def side (i : V) : Fin 2 := if i.val < 3 then 0 else 1
private def support (k : Fin 2) : Finset V := if k = 0 then {0,1,2} else {3,4,5}

theorem triangles_two_upper (h : Modes X) (he : 0 ≤ ε) :
    Feasible (tasks X triangles) 4 2 ε := by
  refine ⟨side,fun k _ => ?_⟩
  let s := fun i : {i // side i = k} => triangles i.val
  change GroupFits (tasks X s) 4 ε
  apply realize h s (mask (support k)) _ _ _ he le_rfl (sq_nonneg ε)
    (by norm_num : (1:ℝ) * (1 - 0) = 1)
  · intro i
    have sub : s i ⊆ support k := by
      have a : ∀ i : V, triangles i ⊆ support (side i) := by decide
      unfold s
      simpa only [i.property] using a i.val
    ext a b
    by_cases mem : a ∈ s i
    · simp [mask, diagonal_apply, mem, sub mem]; grind
    · simp [mask, diagonal_apply, mem]
  · simp [mask]
  · ext a b
    by_cases mem : a ∈ support k <;> simp [mask, diagonal_apply, mem]; grind
  · have card : (support k).card = 3 := by exact (by decide : ∀ k, (support k).card = 3) k
    norm_num [mask, trace_diagonal, card]

/-- Reversal for the actual SAN widths at every tolerance in the interval. -/
theorem reversal (h : Modes X) (he : 0 ≤ ε) (low : 1 / 3 ≤ ε ^ 2) (high : ε ^ 2 < 1 / 2) :
    roleBudget (tasks X cycle) (L := 1) (by decide) he = 5 ∧
    roleBudget (tasks X triangles) (L := 1) (by decide) he = 6 ∧
    roleBudget (tasks X cycle) (L := 2) (by decide) he = 5 ∧
    roleBudget (tasks X triangles) (L := 2) (by decide) he = 4 := by
  have a := (roleBudget_le _ (by decide : 0 < 1) he 5).mpr (cycle_upper h he low)
  have b := (roleBudget_le _ (by decide : 0 < 1) he 6).mpr (triangles_upper h he low)
  have c := (roleBudget_le _ (by decide : 0 < 2) he 5).mpr
    (feasible_mono (cycle_upper h he low) le_rfl (by decide) le_rfl)
  have d := (roleBudget_le _ (by decide : 0 < 2) he 4).mpr (triangles_two_upper h he)
  have x := mt (roleBudget_le (tasks X cycle) (by decide : 0 < 2) he 4).mp (cycle_two_lower h high)
  have y := mt (roleBudget_le (tasks X triangles) (by decide : 0 < 2) he 3).mp
    (triangles_two_lower h high)
  have z := mt (roleBudget_le (tasks X triangles) (by decide : 0 < 1) he 5).mp
    (fun f => (not_le.mpr high) (triangles_lower h f))
  have w := roleBudget_antitone (tasks X cycle) (by decide : 0 < 1) he
    (by decide : 1 ≤ 2) le_rfl
  omega

end
end SAN.Roles.Cover.Graph
