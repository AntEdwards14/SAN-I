import SAN.Submodularity
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-! # Part I, B4. One missing role, certified by a fractional edge cover and packing.
The two certificates are inputs. No optimizer or LP duality axiom is used. -/

namespace SAN.Roles.Cover
noncomputable section
open Matrix Module Finset

variable {N J I : Type*} [Fintype N] [Fintype J]

private lemma energy (v : J → ℝ) : v ⬝ᵥ v = ∑ j, v j ^ 2 := by simp [dotProduct, sq]

private lemma pos (v : J → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

private lemma cs (u v : J → ℝ) : (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ u v

/-- The columns are orthonormal modes, orthogonal to the constant direction. -/
structure Modes (Z : Matrix N J ℝ) : Prop where
  iso : ∀ u, Zᵀ *ᵥ (Z *ᵥ u) = u
  centered : Zᵀ *ᵥ 1 = 0

variable {Z : Matrix N J ℝ}

lemma Modes.preserve (h : Modes Z) (u : J → ℝ) :
    (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) = u ⬝ᵥ u := by
  rw [← dotProduct_transpose_mulVec, h.iso]

lemma Modes.contract (h : Modes Z) (x : N → ℝ) :
    (Zᵀ *ᵥ x) ⬝ᵥ (Zᵀ *ᵥ x) ≤ x ⬝ᵥ x := by
  have a := pos (x - Z *ᵥ (Zᵀ *ᵥ x))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h.preserve,
    dotProduct_comm (Z *ᵥ _) x, ← dotProduct_transpose_mulVec] at a
  linarith

/-- E = v wᵀ + w vᵀ - a I, where v is the selected part of unit w. -/
private def correction [DecidableEq J] (w v : J → ℝ) :=
  vecMulVec v w + vecMulVec w v - (v ⬝ᵥ v) • (1 : Matrix J J ℝ)

variable [DecidableEq J]

private lemma action (w v x : J → ℝ) :
    correction w v *ᵥ x = (w ⬝ᵥ x) • v + (v ⬝ᵥ x) • w - (v ⬝ᵥ v) • x := by
  simp only [correction, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    vecMulVec_mulVec]
  ext j
  simp [mul_comm]

private lemma correction_bound (w v x : J → ℝ) (hw : w ⬝ᵥ w = 1)
    (hv : v ⬝ᵥ w = v ⬝ᵥ v) :
    (correction w v *ᵥ x) ⬝ᵥ (correction w v *ᵥ x) ≤ (v ⬝ᵥ v) * (x ⬝ᵥ x) := by
  have h := cs (v - (v ⬝ᵥ v) • w) (x - (w ⬝ᵥ x) • w)
  rw [action]
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hw, hv,
    dotProduct_comm w v, dotProduct_comm x v, dotProduct_comm x w] at h ⊢
  linarith only [h]

private def perp (w : J → ℝ) : Submodule ℝ (J → ℝ) where
  carrier := {x | w ⬝ᵥ x = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; exact (dotProduct_add ..).trans (by rw [show w ⬝ᵥ a = 0 from ha,
    show w ⬝ᵥ b = 0 from hb, add_zero])
  smul_mem' := by intro c a h; exact (dotProduct_smul ..).trans (by rw [show w ⬝ᵥ a = 0 from h,
    smul_zero])

/-- An edge selects coordinates in an orthonormal family. -/
def mask (s : Finset J) : Matrix J J ℝ := diagonal fun j => if j ∈ s then 1 else 0

def tasks (Z : Matrix N J ℝ) (s : I → Finset J) (i : I) := Z * mask (s i) * Zᵀ

lemma mask_sq (s : Finset J) (w : J → ℝ) :
    (mask s *ᵥ w) ⬝ᵥ (mask s *ᵥ w) = ∑ j ∈ s, w j ^ 2 := by
  rw [energy]
  simp [mask, mulVec_diagonal, ite_pow]

private lemma mask_dot (s : Finset J) (w : J → ℝ) :
    (mask s *ᵥ w) ⬝ᵥ w = (mask s *ᵥ w) ⬝ᵥ (mask s *ᵥ w) := by
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [mask, mulVec_diagonal, h]

private def kept (s : Finset J) (w : J → ℝ) :=
  mask s - correction w (mask s *ᵥ w)

private lemma symm (s : Finset J) (w : J → ℝ) : (kept s w)ᵀ = kept s w := by
  simp [kept, correction, mask, transpose_vecMulVec, add_comm]

private lemma kill (s : Finset J) (w : J → ℝ) (hw : w ⬝ᵥ w = 1) :
    kept s w *ᵥ w = 0 := by
  simp only [kept, sub_mulVec, action, hw, one_smul, mask_dot, add_sub_cancel_right, sub_self]

variable [Nonempty N]

theorem upper (h : Modes Z) (s : I → Finset J) (w : J → ℝ) (hw : w ⬝ᵥ w = 1)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ∀ i, ∑ j ∈ s i, w j ^ 2 ≤ ε ^ 2) :
    GroupFits (tasks Z s) (Fintype.card J) ε := by
  let R := (perp w).map Z.mulVecLin
  let U := R ⊔ Submodule.span ℝ {(1 : N → ℝ)}
  have hu : (1 : N → ℝ) ∈ U := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have small : finrank ℝ U ≤ Fintype.card J := by
    have a : perp w ≠ ⊤ := by
      intro e
      have b : w ∈ perp w := e.symm ▸ (show w ∈ (⊤ : Submodule ℝ (J → ℝ)) by trivial)
      exact one_ne_zero (hw.symm.trans b)
    have b := Submodule.finrank_lt a
    rw [finrank_pi] at b
    have c : finrank ℝ R ≤ finrank ℝ (perp w) := Submodule.finrank_map_le _ _
    have d := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℝ {(1 : N → ℝ)})
    rw [finrank_span_singleton (by exact one_ne_zero)] at d
    unfold U
    omega
  obtain ⟨K, fk, S, hk, _, hr⟩ := positive_basis U hu
  refine ⟨K, fk, S, hk.le.trans small, fun i => ?_⟩
  let Y := Z * kept (s i) w * Zᵀ
  have yt : Yᵀ = Y := by simp [Y, transpose_mul, symm, Matrix.mul_assoc]
  have yr : Y.mulVecLin.range ≤ U := by
    rintro _ ⟨x, rfl⟩
    apply Submodule.mem_sup_left
    refine ⟨kept (s i) w *ᵥ (Zᵀ *ᵥ x), ?_, ?_⟩
    · change w ⬝ᵥ (kept (s i) w *ᵥ (Zᵀ *ᵥ x)) = 0
      rw [← symm (s i) w, dotProduct_transpose_mulVec, kill _ _ hw, dotProduct_zero]
    · simp only [Y, Matrix.mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]
  obtain ⟨C, hc⟩ := (exact_space_iff S Y).mpr (by
    rw [hr, shared, yt]
    exact sup_le (sup_le yr yr) le_sup_right)
  refine ⟨C, ?_⟩
  rw [hc]
  refine ⟨he, fun x => ?_⟩
  have a := correction_bound w (mask (s i) *ᵥ w) (Zᵀ *ᵥ x) hw (mask_dot _ _)
  rw [mask_sq] at a
  rw [← energy, ← energy, show tasks Z s i - Y =
      Z * correction w (mask (s i) *ᵥ w) * Zᵀ by
        simp [tasks, Y, kept, Matrix.mul_sub, Matrix.sub_mul],
    ← mulVec_mulVec, ← mulVec_mulVec, h.preserve]
  exact a.trans (mul_le_mul (hs i) (h.contract x) (pos _) (sq_nonneg _))

omit [DecidableEq J] in
open LinearMap in
private lemma missing {Q : Matrix N N ℝ} (h : Modes Z) (hq : Admissible Q (Fintype.card J)) :
    ∃ w : J → ℝ, w ≠ 0 ∧ Q *ᵥ (Z *ᵥ w) = 0 := by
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
  have r : Q.rank ≤ Fintype.card J := by exact_mod_cast b
  have dim := (Submodule.finrank_lt_finrank_of_lt hr).trans_le r
  by_contra! a
  have e : f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    change w = 0
    by_contra hn
    exact a w hn hw
  have c := f.finrank_range_add_finrank_ker
  rw [e, finrank_bot, add_zero, finrank_pi] at c
  exact dim.ne c

theorem lower (h : Modes Z) {s : I → Finset J} {ε : ℝ}
    (fit : GroupFits (tasks Z s) (Fintype.card J) ε) :
    ∃ w : J → ℝ, 0 < w ⬝ᵥ w ∧ ∀ i, ∑ j ∈ s i, w j ^ 2 ≤ ε ^ 2 * (w ⬝ᵥ w) := by
  obtain ⟨Q, Y, hq, hy⟩ := (group_geometry ..).mp fit
  obtain ⟨w, hw, zero⟩ := missing h hq
  refine ⟨w, lt_of_le_of_ne (pos _) (Ne.symm (mt dotProduct_self_eq_zero.mp hw)), fun i => ?_⟩
  have y : Y i *ᵥ (Z *ᵥ w) = 0 := by
    rw [← (hy i).2.1, ← mulVec_mulVec, zero, mulVec_zero]
  have b := (hy i).2.2.2 (Z *ᵥ w)
  rw [← energy, ← energy, sub_mulVec, y, sub_zero, tasks, ← mulVec_mulVec,
    ← mulVec_mulVec, h.iso, h.preserve, h.preserve, mask_sq] at b
  exact b

private lemma sum_div {A : Type*} (s : Finset A) (f : A → ℝ) (b : ℝ) :
    (∑ i ∈ s, f i) / b = ∑ i ∈ s, f i / b := by simp only [div_eq_mul_inv, sum_mul]

variable [Nonempty I]

/-- Reduction to a probability vector on the active coordinates. -/
theorem mass_iff (h : Modes Z) (s : I → Finset J) {ε : ℝ} (he : 0 ≤ ε) :
    Feasible (tasks Z s) (Fintype.card J) 1 ε ↔
      ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ ∀ i, ∑ j ∈ s i, p j ≤ ε ^ 2 := by
  rw [single_library]
  constructor
  · intro a
    obtain ⟨w, hw, hi⟩ := lower h a
    refine ⟨fun j => w j ^ 2 / (w ⬝ᵥ w), fun j => div_nonneg (sq_nonneg _) hw.le, ?_, ?_⟩
    · rw [← sum_div, ← energy, div_self hw.ne']
    · intro i
      rw [← sum_div]
      exact (div_le_iff₀ hw).mpr (hi i)
  · rintro ⟨p, hp, e, hi⟩
    have a (j : J) : Real.sqrt (p j) ^ 2 = p j := Real.sq_sqrt (hp j)
    apply upper h s (fun j => Real.sqrt (p j)) _ he
    · simpa only [a] using hi
    · simpa only [energy, a] using e

variable [Fintype I]

/-- Feasible fractional covering of modes by tasks and its dual packing.
No optimality assumption is needed beyond the equality of the two totals. -/
structure Certificate (s : I → Finset J) (x : J → ℝ) (y : I → ℝ) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  nonnegX : ∀ j, 0 ≤ x j
  nonnegY : ∀ i, 0 ≤ y i
  packing : ∀ i, ∑ j ∈ s i, x j ≤ 1
  covering : ∀ j, 1 ≤ ∑ i, if j ∈ s i then y i else 0
  totalX : ∑ j, x j = ρ
  totalY : ∑ i, y i = ρ

omit [Nonempty N] [Nonempty I] in
private lemma charge {s : I → Finset J} {x : J → ℝ} {y : I → ℝ} {ρ : ℝ}
    (c : Certificate s x y ρ) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    {b : ℝ} (hb : ∀ i, ∑ j ∈ s i, p j ≤ b) :
    ∑ j, p j ≤ b * ρ := by
  calc
    _ ≤ ∑ j, p j * ∑ i, if j ∈ s i then y i else 0 :=
      sum_le_sum fun j _ => le_mul_of_one_le_right (hp j) (c.covering j)
    _ = ∑ i, (∑ j ∈ s i, p j) * y i := by
      simp only [mul_sum, sum_mul, mul_ite, mul_zero]
      rw [sum_comm]
      simp
    _ ≤ ∑ i, b * y i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (c.nonnegY i)
    _ = _ := by rw [← mul_sum, c.totalY]

theorem threshold (h : Modes Z) {s : I → Finset J} {x : J → ℝ} {y : I → ℝ} {ρ : ℝ}
    (c : Certificate s x y ρ) {ε : ℝ} (he : 0 ≤ ε) :
    Feasible (tasks Z s) (Fintype.card J) 1 ε ↔ 1 / ρ ≤ ε ^ 2 := by
  rw [mass_iff h s he]
  constructor
  · rintro ⟨p, hp, e, hi⟩
    exact (div_le_iff₀ c.positive).mpr (e ▸ charge c p hp hi)
  · intro a
    refine ⟨fun j => x j / ρ, fun j => div_nonneg (c.nonnegX j) c.positive.le, ?_, ?_⟩
    · rw [← sum_div, c.totalX, div_self c.positive.ne']
    · intro i
      rw [← sum_div]
      exact (div_le_div_of_nonneg_right (c.packing i) c.positive.le).trans a

theorem one_less [Nonempty J] (h : Modes Z) {s : I → Finset J} {x : J → ℝ}
    {y : I → ℝ} {ρ : ℝ} (c : Certificate s x y ρ) :
    bestError (tasks Z s) (Fintype.card J) 1 = Real.sqrt (1 / ρ) := by
  have b := bestError_least (tasks Z s) (m := Fintype.card J) (L := 1)
    Fintype.card_pos (by decide)
  have a : Feasible (tasks Z s) (Fintype.card J) 1
      (bestError (tasks Z s) (Fintype.card J) 1) := b.1
  obtain ⟨K, fk, S, _, hs⟩ := (single_library ..).mp a
  obtain ⟨C, hc⟩ := hs (Classical.arbitrary I)
  exact le_antisymm
    (b.2 ((threshold h c (Real.sqrt_nonneg _)).mpr
      (Real.sq_sqrt (one_div_nonneg.mpr c.positive.le)).symm.le))
    (Real.sqrt_le_iff.mpr ⟨hc.1, (threshold h c hc.1).mp a⟩)

/-- The path and star have identical mode count and task ranks. -/
def path : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]
def star : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}]

theorem path_error {Z : Matrix N (Fin 4) ℝ} (h : Modes Z) :
    bestError (tasks Z path) 4 1 = Real.sqrt (1 / 2) := by
  have c : Certificate path ![1, 0, 0, 1] ![1, 0, 1] 2 := by
    constructor <;> first
      | (intro i; fin_cases i <;> norm_num [path, Fin.sum_univ_succ])
      | norm_num [Fin.sum_univ_succ]
  simpa using one_less h c

theorem star_error {Z : Matrix N (Fin 4) ℝ} (h : Modes Z) :
    bestError (tasks Z star) 4 1 = Real.sqrt (1 / 3) := by
  have c : Certificate star ![0, 1, 1, 1] ![1, 1, 1] 3 := by
    constructor <;> first
      | (intro i; fin_cases i <;> norm_num [star, Fin.sum_univ_succ])
      | norm_num [Fin.sum_univ_succ]
  simpa using one_less h c

/-- If the edges cover all modes, exact computation needs precisely q + 1 roles. -/
theorem exact_width (h : Modes Z) {s : I → Finset J} {x : J → ℝ} {y : I → ℝ}
    {ρ : ℝ} (c : Certificate s x y ρ) :
    roleBudget (tasks Z s) (L := 1) (ε := 0) (by decide) le_rfl = Fintype.card J + 1 := by
  apply le_antisymm
  · rw [roleBudget_le, single_library]
    let R := Z.mulVecLin.range
    let U := R ⊔ Submodule.span ℝ {(1 : N → ℝ)}
    obtain ⟨K, fk, S, hk, _, hr⟩ :=
      positive_basis U (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    refine ⟨K, fk, S, ?_, fun i => ?_⟩
    · have a : finrank ℝ R ≤ Fintype.card J := Z.rank_le_card_width
      have b := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℝ {(1 : N → ℝ)})
      rw [finrank_span_singleton (by exact one_ne_zero)] at b
      rw [hk]
      unfold U
      omega
    · have t : (tasks Z s i)ᵀ = tasks Z s i := by
        simp [tasks, mask, transpose_mul, Matrix.mul_assoc]
      have r : (tasks Z s i).mulVecLin.range ≤ R := by
        rintro _ ⟨v, rfl⟩
        exact ⟨mask (s i) *ᵥ (Zᵀ *ᵥ v), by
          simp only [tasks, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]⟩
      simp only [fits_zero]
      rw [exact_space_iff, hr, shared, t]
      exact sup_le (sup_le (r.trans le_sup_left) (r.trans le_sup_left)) le_sup_right
  · apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    rw [roleBudget_le, threshold h c le_rfl]
    simpa using one_div_pos.mpr c.positive

end
end SAN.Roles.Cover
