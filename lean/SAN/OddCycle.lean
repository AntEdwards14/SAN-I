import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen

set_option linter.style.header false

/-! # C3. Angular obstruction for two retained directions on an odd cycle. -/
namespace SAN.Roles.Cover.OddCycle
noncomputable section
open Real Finset

variable {p : ℕ}

private lemma half (x : ℝ) :
    1 - sin x = 2 * cos (π / 4 + x / 2) ^ 2 := by
  have h := Real.cos_two_mul (π / 4 + x / 2)
  rw [show 2 * (π / 4 + x / 2) = π / 2 + x by ring, Real.cos_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  linarith

/-- Two applications of Jensen: cosine and the inverse square. -/
theorem angular_bound (hp : 0 < p) (d b : Fin p → ℝ) {r : ℝ} (hr : 0 < r)
    (range : ∀ i, 0 ≤ d i ∧ d i < π / 2)
    (turn : π / 2 ≤ ∑ i, d i)
    (edge : ∀ i, r ≤ b i * (1 - sin (d i))) :
    p * r ≤ (∑ i, b i) * (1 - sin (π / (2 * p))) := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp
  have pi := Real.pi_pos
  let x := fun i => π / 4 + d i / 2
  let w := fun _ : Fin p => (p : ℝ)⁻¹
  let u := π / 4 + π / (2 * p) / 2
  let m := ∑ i, w i * cos (x i)
  have pos (i : Fin p) : 0 < cos (x i) := by
    apply Real.cos_pos_of_mem_Ioo
    unfold x
    constructor <;> linarith [(range i).1, (range i).2]
  have hw (i : Fin p) (_ : i ∈ univ) : 0 ≤ w i := (inv_pos.mpr pp).le
  have hw1 : ∑ i, w i = 1 := by simp [w, pp.ne']
  have mid : 0 < m := sum_pos (fun i _ => mul_pos (inv_pos.mpr pp) (pos i))
    (univ_nonempty_iff.mpr ⟨⟨0,hp⟩⟩)
  have hcos := strictConcaveOn_cos_Icc.concaveOn.le_map_sum (p := x) hw hw1
    (fun i _ => by
      unfold x
      constructor <;> linarith [(range i).1, (range i).2])
  simp only [smul_eq_mul] at hcos
  have avg : ∑ i, w i * x i = π / 4 + (∑ i, d i) / (2 * p) := by
    simp only [x,w,← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_eq_mul_inv, ← sum_mul]
    field_simp
  have maxd : ∑ i, d i ≤ p * (π / 2) := by
    simpa using sum_le_sum (s := univ) (fun i _ => (range i).2.le)
  have mc : m ≤ cos u := by
    apply hcos.trans
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · unfold u; positivity
    · rw [avg]
      have t : (∑ i, d i) / (2 * p) ≤ π / 4 := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      linarith
    · rw [avg]
      unfold u
      rw [div_right_comm]
      exact add_le_add_right (div_le_div_of_nonneg_right turn (by positivity)) _
  have j := (strictConvexOn_zpow (m := -2) (by decide) (by decide)).convexOn.map_sum_le
    (p := fun i => cos (x i)) hw hw1 (fun i _ => pos i)
  simp only [smul_eq_mul,zpow_neg,zpow_ofNat] at j
  have bound : r * (m ^ 2)⁻¹ ≤ 2 * ((p : ℝ)⁻¹ * ∑ i, b i) := by
    apply (mul_le_mul_of_nonneg_left j hr.le).trans
    rw [mul_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    have e := edge i
    rw [half] at e
    have a : r * (cos (x i) ^ 2)⁻¹ ≤ 2 * b i := by
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (pos i) 2)]
      unfold x
      linarith
    unfold w
    linarith [mul_le_mul_of_nonneg_left a (inv_pos.mpr pp).le]
  have a : r ≤ 2 * ((p : ℝ)⁻¹ * ∑ i, b i) * cos u ^ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos mid 2)] at bound
    have posb := pos_of_mul_pos_left (hr.trans_le bound) (sq_nonneg m)
    exact bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mid.le mc 2) posb.le)
  rw [half]
  convert mul_le_mul_of_nonneg_left a pp.le using 1
  unfold u
  field_simp

/-- Local condition from the two-by-two determinant, no equal-norm assumption. -/
theorem edge_budget {a b r x : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b)
    (det : a * b * cos x ^ 2 ≤ (a - r) * (b - r)) :
    r ≤ (a + b) / 2 * (1 - |cos x|) := by
  have ab := mul_pos (hr.trans_le ha) (hr.trans_le hb)
  have q : ((a + b) * |cos x|) ^ 2 ≤ (a + b - 2 * r) ^ 2 := by
    rw [mul_pow, sq_abs]
    apply le_of_mul_le_mul_left _ ab
    have e := mul_le_mul_of_nonneg_left det (sq_nonneg (a + b))
    have e' := mul_nonneg (mul_nonneg hr.le (sq_nonneg (a - b))) (show 0 ≤ a + b - r by linarith)
    linarith only [e,e']
  linarith [le_of_sq_le_sq q (by linarith)]

private lemma wrap (x : ℝ) :
    ∃ k : ℤ, ∃ z : ℝ, x = π / 2 + z + k * π ∧ |z| ≤ π / 2 ∧ |cos x| = sin |z| := by
  have pi := Real.pi_pos
  let k := ⌊x / π⌋
  let z := x - π / 2 - k * π
  have e : x = π / 2 + z + k * π := by unfold z; ring
  have l : (k:ℝ) * π ≤ x := (le_div_iff₀ pi).mp (Int.floor_le _)
  have u : x < ((k:ℝ) + 1) * π := (div_lt_iff₀ pi).mp (Int.lt_floor_add_one _)
  have d : |z| ≤ π / 2 := by unfold z; rw [abs_le]; constructor <;> linarith
  refine ⟨k,z,e,d,?_⟩
  rw [e, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
    one_mul, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
    zero_sub, abs_neg]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by linarith [(abs_le.mp d).2]))]
  · rw [abs_of_nonpos h, Real.sin_neg,
      abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [(abs_le.mp d).1]))]

/-- A closed odd walk in unoriented lines incurs at least a right angle of total deviation. -/
theorem odd_turn (odd : Odd p) (x z : Fin p → ℝ) (k : Fin p → ℤ)
    (closed : ∑ i, x i = 0) (eq : ∀ i, x i = π / 2 + z i + k i * π) :
    π / 2 ≤ ∑ i, |z i| := by
  simp_rw [eq] at closed
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, ← Int.cast_sum] at closed
  have gap : (p:ℤ) + 2 * (∑ i, k i) ≤ -1 ∨ 1 ≤ (p:ℤ) + 2 * (∑ i, k i) := by
    obtain ⟨n,hn⟩ := odd
    omega
  apply le_trans _ (abs_sum_le_sum_abs z univ)
  have pi := Real.pi_pos
  rcases gap with h | h
  · have g : (p : ℝ) + 2 * (↑(∑ i, k i) : ℝ) ≤ -1 := by exact_mod_cast h
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right g pi.le]) (le_abs_self _)
  · have g : 1 ≤ (p : ℝ) + 2 * (↑(∑ i, k i) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right g pi.le]) (neg_le_abs _)

/-- The retained Gram lower bound on every edge implies the odd-cycle error bound.
The phase differences sum to zero before reducing them modulo π. -/
theorem odd_cycle_lower (hp : 0 < p) (odd : Odd p) (x a b : Fin p → ℝ)
    {r : ℝ} (hr : 0 < r) (closed : ∑ i, x i = 0)
    (budget : ∑ i, (a i + b i) / 2 ≤ 2)
    (left : ∀ i, r ≤ a i) (right : ∀ i, r ≤ b i)
    (det : ∀ i, a i * b i * cos (x i) ^ 2 ≤ (a i - r) * (b i - r)) :
    1 - 2 / p * (1 - sin (π / (2 * p))) ≤ 1 - r := by
  choose k z eq bound trig using fun i => wrap (x i)
  have edge (i : Fin p) : r ≤ (a i + b i) / 2 * (1 - sin |z i|) := by
    rw [← trig i]
    exact edge_budget hr (left i) (right i) (det i)
  have range (i : Fin p) : 0 ≤ |z i| ∧ |z i| < π / 2 := by
    refine ⟨abs_nonneg _, (bound i).lt_of_ne ?_⟩
    intro h
    have g := edge i
    rw [h, Real.sin_pi_div_two] at g
    linarith
  have g := angular_bound hp _ _ hr range (odd_turn odd x z k closed eq) edge
  have h := g.trans (mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr (Real.sin_le_one _)))
  apply sub_le_sub_left
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm r]
  exact h

private lemma tight {k : ℕ} {θ : ℝ} (wraps : (p : ℝ) * θ = k * π)
    (pos : 0 < sin θ) :
    (∑ i ∈ Finset.range p, cos ((i:ℝ) * θ) ^ 2) = p / 2 ∧
    (∑ i ∈ Finset.range p, sin ((i:ℝ) * θ) ^ 2) = p / 2 ∧
    (∑ i ∈ Finset.range p, sin ((i:ℝ) * θ) * cos ((i:ℝ) * θ)) = 0 := by
  let f := fun i : ℕ => 2 * (i:ℝ) * θ - θ
  have close : f p = f 0 + k * (2 * π) := by
    unfold f
    push_cast
    linarith
  have step (i : ℕ) : f (i + 1) = 2 * ((i:ℝ) * θ) + θ := by
    unfold f
    push_cast
    ring
  have start (i : ℕ) : f i = 2 * ((i:ℝ) * θ) - θ := by unfold f; ring
  have hc : ∑ i ∈ Finset.range p, cos (2 * ((i:ℝ) * θ)) = 0 := by
    apply mul_left_cancel₀ (show (2:ℝ) * sin θ ≠ 0 by positivity)
    rw [mul_sum, mul_zero]
    trans ∑ i ∈ Finset.range p, (sin (f (i + 1)) - sin (f i))
    · apply sum_congr rfl
      intro i _
      rw [step, start, sin_add, sin_sub]
      ring
    · rw [sum_range_sub (fun n => sin (f n)), close, sin_add_nat_mul_two_pi, sub_self]
  have hs : ∑ i ∈ Finset.range p, sin (2 * ((i:ℝ) * θ)) = 0 := by
    apply mul_left_cancel₀ (show (2:ℝ) * sin θ ≠ 0 by positivity)
    rw [mul_sum, mul_zero]
    trans ∑ i ∈ Finset.range p, (cos (f i) - cos (f (i + 1)))
    · apply sum_congr rfl
      intro i _
      rw [step, start, cos_sub, cos_add]
      ring
    · rw [sum_range_sub' (fun n => cos (f n)), close, cos_add_nat_mul_two_pi, sub_self]
  have h := hc
  simp only [cos_two_mul, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hc
  simp only [cos_two_mul', sum_sub_distrib] at h
  simp only [sin_two_mul, mul_assoc, ← mul_sum] at hs
  refine ⟨by linarith, by linarith, by linarith⟩

/-- A planar Parseval frame in polar coordinates. The amplitude variable is
the squared row norm. The two edge inequalities encode the Gram test. -/
def Planar [NeZero p] (a θ : Fin p → ℝ) (r : ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧
  (∑ i, a i * cos (θ i) ^ 2) = 1 ∧
  (∑ i, a i * sin (θ i) ^ 2) = 1 ∧
  (∑ i, a i * (sin (θ i) * cos (θ i))) = 0 ∧
  (∀ i, r ≤ a i) ∧
  ∀ i, a i * a (i + 1) * cos (θ (i + 1) - θ i) ^ 2 ≤ (a i - r) * (a (i + 1) - r)

variable [NeZero p]

theorem odd_witness (hp : 3 ≤ p) (odd : Odd p) :
    ∃ a θ : Fin p → ℝ, Planar a θ (2 / p * (1 - sin (π / (2 * p)))) := by
  have pp : (3:ℝ) ≤ p := by exact_mod_cast hp
  have pn : 0 < (p : ℝ) := by linarith
  have pi := Real.pi_pos
  let d := π / (2 * p)
  let t := π / 2 - d
  have dp : 0 < d := by unfold d; positivity
  have lt : d < π / 2 := by
    unfold d
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨k, hk⟩ := odd
  have wraps : (p : ℝ) * t = k * π := by
    have pk : (p : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    unfold t d
    field_simp
    nlinarith
  have sp : 0 < sin t := sin_pos_of_pos_of_lt_pi (by unfold t; linarith) (by unfold t; linarith)
  obtain ⟨hc,hs,hm⟩ := tight wraps sp
  have adj (i : Fin p) :
      cos ((((i + 1 : Fin p).val : ℝ) * t) - i.val * t) ^ 2 = sin d ^ 2 := by
    have one : (1 : Fin p).val = 1 := by change 1 % p = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, one]
    by_cases last : i.val + 1 < p
    · rw [Nat.mod_eq_of_lt last]
      push_cast
      rw [show ((i.val:ℝ) + 1) * t - i.val * t=t by ring]
      simp [t, Real.cos_sub]
    · have e : i.val + 1 = p := by omega
      have g : (i.val:ℝ) + 1 = p := by exact_mod_cast e
      rw [e, Nat.mod_self]
      push_cast
      rw [zero_mul, zero_sub, Real.cos_neg, show (i.val:ℝ) * t=k * π - t by
        rw [← wraps, ← g]; ring, Real.cos_nat_mul_pi_sub, mul_pow]
      rw [← pow_mul, mul_comm k, pow_mul]
      simp [t, Real.cos_sub]
  refine ⟨fun _ => 2 / p, fun i => i.val * t, fun _ => by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => cos ((i:ℝ) * t) ^ 2), hc]
    field_simp
  · rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => sin ((i:ℝ) * t) ^ 2), hs]
    field_simp
  · rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => sin ((i:ℝ) * t) * cos ((i:ℝ) * t)), hm,
      mul_zero]
  · intro i
    exact mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (sin_nonneg_of_nonneg_of_le_pi dp.le (by linarith)))
  · intro i
    rw [adj]
    unfold d
    exact le_of_eq (by ring)

theorem odd_optimum (hp : 3 ≤ p) (odd : Odd p) :
    IsGreatest {r : ℝ | ∃ a θ : Fin p → ℝ, Planar a θ r}
      (2 / p * (1 - sin (π / (2 * p)))) := by
  refine ⟨odd_witness hp odd, ?_⟩
  rintro r ⟨a,θ,_,hc,hs,_,bound,det⟩
  by_cases hr : 0 < r
  · have shift (g : Fin p → ℝ) : ∑ i, g (i + 1) = ∑ i, g i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin p)) g
    have total : ∑ i, a i = 2 := by
      have e := congrArg₂ (· + ·) hs hc
      rw [← sum_add_distrib] at e
      simp only [← mul_add, Real.sin_sq_add_cos_sq, mul_one] at e
      linarith
    have h := odd_cycle_lower (by omega) odd (fun i => θ (i + 1) - θ i) a (fun i => a (i + 1))
      hr (by rw [sum_sub_distrib,shift,sub_self])
      (by simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, shift, total]; norm_num)
      bound (fun i => bound (i + 1)) det
    linarith
  · exact le_trans (le_of_not_gt hr) (mul_nonneg (by positivity) (sub_nonneg.mpr (sin_le_one _)))

end
end SAN.Roles.Cover.OddCycle
