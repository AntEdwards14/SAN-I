import SAN.Attainment
import Mathlib.Tactic.FinCases

set_option linter.style.header false

/-! # Part I, B3. A failure of submodularity for the actual one-template SAN budget. -/

namespace SAN.Roles
noncomputable section
open Matrix Finset

variable {N I : Type*} [Fintype N]

theorem single_library (T : I → Matrix N N ℝ) [Nonempty I] (m : ℕ) (ε : ℝ) :
    Feasible T m 1 ε ↔ GroupFits T m ε := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨K, fk, S, hk, h⟩ := hg 0 ⟨⟨Classical.arbitrary I, Subsingleton.elim _ _⟩⟩
    exact ⟨K, fk, S, hk, fun i => h ⟨i, Subsingleton.elim _ _⟩⟩
  · rintro ⟨K, fk, S, hk, h⟩
    exact ⟨fun _ => 0, fun _ _ => ⟨K, fk, S, hk, fun i => h i.val⟩⟩

namespace ThreeTasks

abbrev Node := Fin 3

/-- Task i writes the input sum to output node i. -/
def task (i : Node) : Matrix Node Node ℝ := Matrix.of fun j _ => if j = i then 1 else 0

def cost (s : Finset Node) : ℕ :=
  roleBudget (fun i : s => task i.val) (L := 1) (ε := 3 / 4) (by decide) (by norm_num)

private theorem test (s : Finset Node) [Nonempty s] (m : ℕ) :
    cost s ≤ m ↔ ∃ (Q : Matrix Node Node ℝ) (Y : s → Matrix Node Node ℝ),
      Admissible Q m ∧ ∀ i, Q * Y i = Y i ∧ Y i * Q = Y i ∧ Fits (task i.val) (Y i) (3 / 4) := by
  unfold cost
  rw [roleBudget_le, single_library, group_geometry]

private theorem diag {Q : Matrix Node Node ℝ} {m : ℕ} (h : Admissible Q m) (i : Node) :
    (∑ j, Q i j ^ 2) = Q i i := by
  have e : Q * Qᵀ = Q := by rw [h.1, h.2.1]
  simpa [Matrix.mul_apply, pow_two] using congrArg (fun A : Matrix Node Node ℝ => A i i) e

private theorem base {Q : Matrix Node Node ℝ} {m : ℕ} (h : Admissible Q m) (i : Node) :
    1/3 ≤ Q i i := by
  have s := congrFun h.2.2.1 i
  have b := sum_mul_sq_le_sq_mul_sq univ (Q i) (fun _ => (1 : ℝ))
  change (∑ j, Q i j * 1) = 1 at s
  rw [s, diag h] at b
  norm_num [Node] at b
  linarith

private theorem needed {Q Y : Matrix Node Node ℝ} {m : ℕ} (h : Admissible Q m)
    (i : Node) (hy : Q * Y = Y) (fit : Fits (task i) Y (3 / 4)) : 13 / 16 ≤ Q i i := by
  let y := Y *ᵥ (1 : Node → ℝ)
  have fixed : Q *ᵥ y = y := by unfold y; rw [mulVec_mulVec, hy]
  have a : (∑ j, Q i j * y j) = y i := congrFun fixed i
  have b := fit.2 1
  have t : task i *ᵥ (1 : Node → ℝ) = fun j => if j = i then 3 else 0 := by
    ext j
    simp [task, Matrix.mulVec, dotProduct, Node]
  rw [Matrix.sub_mulVec, t] at b
  have e : (∑ j, ((if j = i then (3:ℝ) else 0) - y j)^2) ≤ 27/16 := by
    convert b using 1
    norm_num [Node]
  have c : 0 ≤ ∑ j, (3 * Q i j - y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have id (u v : ℝ) : (3*u-v)^2 = 9*u^2 - 6*(u*v) + v^2 := by ring
  simp only [id, sum_add_distrib, sum_sub_distrib, ← mul_sum, diag h, a] at c
  simp [sub_sq, sum_add_distrib, sum_sub_distrib, ite_pow, mul_ite, ite_mul] at e
  linarith

/-- Discard the centered contrast of the unused node k. -/
private def proj (k : Node) : Matrix Node Node ℝ := Matrix.of fun i j =>
  if i = k ∨ j = k then 1/3 else if i = j then 5/6 else -1/6

private theorem admissible_pair (k : Node) : Admissible (proj k) 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp [proj, or_comm, eq_comm]
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, proj, Node, Fin.sum_univ_succ]
  · ext i
    fin_cases k <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, proj, Node, Fin.sum_univ_succ]
  · fin_cases k <;> norm_num [Matrix.trace, proj, Node, Fin.sum_univ_succ]

private theorem pair_fit (k i : Node) (h : i ≠ k) :
    Fits (task i) (proj k * task i) (3 / 4) := by
  refine ⟨by norm_num, fun x => ?_⟩
  have a : (∑ j, x j)^2 ≤ 3 * ∑ j, (x j)^2 := by
    simpa [Node] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Node => (1:ℝ)) x
  have e : ∑ j, (((task i - proj k * task i) *ᵥ x) j)^2 =
      (∑ j, x j)^2 / 6 := by
    fin_cases k <;> fin_cases i <;> first | exact (h rfl).elim |
      (norm_num [Matrix.mulVec, dotProduct, Matrix.mul_apply, proj, task, Node,
        Fin.sum_univ_succ]; ring)
  rw [e]
  linarith [sq_nonneg (∑ j, x j)]

private theorem pair_upper (s : Finset Node) [Nonempty s] (k : Node) (hk : k ∉ s) :
    cost s ≤ 2 := by
  refine (test s 2).mpr ⟨proj k, fun i => proj k * task i.val, admissible_pair k, ?_⟩
  intro i
  have hi : i.val ≠ k := fun e => hk (e ▸ i.property)
  have eq : task i.val * proj k = task i.val := by
    ext a b
    have col : (∑ j, proj k j b) = 1 := by
      have f := congrFun (admissible_pair k).2.2.1 b
      have g : (proj k)ᵀ = proj k := (admissible_pair k).1
      change (∑ j, (proj k)ᵀ b j) = 1
      rw [g]
      simpa [Matrix.mulVec, dotProduct] using f
    by_cases he : a = i.val <;> simp [Matrix.mul_apply, task, he, col]
  exact ⟨by rw [← Matrix.mul_assoc, (admissible_pair k).2.1],
    by rw [Matrix.mul_assoc, eq], pair_fit k i.val hi⟩

private theorem at_least_two (s : Finset Node) [Nonempty s] : 2 ≤ cost s := by
  by_contra! bad
  obtain ⟨Q, _, h, fit⟩ := (test s 1).mp (by omega)
  let i := Classical.arbitrary s
  have a := needed h i.val (fit i).1 (fit i).2.2
  have b := h.2.2.2
  norm_num [Matrix.trace, Node, Fin.sum_univ_succ] at b
  have p := base h 0
  have q := base h 1
  have r := base h 2
  generalize i.val = k at a
  fin_cases k <;> norm_num at a <;> linarith

/-- Every nonempty proper subset needs exactly two roles. -/
theorem proper_cost (s : Finset Node) (hs : s.Nonempty) (hne : s ≠ univ) :
    cost s = 2 := by
  obtain ⟨i, hi⟩ := hs
  have : Nonempty s := ⟨⟨i, hi⟩⟩
  have e : ∃ k, k ∉ s := by
    by_contra! h
    exact hne (Finset.eq_univ_of_forall h)
  obtain ⟨k, hk⟩ := e
  exact le_antisymm (pair_upper s k hk) (at_least_two s)

/-- But the three tasks together require three roles. -/
theorem triple_cost : cost univ = 3 := by
  have : Nonempty (univ : Finset Node) := ⟨⟨0, mem_univ _⟩⟩
  apply le_antisymm
  · unfold cost
    apply (roleBudget_le ..).mpr
    simpa [Node] using full_budget (fun i : (univ : Finset Node) => task i.val)
      (L := 1) (ε := 3 / 4) (by decide) (by norm_num)
  · by_contra! bad
    obtain ⟨Q, _, h, fit⟩ := (test univ 2).mp (by omega)
    have a (i : Node) : 13 / 16 ≤ Q i i :=
      needed h i (fit ⟨i, mem_univ _⟩).1 (fit ⟨i, mem_univ _⟩).2.2
    have b := h.2.2.2
    norm_num [Matrix.trace, Node, Fin.sum_univ_succ] at b
    linarith [a 0, a 1, a 2]

/-- Failure of diminishing returns at a fixed tolerance, with one tied template. -/
theorem violation :
    ∃ A B : Finset Node, cost A + cost B < cost (A ∩ B) + cost (A ∪ B) := by
  let A : Finset Node := {0, 1}
  let B : Finset Node := {1, 2}
  refine ⟨A, B, ?_⟩
  rw [proper_cost A (by decide) (by decide), proper_cost B (by decide) (by decide),
    proper_cost (A ∩ B) (by decide) (by decide), show A ∪ B = univ by decide, triple_cost]
  decide

end ThreeTasks
end

/-- Sharp abstract defect bounds once monotonicity, subadditivity and
a dimension cap have been supplied for the centered costs. -/
theorem defect_bounds {a b c u d : ℕ} (ha : c ≤ a) (hb : c ≤ b)
    (hs : u ≤ a + b) (hd : u ≤ d) :
    (u + c - (a + b) ≤ c) ∧
    (2 * (u + c - (a + b)) ≤ d) ∧
    (2 * (u + c) ≤ 3 * (a + b)) := by
  omega

end SAN.Roles
