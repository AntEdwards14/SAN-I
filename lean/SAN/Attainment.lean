import Mathlib.Topology.Algebra.Ring.Real
import SAN.Organization
import SAN.RoleSelection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-! # Part I, B2. Attainment without compactness of the latent parameters.
Use a projector and bounded node maps as witnesses. The error is measured
on all input vectors, with the same quantifier order as in Organization.
-/

namespace SAN.Roles
noncomputable section
open Matrix Module Finset

variable {N I : Type*} [Fintype N]

/-- Geometry of an admissible template, with a trace budget. -/
def Admissible (Q : Matrix N N ℝ) (m : ℕ) : Prop :=
  Qᵀ = Q ∧ Q * Q = Q ∧ Q *ᵥ 1 = 1 ∧ Q.trace ≤ (m : ℝ)

private theorem projection_entry {Q : Matrix N N ℝ} {m : ℕ} (h : Admissible Q m)
    (i j : N) : Q i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have e : (∑ k, (Q k j)^2) = Q j j := by
    have a := congrArg (fun R : Matrix N N ℝ => R j j)
      (show Qᵀ * Q = Q by rw [h.1, h.2.1])
    simpa [Matrix.mul_apply, sq] using a
  have b (k : N) : Q k j ^ 2 ≤ Q j j :=
    (single_le_sum (f := fun t => Q t j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans_eq e
  have c : Q j j ≤ 1 := by nlinarith [b j]
  constructor <;> nlinarith [b i]

private theorem fits_entry {T Y : Matrix N N ℝ} {ε b : ℝ}
    (h : Fits T Y ε) (hb : ε ≤ b) (i j : N) :
    Y i j ∈ Set.Icc (T i j - b) (T i j + b) := by
  classical
  have a := h.2 (Pi.single j 1)
  have s := (single_le_sum (f := fun k => (((T - Y) *ᵥ Pi.single j 1) k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans a
  have t : (T i j - Y i j)^2 ≤ ε^2 := by
    simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.col] using s
  have d := abs_le.mp (le_trans (le_of_sq_le_sq (by rwa [sq_abs]) h.1) hb : |T i j - Y i j| ≤ b)
  constructor <;> linarith [d.1, d.2]

variable [Nonempty N]

theorem group_geometry (T : I → Matrix N N ℝ) (m : ℕ) (ε : ℝ) :
    GroupFits T m ε ↔ ∃ (Q : Matrix N N ℝ) (Y : I → Matrix N N ℝ),
      Admissible Q m ∧ ∀ i, Q * Y i = Y i ∧ Y i * Q = Y i ∧ Fits (T i) (Y i) ε := by
  constructor
  · rintro ⟨K, fk, S, hk, h⟩
    obtain ⟨Q, hq⟩ := roleProjector_exists S
    choose C hc using h
    have o : Q *ᵥ 1 = 1 := by
      obtain ⟨x, hx⟩ := one_mem S
      change S.P *ᵥ x = 1 at hx
      rw [← hx, mulVec_mulVec, hq.fixes]
    have r : Q.rank ≤ m :=
      (Submodule.finrank_mono hq.into).trans (S.P.rank_le_card_width.trans hk)
    refine ⟨Q, fun i => effective S (C i), ⟨hq.symm, hq.idem, o, ?_⟩, ?_⟩
    · rw [projector_trace hq]
      exact_mod_cast r
    · intro i
      have a := (projected_iff hq _).mp ⟨C i, rfl⟩
      exact ⟨a.1, a.2, hc i⟩
  · rintro ⟨Q, Y, h, hy⟩
    obtain ⟨K, fk, S, hk, _, hs⟩ := positive_basis Q.mulVecLin.range ⟨1, h.2.2.1⟩
    have hq : RoleProjector S Q := by
      refine ⟨h.1, hs.ge, ?_⟩
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨y, he⟩ := hs.le (show S.P *ᵥ x ∈ S.P.mulVecLin.range from ⟨x, rfl⟩)
      change Q *ᵥ y = S.P *ᵥ x at he
      rw [← mulVec_mulVec, ← he, mulVec_mulVec, h.2.1]
    refine ⟨K, fk, S, ?_, fun i => ?_⟩
    · rw [hk]
      change Q.rank ≤ m
      have r := h.2.2.2
      rw [projector_trace hq] at r
      exact_mod_cast r
    · obtain ⟨C, hc⟩ := (projected_iff hq (Y i)).mpr ⟨(hy i).1, (hy i).2.1⟩
      exact ⟨C, hc.symm ▸ (hy i).2.2⟩

private theorem closed_and {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := hp.inter hq

private theorem closed_forall {X : Type*} {A : Sort*} [TopologicalSpace X] {p : X → A → Prop}
    (h : ∀ a, IsClosed {x | p x a}) : IsClosed {x | ∀ a, p x a} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

omit [Nonempty N] in
private theorem closed_fits {X : Type*} [TopologicalSpace X] (T : Matrix N N ℝ)
    {Y : X → Matrix N N ℝ} {e : X → ℝ} (hy : Continuous Y) (he : Continuous e) :
    IsClosed {z | Fits T (Y z) (e z)} := by
  unfold Fits
  refine closed_and (isClosed_le continuous_const he) ?_
  apply closed_forall
  intro x
  apply isClosed_le
  · exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp ((continuous_const.sub hy).matrix_mulVec continuous_const)).pow 2
  · exact (he.pow 2).mul continuous_const

private theorem group_closed (T : I → Matrix N N ℝ) (m : ℕ) (b : ℝ) :
    IsClosed {ε | ε ∈ Set.Icc 0 b ∧ GroupFits T m ε} := by
  let U : Set (ℝ × Matrix N N ℝ × (I → Matrix N N ℝ)) :=
    {z | z.1 ∈ Set.Icc 0 b ∧ Admissible z.2.1 m ∧
      ∀ i, z.2.1 * z.2.2 i = z.2.2 i ∧ z.2.2 i * z.2.1 = z.2.2 i ∧ Fits (T i) (z.2.2 i) z.1}
  have hu : IsClosed U := by
    have q : Continuous (fun z : ℝ × Matrix N N ℝ × (I → Matrix N N ℝ) => z.2.1) :=
      continuous_snd.fst
    refine closed_and (isClosed_Icc.preimage continuous_fst) (closed_and ?_ ?_)
    · exact (isClosed_eq q.matrix_transpose q).inter
        ((isClosed_eq (q.matrix_mul q) q).inter
          ((isClosed_eq (q.matrix_mulVec continuous_const) continuous_const).inter
            (isClosed_le q.matrix_trace continuous_const)))
    · apply closed_forall
      intro i
      have y : Continuous (fun z : ℝ × Matrix N N ℝ × (I → Matrix N N ℝ) => z.2.2 i) :=
        (continuous_apply i).comp continuous_snd.snd
      exact (isClosed_eq (q.matrix_mul y) y).inter
        ((isClosed_eq (y.matrix_mul q) y).inter (closed_fits _ y continuous_fst))
  let box : Set (I → Matrix N N ℝ) :=
    {Y | ∀ i a c, Y i a c ∈ Set.Icc (T i a c - b) (T i a c + b)}
  have cb : IsCompact box := by
    exact isCompact_pi_infinite fun i => isCompact_pi_infinite fun a =>
      isCompact_pi_infinite fun c => isCompact_Icc
  have cu : IsCompact U := by
    apply ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.prod cb)).of_isClosed_subset hu
    intro z hz
    exact ⟨hz.1, projection_entry hz.2.1, fun i => fits_entry (hz.2.2 i).2.2 hz.1.2⟩
  have eq : {ε | ε ∈ Set.Icc 0 b ∧ GroupFits T m ε} = Prod.fst '' U := by
    ext ε
    constructor
    · rintro ⟨h, g⟩
      obtain ⟨Q, Y, hq, hy⟩ := (group_geometry T m ε).mp g
      exact ⟨(ε, Q, Y), ⟨h, hq, hy⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, (group_geometry ..).mpr ⟨z.2.1, z.2.2, hz.2⟩⟩
  rw [eq]
  exact (cu.image continuous_fst).isClosed

variable [Fintype I] [Nonempty I]

omit [Nonempty N] [Fintype I] in
private theorem feasible_nonneg {T : I → Matrix N N ℝ} {m L : ℕ} {ε : ℝ}
    (h : Feasible T m L ε) : 0 ≤ ε := by
  obtain ⟨g, hg⟩ := h
  let i := Classical.arbitrary I
  obtain ⟨K, fk, S, _, hs⟩ := hg (g i) ⟨⟨i, rfl⟩⟩
  obtain ⟨C, hc⟩ := hs ⟨i, rfl⟩
  exact hc.1

theorem compact_errors (T : I → Matrix N N ℝ) (m L : ℕ) (b : ℝ) :
    IsCompact {ε | ε ∈ Set.Icc 0 b ∧ Feasible T m L ε} := by
  classical
  have eq : {ε | ε ∈ Set.Icc 0 b ∧ Feasible T m L ε} =
      ⋃ g : I → Fin L, {ε | ∀ j, ∀ _ : Nonempty {i // g i = j},
        ε ∈ Set.Icc 0 b ∧ GroupFits (fun i : {i // g i = j} => T i.val) m ε} := by
    ext ε
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Feasible]
    constructor
    · rintro ⟨h, g, hg⟩
      exact ⟨g, fun j hj => ⟨h, hg j hj⟩⟩
    · rintro ⟨g, hg⟩
      let i := Classical.arbitrary I
      exact ⟨(hg (g i) ⟨⟨i, rfl⟩⟩).1, g, fun j hj => (hg j hj).2⟩
  refine (isCompact_Icc (a := (0 : ℝ)) (b := b)).of_isClosed_subset ?_ (fun _ h => h.1)
  rw [eq]
  exact isClosed_iUnion_of_finite fun _ => closed_forall fun _ =>
    closed_forall fun _ => group_closed _ _ _

omit [Nonempty I] in
private theorem some_budget (T : I → Matrix N N ℝ) {m L : ℕ} (hm : 0 < m) (hl : 0 < L) :
    ∃ b, Feasible T m L b := by
  let a (i : I) := ∑ j, ∑ k, T i j k ^ 2
  have pos (i : I) : 0 ≤ a i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let b := ∑ i, a i
  have hb : 0 ≤ b := sum_nonneg fun i _ => pos i
  let S := hard (fun _ : N => ()) (fun _ => ⟨Classical.arbitrary N, rfl⟩)
  refine ⟨b + 1, fun _ => ⟨0, hl⟩, fun j _ => ⟨Unit, inferInstance, S, ?_, ?_⟩⟩
  · simpa using (show 1 ≤ m from hm)
  intro i
  refine ⟨0, ?_⟩
  have e : effective S 0 = 0 := by ext; simp [effective]
  rw [e]
  refine ⟨by linarith, fun x => ?_⟩
  rw [sub_zero]
  have ha : a i.val ≤ b := single_le_sum (f := a) (fun k _ => pos k) (mem_univ _)
  calc
    _ ≤ ∑ j, (∑ k, T i.val j k ^ 2) * ∑ k, x k ^ 2 :=
      sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ (fun k => T i.val j k) x
    _ = a i.val * ∑ k, x k ^ 2 := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg b])
      (sum_nonneg fun _ _ => sq_nonneg _)

/-- Optimal absolute worst-task error at the specified role and template budgets. -/
def bestError (T : I → Matrix N N ℝ) (m L : ℕ) : ℝ :=
  sInf {ε | Feasible T m L ε}

theorem bestError_least (T : I → Matrix N N ℝ) {m L : ℕ} (hm : 0 < m) (hl : 0 < L) :
    IsLeast {ε | Feasible T m L ε} (bestError T m L) := by
  obtain ⟨b, hb⟩ := some_budget T hm hl
  obtain ⟨a, ha, hmin⟩ := (compact_errors T m L b).exists_isLeast
    ⟨b, ⟨feasible_nonneg hb, le_rfl⟩, hb⟩
  have h : IsLeast {ε | Feasible T m L ε} a := by
    refine ⟨ha.2, fun x hx => ?_⟩
    rcases le_total x b with h | h
    · exact hmin ⟨⟨feasible_nonneg hx, h⟩, hx⟩
    · exact ha.1.2.trans h
  unfold bestError
  rw [h.csInf_eq]
  exact h

theorem budget_error_iff (T : I → Matrix N N ℝ) {m L : ℕ} {ε : ℝ}
    (hm : 0 < m) (hl : 0 < L) (he : 0 ≤ ε) :
    roleBudget T hl he ≤ m ↔ bestError T m L ≤ ε := by
  rw [roleBudget_le]
  have h := bestError_least T hm hl
  exact ⟨fun a => h.2 a, fun a => feasible_mono h.1 le_rfl le_rfl a⟩

end
end SAN.Roles
