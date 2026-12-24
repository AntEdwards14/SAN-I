import SAN.RoleSpace

set_option linter.style.header false

/-! # Chapter 4.7. Fixed vs task-conditioned assignments.
Both models can choose their latent map separately for each task. -/

namespace SAN.Roles
noncomputable section
open Matrix Module

variable {N M I : Type*} [Fintype N] [Fintype M]

def familySpace (T : I → Matrix N N ℝ) := ⨆ i, shared (T i)

theorem family_iff (T : I → Matrix N N ℝ) (S : SoftAssignment N M) :
    (∀ i, ∃ C, effective S C = T i) ↔ familySpace T ≤ S.P.mulVecLin.range := by
  simp only [familySpace, iSup_le_iff, exact_space_iff]

theorem static_budget [Nonempty N] [Nonempty I] (T : I → Matrix N N ℝ) (m : ℕ) :
    (∃ (K : Type) (_ : Fintype K) (S : SoftAssignment N K),
      Fintype.card K ≤ m ∧ ∀ i, ∃ C, effective S C = T i) ↔
      finrank ℝ (familySpace T) ≤ m := by
  constructor
  · rintro ⟨K, fk, S, hc, he⟩
    exact (Submodule.finrank_mono ((family_iff T S).mp he)).trans
      (S.P.rank_le_card_width.trans hc)
  · intro h
    let i := Classical.arbitrary I
    have a : Submodule.span ℝ {(1 : N → ℝ)} ≤ shared (T i) := le_sup_right
    have b : shared (T i) ≤ familySpace T := le_iSup (fun j => shared (T j)) i
    obtain ⟨K, fk, S, hc, _, hr⟩ := positive_basis (familySpace T)
      ((a.trans b) (Submodule.subset_span (Set.mem_singleton _)))
    exact ⟨K, fk, S, hc.le.trans h, (family_iff T S).mpr hr.ge⟩

theorem adaptive_budget [Nonempty N] (T : I → Matrix N N ℝ) (m : ℕ) :
    (∀ i, ∃ (K : Type) (_ : Fintype K) (S : SoftAssignment N K) (C : Matrix K K ℝ),
      Fintype.card K ≤ m ∧ effective S C = T i) ↔ ∀ i, width (T i) ≤ m :=
  forall_congr' fun i => budget_iff (T i) m

variable [DecidableEq N]

def focus (i j : N) : ℝ := if j = i then 3/4 else 1/4

def focusTask (i : N) : Matrix N N ℝ := Matrix.of fun j k => focus i j * focus i k

theorem focus_two [Nonempty N] (i : N) :
    ∃ (S : SoftAssignment N Bool) (C : Matrix Bool Bool ℝ),
      (∀ j k, 0 < S.P j k) ∧ effective S C = focusTask i := by
  have hl (j : N) : 0 < focus i j := by unfold focus; split <;> norm_num
  have hu (j : N) : focus i j < 1 := by unfold focus; split <;> norm_num
  obtain ⟨C, hc⟩ := soft_two_exact (focus i) hl hu
  refine ⟨twoRoles (focus i) hl hu, C, ?_, hc⟩
  intro j k
  cases k <;> simp [twoRoles, hl, hu]

theorem focus_full : familySpace (focusTask (N := N)) = ⊤ := by
  rw [← (Pi.basisFun ℝ N).span_eq]
  apply le_antisymm
  · rw [(Pi.basisFun ℝ N).span_eq]
    exact le_top
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply (show shared (focusTask i) ≤ familySpace focusTask from
    le_iSup (fun j => shared (focusTask j)) i)
  have a : (focusTask i).mulVecLin.range ≤ shared (focusTask i) :=
    le_sup_left.trans le_sup_left
  have b : Submodule.span ℝ {(1 : N → ℝ)} ≤ shared (focusTask i) := le_sup_right
  have e : (Pi.basisFun ℝ N) i =
      (8/3 : ℝ) • (focusTask i).mulVecLin (Pi.single i 1) -
      (1/2 : ℝ) • (1 : N → ℝ) := by
    ext j
    change _ = (8/3 : ℝ) * ((focusTask i) *ᵥ Pi.single i 1) j - 1/2 * 1
    by_cases h : j = i <;> simp [Pi.basisFun_apply, mulVec, dotProduct,
      focusTask, focus, Pi.single_apply, h] <;> norm_num
  rw [e]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (a ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (b (Submodule.subset_span (Set.mem_singleton _))))

theorem focus_static (S : SoftAssignment N M) (fit : ∀ i, ∃ C, effective S C = focusTask i) :
    Fintype.card N ≤ Fintype.card M := by
  have h := Submodule.finrank_mono ((family_iff focusTask S).mp fit)
  rw [focus_full, finrank_top, finrank_pi] at h
  exact h.trans S.P.rank_le_card_width

end
end SAN.Roles
