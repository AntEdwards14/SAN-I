import SAN.EdgeCover

set_option linter.style.header false

/-! # C5. Non-diminishing gains in the actual finite-library role budget. -/
namespace SAN.Roles.Cover
noncomputable section
open Matrix Finset

variable {N J D : Type*} [Fintype N] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D] {Z : Matrix N J ℝ}

omit [DecidableEq J] [DecidableEq D] in
private lemma restrict_modes (h : Modes Z) {f : D → J} (hf : Function.Injective f) :
    Modes (Z.submatrix id f) := by
  classical
  have g : Zᵀ * Z = 1 := by
    apply Matrix.mulVec_injective
    funext u
    rw [← mulVec_mulVec, h.iso, one_mulVec]
  have e : (Z.submatrix id f)ᵀ * Z.submatrix id f = 1 := by
    ext i j
    have a := congrArg (fun M : Matrix J J ℝ => M (f i) (f j)) g
    simpa [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using a
  constructor
  · intro u
    rw [mulVec_mulVec, e, one_mulVec]
  · ext i
    exact congrFun h.centered (f i)

def singles (Z : Matrix N J ℝ) := tasks Z (fun i : J => {i})

omit [Fintype N] in
private lemma pick (Z : Matrix N J ℝ) (f : D → J) (i : D) :
    singles (Z.submatrix id f) i = singles Z (f i) := by
  ext a b
  simp [singles, tasks, mask, Matrix.mul_apply, Matrix.diagonal_apply]

variable [Nonempty N]

private lemma collision {ε : ℝ} (h : Modes Z) (he : 0 ≤ ε) (hs : ε ^ 2 < 1 / 2)
    {L : ℕ} (hl : L < Fintype.card J) : ¬ Feasible (singles Z) 2 L ε := by
  rintro ⟨g,hg⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hl)
  obtain ⟨K,fk,S,hk,fit⟩ := hg (g i) ⟨⟨i,rfl⟩⟩
  let f : Fin 2 → J := ![i,j]
  have hf : Function.Injective f := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp [f, ne, Ne.symm ne] at *
  have ok : GroupFits (singles (Z.submatrix id f)) 2 ε := by
    refine ⟨K,fk,S,hk,fun a => ?_⟩
    rw [pick]
    exact fit ⟨f a, by fin_cases a <;> simp [f,e]⟩
  obtain ⟨p,_,total,bound⟩ :=
    (mass_iff (restrict_modes h hf) (fun i : Fin 2 => {i}) he).mp
      ((single_library ..).mpr ok)
  simp only [Finset.sum_singleton] at bound
  rw [Fin.sum_univ_two] at total
  linarith [bound 0, bound 1]

variable {X : Matrix N (Fin 3) ℝ}

private lemma separate {ε : ℝ} (h : Modes X) (he : 0 ≤ ε) :
    Feasible (singles X) 2 3 ε := by
  refine ⟨id, fun i _ => ?_⟩
  let f : Fin 2 → Fin 3 := ![i,i+1]
  have hf : Function.Injective f := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp [f] at eq ⊢
  have ok := upper (restrict_modes h hf) (fun _ : Unit => {(0 : Fin 2)})
    ![0,1] (by norm_num [dotProduct, Fin.sum_univ_two]) he
    (by intro; simpa using sq_nonneg ε)
  obtain ⟨K,fk,S,hk,fit⟩ := ok
  refine ⟨K,fk,S,hk,fun j => ?_⟩
  have eq : j.val = i := j.property
  change ∃ C, Fits (singles X j.val) (effective S C) ε
  rw [eq]
  have a := fit ()
  change ∃ C, Fits (singles (X.submatrix id f) 0) (effective S C) ε at a
  rw [pick] at a
  exact a

private lemma no_one {ε : ℝ} (h : Modes X) (he : 0 ≤ ε) (hs : ε ^ 2 < 1 / 2) :
    ¬ Feasible (singles X) 1 3 ε := by
  rintro ⟨g,hg⟩
  obtain ⟨K,fk,S,hk,fit⟩ := hg (g 0) ⟨⟨0,rfl⟩⟩
  let f : Fin 1 → Fin 3 := fun _ => 0
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have ok : GroupFits (singles (X.submatrix id f)) 1 ε := by
    refine ⟨K,fk,S,hk,fun i => ?_⟩
    rw [pick]
    exact fit ⟨0,rfl⟩
  obtain ⟨p,_,total,bound⟩ :=
    (mass_iff (restrict_modes h hf) (fun i : Fin 1 => {i}) he).mp
      ((single_library ..).mpr ok)
  simp at total bound
  linarith

/-- The second additional label saves more roles than the first. -/
theorem delayed_gain {ε : ℝ} (h : Modes X) (he : 0 ≤ ε)
    (low : 1 / 3 ≤ ε ^ 2) (high : ε ^ 2 < 1 / 2) :
    roleBudget (singles X) (L := 1) (by decide) he = 3 ∧
    roleBudget (singles X) (L := 2) (by decide) he = 3 ∧
    roleBudget (singles X) (L := 3) (by decide) he = 2 := by
  have a : Feasible (singles X) 3 1 ε := by
    apply (mass_iff h (fun i : Fin 3 => {i}) he).mpr
    exact ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num, fun _ => by simpa using low⟩
  have b := (roleBudget_le _ (by decide : 0 < 1) he 3).mpr a
  have c := (roleBudget_le _ (by decide : 0 < 2) he 3).mpr
    (feasible_mono a le_rfl (by decide) le_rfl)
  have d := (roleBudget_le _ (by decide : 0 < 3) he 2).mpr (separate h he)
  have u := mt (roleBudget_le (singles X) (by decide : 0 < 1) he 2).mp
    (collision h he high (by decide))
  have v := mt (roleBudget_le (singles X) (by decide : 0 < 2) he 2).mp
    (collision h he high (by decide))
  have w := mt (roleBudget_le (singles X) (by decide : 0 < 3) he 1).mp (no_one h he high)
  omega

def hadamardModes : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 1 / 2; 1 / 2, -1 / 2, -1 / 2; -1 / 2, 1 / 2, -1 / 2; -1 / 2, -1 / 2, 1 / 2]

theorem hadamard_valid : Modes hadamardModes := by
  constructor
  · intro u
    ext i
    fin_cases i <;> norm_num [hadamardModes, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · ext i
    fin_cases i <;> norm_num [hadamardModes, mulVec, dotProduct, Fin.sum_univ_succ]

theorem increasing_gain :
    let w := fun k : ℕ => roleBudget (singles hadamardModes)
      (L := k+1) (Nat.succ_pos k) (by norm_num : (0 : ℝ) ≤ 13 / 20)
    w 0 - w 1 < w 1 - w 2 := by
  obtain ⟨a,b,c⟩ := delayed_gain hadamard_valid
    (by norm_num : (0 : ℝ) ≤ 13 / 20) (by norm_num) (by norm_num)
  dsimp
  omega

end
end SAN.Roles.Cover

namespace SAN.Roles.Cover
open Matrix Finset

/-- C3. For the three-row Gram matrix G of a triangle, use B = tI - G.
The pair constraints give the diagonal and minor hypotheses. A unit vector
in ker G supplies the eigenvector. This lemma isolates the trace estimate. -/
theorem triangle_trace_bound {B : Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} {t : ℝ}
    (diag : ∀ i, 0 ≤ B i i) (minor : ∀ i j, (B i j) ^ 2 ≤ B i i * B j j)
    (unit : ∑ i, (x i) ^ 2 = 1) (eig : B *ᵥ x = t • x) :
    3 * t - B.trace ≤ 2 * t := by
  have row (i : Fin 3) : (t * x i) ^ 2 ≤ B i i * B.trace := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (B i) x
    rw [unit, mul_one] at cs
    have e : (∑ j, B i j * x j) = t * x i := congrFun eig i
    rw [e] at cs
    apply cs.trans
    change _ ≤ B i i * ∑ j, B j j
    rw [mul_sum]
    exact sum_le_sum fun j _ => minor i j
  have tr : 0 ≤ B.trace := sum_nonneg fun i _ => diag i
  have sq : t ^ 2 ≤ B.trace ^ 2 := calc
    t ^ 2 = ∑ i, (t * x i) ^ 2 := by simp only [mul_pow, ← mul_sum, unit, mul_one]
    _ ≤ ∑ i, B i i * B.trace := sum_le_sum fun i _ => row i
    _ = B.trace ^ 2 := by rw [← sum_mul, pow_two]; rfl
  nlinarith

/-- C6. Dense storage comparison for the one- and two-template triangle plans. -/
theorem storage_switch (n : ℕ) :
    (8 * n + 6 * 4 ^ 2 < 6 * n + 6 * 6 ^ 2 ↔ n < 60) ∧
    (8 * n + 6 * 4 ^ 2 = 6 * n + 6 * 6 ^ 2 ↔ n = 60) ∧
    (2 * n * 4 + 4 ^ 2 < 2 * n * 6 + 6 ^ 2) := by
  omega

end SAN.Roles.Cover
