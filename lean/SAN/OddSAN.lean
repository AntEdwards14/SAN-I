import SAN.Plane
set_option linter.style.header false

/-! # C3. The exact odd cycle error, stated for the original SAN model. -/
namespace SAN.Roles.Cover.Graph
noncomputable section
open Matrix Finset Real OddCycle

private lemma quad {A B C : ℝ} (tr : 0 ≤ A + C) (det : 0 ≤ A * C - B ^ 2)
    (x y : ℝ) : 0 ≤ A*x ^ 2 + 2*B*x * y + C*y ^ 2 := by
  rcases tr.eq_or_lt with e | h
  · have g : A = 0 := by nlinarith [congrArg (fun a => a*A) e, sq_nonneg B]
    have k : B = 0 := by nlinarith
    have j : C = 0 := by linarith
    simp [g,k,j]
  apply nonneg_of_mul_nonneg_left _ h
  linarith only [sq_nonneg (A*x+B*y), sq_nonneg (B*x+C*y),
    mul_nonneg det (add_nonneg (sq_nonneg x) (sq_nonneg y))]

def Gram (r u v a b : ℝ) : Prop :=
  r ≤ u ^ 2 + v ^ 2 ∧ r ≤ a ^ 2 + b ^ 2 ∧
  (u * a + v * b) ^ 2 ≤ (u ^ 2 + v ^ 2 - r) * (a ^ 2 + b ^ 2 - r)

private lemma gram_iff {r u v a b : ℝ} :
    Gram r u v a b ↔ ∀ x y : ℝ,
      r * (x ^ 2 + y ^ 2) ≤ (u * x + a * y) ^ 2 + (v * x + b * y) ^ 2 := by
  constructor
  · rintro ⟨l,h,d⟩ x y
    linarith only [quad (by linarith) (sub_nonneg.mpr d) x y]
  · intro h
    refine ⟨by linarith [h 1 0],by linarith [h 0 1],sub_nonneg.mp (det_nonneg ?_)⟩
    intro x y
    linarith [h x y]

private lemma dual {r u v a b : ℝ} (g : Gram r u v a b) (x y : ℝ) :
    r * (x ^ 2 + y ^ 2) ≤ (x * u + y * v) ^ 2 + (x * a + y * b) ^ 2 := by
  obtain ⟨l,h,d⟩ := g
  have tr : 0 ≤ (u ^ 2 + a ^ 2 - r) + (v ^ 2 + b ^ 2 - r) := by linarith
  have e : 0 ≤ (u ^ 2 + a ^ 2 - r) * (v ^ 2 + b ^ 2 - r) - (u * v + a * b) ^ 2 := by linarith
  linarith only [quad tr e x y]

variable {p : ℕ} [NeZero p] {N : Type*} [Fintype N] [Nonempty N]
  {Z : Matrix N (Fin p) ℝ} {ε : ℝ}

def ringEdges (i : Fin p) : Finset (Fin p) := {i,i + 1}

private lemma adj_ne (hp : 3 ≤ p) (i : Fin p) : i ≠ i + 1 := by
  have h : (1 : Fin p).val = 1 := by change 1 % p = 1; exact Nat.mod_eq_of_lt (by omega)
  intro e
  have z : (0 : Fin p) = 1 := add_left_cancel ((add_zero i).trans e)
  rw [← z] at h
  simp at h

private lemma restrict_dot (hp : 3 ≤ p) (i : Fin p) (z w : Fin p → ℝ) :
    w ⬝ᵥ (mask (ringEdges i) *ᵥ z) = w i * z i + w (i + 1) * z (i + 1) := by
  simp [dotProduct,mask,mulVec_diagonal]
  simp [ringEdges,adj_ne hp i]

private lemma gram_needed (h : Modes Z) (hp : 3 ≤ p)
    (fit : GroupFits (tasks Z ringEdges) 3 ε) :
    ∃ u v : Fin p → ℝ, Plane u v ∧
    ∀ i, Gram (1 - ε ^ 2) (u i) (v i) (u (i + 1)) (v (i + 1)) := by
  obtain ⟨u,v,plane,lb⟩ := plane_needed h (by simp; omega) fit
  refine ⟨u,v,plane,fun i => gram_iff.mpr ?_⟩
  intro a b
  let x := fun j : Fin p => if j=i then a else b
  let z := mask (ringEdges i) *ᵥ x
  have eq : mask (ringEdges i) *ᵥ z = z := by
    ext j
    by_cases hj : j ∈ ringEdges i <;> simp [z, mask, mulVec_diagonal, hj]
  have l := lb i z eq
  have norm : z ⬝ᵥ z = a ^ 2 + b ^ 2 := by
    unfold z
    rw [mask_sq]
    simp [ringEdges,x,adj_ne hp i,Ne.symm (adj_ne hp i)]
  rw [norm,proj_act,plane.energy] at l
  unfold z at l
  rw [restrict_dot hp,restrict_dot hp] at l
  simpa [x,Ne.symm (adj_ne hp i)] using l

private lemma gram_suffices (h : Modes Z) (hp : 3 ≤ p) (he : 0 ≤ ε)
    {u v : Fin p → ℝ} (plane : Plane u v)
    (g : ∀ i, Gram (1 - ε ^ 2) (u i) (v i) (u (i + 1)) (v (i + 1))) :
    Common (tasks Z ringEdges) ε := by
  apply plane_suffices h plane he
  · intro i z eq
    rw [← eq,mask_sq,proj_act,plane.energy,restrict_dot hp,restrict_dot hp]
    simpa [ringEdges,adj_ne hp i] using (gram_iff.mp (g i) (z i) (z (i + 1)))
  · intro i z eq
    rw [← eq,proj_act,plane.energy,mask_sq]
    simpa [ringEdges,adj_ne hp i] using dual (g i) (u ⬝ᵥ z) (v ⬝ᵥ z)

private lemma polar (x y : ℝ) :
    ∃ d θ : ℝ, x = d * cos θ ∧ y = d * sin θ :=
  ⟨‖(⟨x,y⟩ : ℂ)‖,Complex.arg ⟨x,y⟩,(Complex.norm_mul_cos_arg ⟨x,y⟩).symm,
    (Complex.norm_mul_sin_arg ⟨x,y⟩).symm⟩

private lemma polar_gram (r d e α β : ℝ) :
    Gram r (d * cos α) (d * sin α) (e * cos β) (e * sin β) ↔
    r ≤ d ^ 2 ∧ r ≤ e ^ 2 ∧ d ^ 2 * e ^ 2 * cos (β - α) ^ 2 ≤ (d ^ 2 - r) * (e ^ 2 - r) := by
  have len (c t : ℝ) : (c * cos t) ^ 2 + (c * sin t) ^ 2 = c ^ 2 := by
    rw [mul_pow,mul_pow,← mul_add, Real.cos_sq_add_sin_sq,mul_one]
  unfold Gram
  rw [len,len,show d * cos α * (e * cos β) + d * sin α * (e * sin β)=d * e * cos (β - α) by
    rw [Real.cos_sub]; ring, mul_pow (d * e),mul_pow d e]

omit [NeZero p] in
private lemma polar_plane (d θ : Fin p → ℝ) :
    Plane (fun i => d i * cos (θ i)) (fun i => d i * sin (θ i)) ↔
    (∑ i, d i ^ 2 * cos (θ i) ^ 2) = 1 ∧
    (∑ i, d i ^ 2 * sin (θ i) ^ 2) = 1 ∧
    (∑ i, d i ^ 2 * (sin (θ i) * cos (θ i))) = 0 := by
  have f (x y : ℝ) : x * y * (x * y) = x ^ 2 * y ^ 2 := by ring
  have g (x y z : ℝ) : x * y * (x * z) = x ^ 2 * (z * y) := by ring
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨by simpa only [dotProduct, f] using a, by simpa only [dotProduct, f] using b,
      by simpa only [dotProduct,g] using c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨by simpa only [dotProduct, f] using a, by simpa only [dotProduct, f] using b,
      by simpa only [dotProduct,g] using c⟩

/-- Reduction without an equal-amplitude constraint. -/
theorem ring_forward (h : Modes Z) (hp : 3 ≤ p) :
    Feasible (tasks Z ringEdges) 3 1 ε →
      ∃ a θ : Fin p → ℝ, Planar a θ (1 - ε ^ 2) := by
  rw [single_library]
  · intro fit
    obtain ⟨u,v,P,g⟩ := gram_needed h hp fit
    choose d θ hu hv using fun i => polar (u i) (v i)
    rw [funext hu,funext hv] at P g
    obtain ⟨a,b,c⟩ := (polar_plane d θ).mp P
    simp only [polar_gram] at g
    exact ⟨fun i => d i ^ 2,θ,fun i => sq_nonneg _,a,b,c,fun i => (g i).1,
      fun i => (g i).2.2⟩

theorem ring_common (h : Modes Z) (hp : 3 ≤ p) (he : 0 ≤ ε) :
    (∃ a θ : Fin p → ℝ, Planar a θ (1 - ε ^ 2)) →
      Common (tasks Z ringEdges) ε := by
  · rintro ⟨a,θ,pos,hc,hs,hm,diag,det⟩
    let d := fun i => √(a i)
    have e (i : Fin p) : d i ^ 2 = a i := Real.sq_sqrt (pos i)
    apply gram_suffices h hp he ((polar_plane d θ).mpr ?_)
    · intro i
      rw [polar_gram, e, e]
      exact ⟨diag i,diag _,det i⟩
    · simp only [e]
      exact ⟨hc,hs,hm⟩

/-- Strengthening: one common core works even if task-specific cores are allowed. -/
theorem common_iff (h : Modes Z) (hp : 3 ≤ p) (he : 0 ≤ ε) :
    Feasible (tasks Z ringEdges) 3 1 ε ↔ Common (tasks Z ringEdges) ε := by
  refine ⟨fun f => ring_common h hp he (ring_forward h hp f), ?_⟩
  rintro ⟨K,fk,S,C,small,fit⟩
  rw [single_library]
  exact ⟨K,fk,S,small,fun i => ⟨C,fit i⟩⟩

theorem ring_iff (h : Modes Z) (hp : 3 ≤ p) (he : 0 ≤ ε) :
    Feasible (tasks Z ringEdges) 3 1 ε ↔
      ∃ a θ : Fin p → ℝ, Planar a θ (1 - ε ^ 2) :=
  ⟨ring_forward h hp, fun a => (common_iff h hp he).mpr (ring_common h hp he a)⟩

/-- Exact worst-case spectral error for a single SAN template with three roles. -/
theorem odd_cycle_error (h : Modes Z) (hp : 3 ≤ p) (odd : Odd p) :
    bestError (tasks Z ringEdges) 3 1 ^ 2 = 1 - 2 / p * (1 - sin (π / (2 * p))) := by
  let r : ℝ := 2 / p * (1 - sin (π / (2 * p)))
  have hn : 0 ≤ 1 - r := by
    obtain ⟨a,θ,_,hc,hs,_,diag,_⟩ := odd_witness hp odd
    have total : ∑ i, a i = 2 := by
      have e := congrArg₂ (· + ·) hs hc
      rw [← sum_add_distrib] at e
      simp only [← mul_add, Real.sin_sq_add_cos_sq, mul_one] at e
      linarith
    have cap : (p:ℝ) * r ≤ 2 := by
      simpa [total,r] using sum_le_sum (s := univ) (fun i _ => diag i)
    have pp : (3:ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have opt := odd_optimum hp odd
  have b := bestError_least (tasks Z ringEdges) (m := 3) (L := 1) (by decide) (by decide)
  have fit : Feasible (tasks Z ringEdges) 3 1 (bestError (tasks Z ringEdges) 3 1) := b.1
  have pos : 0 ≤ bestError (tasks Z ringEdges) 3 1 := by
    obtain ⟨_,_,_,_,f⟩ := (single_library ..).mp fit
    obtain ⟨_,g⟩ := f 0
    exact g.1
  have lower : 1 - bestError (tasks Z ringEdges) 3 1 ^ 2 ≤ r :=
    opt.2 ((ring_iff h hp pos).mp fit)
  have upper : bestError (tasks Z ringEdges) 3 1 ≤ √(1 - r) := by
    apply b.2
    apply (ring_iff h hp (Real.sqrt_nonneg _)).mpr
    rw [Real.sq_sqrt hn, sub_sub_cancel]
    exact opt.1
  change _ = 1 - r
  exact le_antisymm (le_trans (pow_le_pow_left₀ pos upper 2) (Real.sq_sqrt hn).le)
    (by linarith)

end
end SAN.Roles.Cover.Graph
