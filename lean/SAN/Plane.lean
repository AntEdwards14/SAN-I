import SAN.GraphLower
import SAN.OddCycle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option linter.style.header false
namespace SAN.Roles.Cover.Graph
noncomputable section
open Matrix Module Finset

variable {N J : Type*} [Fintype N] [Nonempty N] [Fintype J]
  {Z : Matrix N J ℝ} {ε : ℝ}

private lemma enlarge (U : Submodule ℝ (J → ℝ)) {n : ℕ}
    (lo : finrank ℝ U ≤ n) (hi : n ≤ Fintype.card J) :
    ∃ V : Submodule ℝ (J → ℝ), U ≤ V ∧ finrank ℝ V = n := by
  induction n with
  | zero => exact ⟨U,le_rfl,by omega⟩
  | succ n ih =>
    rcases lo.eq_or_lt with e | lt
    · exact ⟨U,le_rfl,e⟩
    obtain ⟨V,uv,d⟩ := ih (by omega) (by omega)
    obtain ⟨v,hv⟩ := IsConcreteLE.exists_of_lt (show V < ⊤ from lt_top_iff_ne_top.mpr (by
      intro f
      rw [f, finrank_top, finrank_pi] at d
      omega))
    exact ⟨_,uv.trans le_sup_left,(Submodule.finrank_sup_span_singleton hv.2).trans (by omega)⟩

structure Plane (u v : J → ℝ) : Prop where
  uu : u ⬝ᵥ u = 1
  vv : v ⬝ᵥ v = 1
  uv : u ⬝ᵥ v = 0

def proj (u v : J → ℝ) := vecMulVec u u + vecMulVec v v
variable {u v : J → ℝ}

lemma proj_act (x : J → ℝ) :
    proj u v *ᵥ x = (u ⬝ᵥ x) • u + (v ⬝ᵥ x) • v := by
  ext i
  simp [proj, add_mulVec, vecMulVec_mulVec, mul_comm]

omit [Fintype J] in
lemma proj_symm : (proj u v)ᵀ = proj u v := by simp [proj,transpose_vecMulVec]

lemma Plane.coords (p : Plane u v) (a b : ℝ) :
    u ⬝ᵥ (a • u + b • v) = a ∧ v ⬝ᵥ (a • u + b • v) = b := by
  simp [dotProduct_add, dotProduct_smul, p.uu,p.vv,p.uv,dotProduct_comm v u]

lemma Plane.energy (p : Plane u v) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) = a ^ 2 + b ^ 2 := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, (p.coords a b).1, (p.coords a b).2]
  simp [sq]

lemma Plane.idem (p : Plane u v) : proj u v * proj u v = proj u v := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, proj_act x, proj_act, (p.coords ..).1, (p.coords ..).2]

open LinearMap in
lemma Plane.rank (p : Plane u v) : (proj u v).rank = 2 := by
  classical
  have e : IsIdempotentElem (proj u v).toLin' := by
    change (proj u v).toLin' ∘ₗ (proj u v).toLin' = _
    rw [← Matrix.toLin'_mul, p.idem]
  have z : (proj u v).trace = ((proj u v).rank : ℝ) := by
    rw [← Matrix.trace_toLin'_eq, e.isProj_range.trace]
    rfl
  have a : (proj u v).trace = 2 := by
    rw [proj, Matrix.trace_add]
    simp only [Matrix.trace, diag_apply, vecMulVec_apply]
    change u ⬝ᵥ u + v ⬝ᵥ v = 2
    rw [p.uu,p.vv]; norm_num
  exact_mod_cast z.symm.trans a

lemma plane_cover (h : Modes Z) {Q : Matrix N N ℝ} (q : Admissible Q 3)
    (hj : 2 ≤ Fintype.card J) :
    ∃ u v : J → ℝ, Plane u v ∧ ∀ y, Q *ᵥ y = y →
      proj u v *ᵥ (Zᵀ *ᵥ y) = Zᵀ *ᵥ y := by
  have d := missing_dim h q
  have e := (Q.mulVecLin.comp Z.mulVecLin).finrank_range_add_finrank_ker
  rw [finrank_pi] at e
  have r : (Zᵀ * Q).rank ≤ 2 := by
    rw [← rank_transpose, transpose_mul, q.1, transpose_transpose]
    change finrank ℝ (Q * Z).mulVecLin.range ≤ 2
    rw [Matrix.mulVecLin_mul]
    omega
  obtain ⟨W,sub,dim⟩ := enlarge (Zᵀ * Q).mulVecLin.range r hj
  obtain ⟨a,ha,b,hb,aa,bb,ab⟩ := pair_basis W dim.ge
  have p : Plane a b := ⟨aa,bb,ab⟩
  have same : (proj a b).mulVecLin.range = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      rw [Matrix.mulVecLin_apply, proj_act]
      exact W.add_mem (W.smul_mem _ ha) (W.smul_mem _ hb)
    · rw [dim]
      exact p.rank.ge
  refine ⟨a,b,p,fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := (show Zᵀ *ᵥ y ∈ (proj a b).mulVecLin.range by
    rw [same]
    exact sub ⟨y,by rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, hy]⟩)
  rw [← hx, Matrix.mulVecLin_apply, mulVec_mulVec, p.idem]

lemma nonneg (x : J → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _

lemma orthogonal_split {P : Matrix J J ℝ} (pt : Pᵀ = P)
    (x y : J → ℝ) (hy : P *ᵥ y = y) :
    (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - (P *ᵥ x) ⬝ᵥ (P *ᵥ x) +
      (P *ᵥ x - y) ⬝ᵥ (P *ᵥ x - y) := by
  have a : (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ y := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, pt, hy,
      dotProduct_comm]
  simp only [sub_dotProduct,dotProduct_sub, dotProduct_comm y, a]
  ring


lemma proj_self {P : Matrix J J ℝ} (pt : Pᵀ = P) (pp : P * P = P) (x : J → ℝ) :
    x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  conv => rhs; rw [← dotProduct_transpose_mulVec, pt, mulVec_mulVec, pp]

lemma angle_bound {P D : Matrix J J ℝ} (pt : Pᵀ = P) (pp : P * P = P)
    (dt : Dᵀ = D) (dd : D * D = D) (x : J → ℝ)
    (pd : ∀ z, D *ᵥ z = z → (1 - ε ^ 2) * (z ⬝ᵥ z) ≤ (P *ᵥ z) ⬝ᵥ (P *ᵥ z))
    (dp : ∀ z, P *ᵥ z = z → (1 - ε ^ 2) * (z ⬝ᵥ z) ≤ (D *ᵥ z) ⬝ᵥ (D *ᵥ z)) :
    ((D-P) *ᵥ x) ⬝ᵥ ((D-P) *ᵥ x) ≤ ε ^ 2 * (x ⬝ᵥ x) := by
  let z := x - D *ᵥ x
  let y := P *ᵥ z
  have yz : y ⬝ᵥ z = y ⬝ᵥ y := (dotProduct_comm y z).trans (proj_self pt pp z)
  have dz : D *ᵥ z = 0 := by unfold z; rw [mulVec_sub, mulVec_mulVec, dd, sub_self]
  have a : (y - D *ᵥ y) ⬝ᵥ z = y ⬝ᵥ y := by
    have vanish : z ⬝ᵥ (D *ᵥ y) = 0 := by
      rw [← dotProduct_transpose_mulVec, dt, dz, dotProduct_zero]
    rw [sub_dotProduct, yz, dotProduct_comm (D *ᵥ y), vanish, sub_zero]
  have b : (y - D *ᵥ y) ⬝ᵥ (y - D *ᵥ y) ≤ ε ^ 2 * (y ⬝ᵥ y) := by
    rw [orthogonal_split dt y _ (by rw [mulVec_mulVec,dd]), sub_self, zero_dotProduct]
    linarith [dp y (by unfold y; rw [mulVec_mulVec,pp])]
  have c : y ⬝ᵥ y ≤ ε ^ 2 * (z ⬝ᵥ z) := by
    have cs : ((y - D *ᵥ y) ⬝ᵥ z) ^ 2 ≤
        ((y - D *ᵥ y) ⬝ᵥ (y - D *ᵥ y)) * (z ⬝ᵥ z) := by
      simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (y - D *ᵥ y) z
    rw [a] at cs
    rcases (nonneg y).eq_or_lt with e | h
    · rw [← e]; exact mul_nonneg (sq_nonneg _) (nonneg z)
    apply le_of_mul_le_mul_left _ h
    linarith [mul_le_mul_of_nonneg_right b (nonneg z)]
  have e : z ⬝ᵥ z = x ⬝ᵥ x - (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
    unfold z
    rw [orthogonal_split dt x _ (by rw [mulVec_mulVec,dd]),sub_self,zero_dotProduct,add_zero]
  rw [e] at c
  rw [sub_mulVec, orthogonal_split pt _ _ (by rw [mulVec_mulVec,pp])]
  have g : P *ᵥ (D *ᵥ x) - P *ᵥ x = -y := by unfold y z; rw [mulVec_sub,neg_sub]
  rw [g,neg_dotProduct,dotProduct_neg,neg_neg]
  linarith [pd (D *ᵥ x) (by rw [mulVec_mulVec,dd])]

variable [DecidableEq J]

lemma plane_needed {I : Type*} {s : I → Finset J} (h : Modes Z)
    (hj : 2 ≤ Fintype.card J) (fit : GroupFits (tasks Z s) 3 ε) :
    ∃ u v : J → ℝ, Plane u v ∧ ∀ i x, mask (s i) *ᵥ x = x →
      (1 - ε ^ 2) * (x ⬝ᵥ x) ≤ (proj u v *ᵥ x) ⬝ᵥ (proj u v *ᵥ x) := by
  obtain ⟨Q,Y,q,hy⟩ := (group_geometry ..).mp fit
  obtain ⟨a,b,p,hp⟩ := plane_cover h q hj
  refine ⟨a,b,p,fun i x hx => ?_⟩
  let y := Y i *ᵥ (Z *ᵥ x)
  have fixed := hp y (by unfold y; rw [mulVec_mulVec,(hy i).1])
  have err := (hy i).2.2.2 (Z *ᵥ x)
  have en (z : N → ℝ) : ∑ j, z j ^ 2 = z ⬝ᵥ z := by simp [dotProduct,sq]
  rw [en,en,sub_mulVec,tasks, ← mulVec_mulVec,← mulVec_mulVec,h.iso,hx,h.preserve] at err
  have g := (h.contract (Z *ᵥ x - y)).trans err
  rw [mulVec_sub, h.iso, orthogonal_split proj_symm _ _ fixed] at g
  linarith [nonneg (proj a b *ᵥ x - Zᵀ *ᵥ y)]

/-- The same template and the same core for every task. -/
def Common {I : Type*} (T : I → Matrix N N ℝ) (ε : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (S : SoftAssignment N K) (C : Matrix K K ℝ),
    Fintype.card K ≤ 3 ∧ ∀ i, Fits (T i) (effective S C) ε

lemma plane_suffices {I : Type*} {s : I → Finset J} (h : Modes Z) (p : Plane u v)
    (he : 0 ≤ ε)
    (pd : ∀ i z, mask (s i) *ᵥ z = z →
      (1 - ε ^ 2) * (z ⬝ᵥ z) ≤ (proj u v *ᵥ z) ⬝ᵥ (proj u v *ᵥ z))
    (dp : ∀ i z, proj u v *ᵥ z = z →
      (1 - ε ^ 2) * (z ⬝ᵥ z) ≤ (mask (s i) *ᵥ z) ⬝ᵥ (mask (s i) *ᵥ z)) :
    Common (tasks Z s) ε := by
  let P := proj u v
  let R := P.mulVecLin.range.map Z.mulVecLin
  let U := R ⊔ Submodule.span ℝ {(1 : N → ℝ)}
  have hu : (1 : N → ℝ) ∈ U := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have small : finrank ℝ U ≤ 3 := by
    have a : finrank ℝ R ≤ 2 := (Submodule.finrank_map_le _ _).trans p.rank.le
    have d := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℝ {(1 : N → ℝ)})
    rw [finrank_span_singleton (by exact one_ne_zero)] at d
    unfold U
    omega
  obtain ⟨K, fk, S, hk, _, hr⟩ := positive_basis U hu
  let Y := Z * P * Zᵀ
  have yt : Yᵀ = Y := by simp [Y,P,transpose_mul,proj_symm,Matrix.mul_assoc]
  have yr : Y.mulVecLin.range ≤ U := by
    rintro _ ⟨x, rfl⟩
    apply Submodule.mem_sup_left
    exact ⟨P *ᵥ (Zᵀ *ᵥ x), ⟨_,rfl⟩, by
      simp only [Y,Matrix.mulVecLin_apply,mulVec_mulVec,Matrix.mul_assoc]⟩
  obtain ⟨C,hc⟩ := (exact_space_iff S Y).mpr (by
    rw [hr,shared,yt]
    exact sup_le (sup_le yr yr) le_sup_right)
  refine ⟨K, fk, S, C, hk.le.trans small, fun i => ?_⟩
  rw [hc]
  refine ⟨he, fun x => ?_⟩
  have dd : mask (s i) * mask (s i) = mask (s i) := by
    ext a b
    by_cases ha : a ∈ s i <;> simp [mask,diagonal_apply,ha]; grind
  have en (z : N → ℝ) : ∑ j, z j ^ 2 = z ⬝ᵥ z := by simp [dotProduct,sq]
  rw [en,en,show tasks Z s i - Y = Z * (mask (s i) - P) * Zᵀ by
        simp [tasks,Y,Matrix.mul_sub,Matrix.sub_mul],
      ← mulVec_mulVec, ← mulVec_mulVec, h.preserve]
  exact (angle_bound proj_symm p.idem (by simp [mask]) dd _ (pd i) (dp i)).trans
    (mul_le_mul_of_nonneg_left (h.contract _) (sq_nonneg _))

end
end SAN.Roles.Cover.Graph
