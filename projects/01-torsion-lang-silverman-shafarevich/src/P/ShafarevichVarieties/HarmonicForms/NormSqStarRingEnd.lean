import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties.Hodge
namespace MvPolynomialTotalDegreeCondition_6
section
variable {A : Type} [Ring A] [Algebra ℂ A]
omit [Algebra ℂ A] in
theorem integralBound {ι : Type} [Fintype ι] {x y t : ι → A} {z : A} (h1 : ∀ k, x k * z + z * x k = 0) (h2 : ∀ k, y k * z + z * y k = t k) :
    (∑ k, x k * y k) * z - z * ∑ k, x k * y k = ∑ k, x k * t k := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h2, ← mul_assoc z, eq_neg_of_add_eq_zero_right (h1 k)]
  noncomm_ring
theorem addEqZero_26 {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x + β • y) * z + z * α • (x + β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem addEqZero_10 {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x - β • y) * z + z * α • (x - β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem equivPerm (pl : ProjectiveVarietiesCondition_7) {n : ℕ} {T N P Q a b : A} (hT : T = N - P - Q) (grImpl : AevalLagrangeCondition n T) (h1 : submoduleInProof_3 N a 1) (h2 : submoduleInProof_3 N b 1) (p1 : P * a - a * P = 0)
    (q1Impl : Q * a - a * Q = b) (p2 : P * b - b * P = a) (q2Impl : Q * b - b * Q = 0) : mvPolynomialPolynomial_3 n T * a = b * mvPolynomialPolynomial_3 n T ∧ mvPolynomialPolynomial_3 n T * b = a * mvPolynomialPolynomial_3 n T := by
  rw [submoduleInProof_3, one_smul] at h1 h2
  have e1 := ((pl A n T).1 T (a + b) (by rw [hT]; linear_combination (norm := noncomm_ring) h1 + h2 - p1 - q1Impl - p2 - q2Impl)).2
  have e2 := (((pl A n T).2.2.1 grImpl).2.2.2.2.2.2.2.1 (a - b) (by
    rw [submoduleInProof_3, two_smul, hT]; linear_combination (norm := noncomm_ring) h1 - h2 - p1 - q1Impl + p2 + q2Impl)).2.2
  constructor <;> refine smul_right_injective A (two_ne_zero (α := ℂ)) ?_ <;> simp only [two_smul]
  · linear_combination (norm := noncomm_ring) e1 + e2
  · linear_combination (norm := noncomm_ring) e1 - e2
end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
section
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {σ : V →L[ℂ] V} (hs : ∀ u v, (q u (σ v)).re = (q v (σ u)).re) (hp : ∀ u, 0 ≤ (q u (σ u)).re)
include hs hp
theorem aevalIff_3 {P P' : V →L[ℂ] V} {s : ℝ} (ad : ∀ x y, q (P x) (σ y) = q x (σ (P' y))) (e : P * P' + P' * P = (s : ℂ) • 1) (x : V) :
    (q (P x) (σ (P x))).re ≤ s * (q x (σ x)).re := by
  have e0 : P (P' x) + P' (P x) = (s : ℂ) • x := congrArg (fun f : V →L[ℂ] V => f x) e
  have := hp (P' x)
  rw [← ad, hs] at this
  rw [ad, eq_sub_of_add_eq' e0, map_sub, map_sub, map_smul, map_smul, sub_re, smul_eq_mul, re_ofReal_mul]
  linarith
theorem smImpl {n : ℕ} {v : Fin n → V} {B : ℝ} (h : ∀ j, (q (v j) (σ (v j))).re ≤ B) : (q (∑ j, v j) (σ (∑ j, v j))).re ≤ n ^ 2 * B := by
  have k : ∀ i j, (q (v i) (σ (v j))).re ≤ B := fun i j => by
    have := hp (v i - v j)
    simp only [map_sub, _root_.sub_apply, sub_re] at this
    linarith [h i, h j, hs (v i) (v j)]
  simp only [map_sum, _root_.sum_apply, re_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => k _ _).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end

variable {n : ℕ}
theorem ex {ξ : E n →L[ℝ] ℂ} (h : ∀ w, ξ (I • w) = -I * ξ w) (w : E n) : ξ w = ∑ k, starRingEnd ℂ (w k) * ξ (Pi.single k 1) := by
  have s : ∀ (c : ℂ) (y : E n), ξ (c • y) = starRingEnd ℂ c * ξ y := fun c y => by
    have e : c • y = c.re • y + c.im • I • y := by
      conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
      rfl
    rw [e, map_add, map_smul, map_smul, h]
    apply Complex.ext <;> simp
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp only [s]
theorem cartanMatrixIdentity (w : E n) : starInProof 1 w = ∑ k, normSq (w k) := by
  simp [starInProof, dotProduct, mul_conj]
theorem analyticAtGtPolynomial (X : E n →L[ℝ] E n) (j : Fin n) (w : E n) : (totalDegreeEqElim j ∘L normLeSingle X) (I • w) = -I * (totalDegreeEqElim j ∘L normLeSingle X) w := by
  show ((1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w))) j = -I * ((1 / 2 : ℝ) • (X w + I • X (I • w))) j
  rw [smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (2⁻¹ * X (I • w) j) * I_mul_I

theorem ackMembership [FiniteDimensional ℂ V] (pl : ProjectiveVarietiesCondition_7) (dl : SingleCondition) (pderivGt : PosDefCommuteCondition_2) (G : NormedAddCommGroupNormedSpaceCond n V) (X : E n →L[ℝ] E n) (c : ℝ)
    (hX : ∀ w, starInProof 1 (normLeSingle X w) ≤ c ^ 2 * starInProof 1 w) (u : V) :
    (G.q (G.flipCondition X u) (G.σ 1 (G.flipCondition X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ 1 u)).re := by
  obtain ⟨c1, -, -, -, -, -, wt, -⟩ := dl n V G
  obtain ⟨grImpl, mulBoundInProof, psImpl, -⟩ := pderivGt n V G 1 PosDef.one
  have hs : ∀ u v, (G.q u (G.σ 1 v)).re = (G.q v (G.σ 1 u)).re := fun u v => by rw [← mulBoundInProof u v, ← G.hStarRingEndIdentity v, conj_re]
  have hp : ∀ u, 0 ≤ (G.q u (G.σ 1 u)).re := fun u => by
    by_cases h : u = 0
    · simp [h]
    · exact (psImpl u h).le
  have A1 : ∀ j w, G.lieLeNorm w * G.a j + G.a j * G.lieLeNorm w = w j • 1 := fun j w => (add_comm _ _).trans ((c1 (totalDegreeEqElim j) w).1.trans (by
    congr 1
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-(1 / 2) * w j) * I_mul_I))
  have A2 : ∀ j w, G.a j * G.singleInProof_2 w + G.singleInProof_2 w * G.a j = 0 := fun j w => (c1 (totalDegreeEqElim j) w).2.1.trans (by
    rw [show 1 / 2 * (totalDegreeEqElim j w + I * totalDegreeEqElim j (I • w)) = 0 from ?_, zero_smul]
    show 1 / 2 * (w j + I * (I * w j)) = 0
    linear_combination (1 / 2 * w j) * I_mul_I)
  have BallEncardCondition : ∀ ξ : E n →L[ℝ] ℂ, (∀ w, ξ (I • w) = -I * ξ w) → ∀ w, G.e ξ * G.singleInProof_2 w + G.singleInProof_2 w * G.e ξ = ξ w • 1 := fun ξ h w =>
    (c1 ξ w).2.1.trans (by
      congr 1
      rw [h]
      linear_combination (-(1 / 2) * ξ w) * I_mul_I)
  have BallSigCondition : ∀ j w, G.b j * G.singleInProof_2 w + G.singleInProof_2 w * G.b j = starRingEnd ℂ (w j) • 1 := fun j w => BallEncardCondition (cjImpl (totalDegreeEqElim j)) (fun w => by
    show starRingEnd ℂ (I * w j) = -I * starRingEnd ℂ (w j)
    rw [map_mul, conj_I]) w
  have i0 : ∀ Y w, G.i Y * G.singleInProof_2 w + G.singleInProof_2 w * G.i Y = 0 := fun Y w => (add_comm _ _).trans (addEqZero_26 (G.ii _ _) (G.ii _ _))
  have hT : G.T 1 = G.N - ∑ k, G.a k * G.b k - ∑ k, G.b' k * G.a' k := by
    simp only [NormedAddCommGroupNormedSpaceCond.T, NormedAddCommGroupNormedSpaceCond.L, NormedAddCommGroupNormedSpaceCond.Λ, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, neg_smul, sub_neg_eq_add, smul_add, smul_smul, I_mul_I]
    abel
  have S : ∀ j, G.σ 1 * G.a j = G.b' j * G.σ 1 ∧ G.σ 1 * G.b' j = G.a j * G.σ 1 := fun j => equivPerm pl hT grImpl (wt j).1 (wt j).2.2.2.1
    ((integralBound (fun k => G.eeImpl _ _) fun k => G.eeImpl _ _).trans (by simp))
    ((integralBound (fun k => (add_comm _ _).trans (A2 j _)) fun k => A1 j _).trans (by simp [Pi.single_apply, NormedAddCommGroupNormedSpaceCond.b']))
    ((integralBound (fun k => A2 k _) fun k => BallSigCondition k _).trans (by simp [Pi.single_apply, apply_ite (starRingEnd ℂ)]))
    ((integralBound (fun k => addEqZero_26 (i0 _ _) (i0 _ _)) fun k => addEqZero_10 (i0 _ _) (i0 _ _)).trans (by simp))
  rw [NormedAddCommGroupNormedSpaceCond.flipCondition, _root_.sum_apply, mul_pow, mul_assoc]
  refine smImpl hs hp fun j => ?_
  have b1Impl := aevalIff_3 hs hp (P := G.a' j) (P' := G.a j) (s := 1)
    (fun x y => ((c1 0 _).2.2.1 x _).trans (congrArg (G.q x) (congrArg (fun f : V →L[ℂ] V => f y) (S j).1).symm)) ((A1 j _).trans (by simp)) u
  have hξ := analyticAtGtPolynomial X j
  have hb : ∀ w, normSq ((totalDegreeEqElim j ∘L normLeSingle X) w) ≤ c ^ 2 * ∑ k, normSq (w k) := fun w => by
    have := hX w
    rw [cartanMatrixIdentity, cartanMatrixIdentity] at this
    exact (Finset.single_le_sum (f := fun k => normSq (normLeSingle X w k)) (fun k _ => normSq_nonneg _) (Finset.mem_univ j)).trans this
  generalize totalDegreeEqElim j ∘L normLeSingle X = ξ at hξ hb
  have e1 : cjImpl ξ = ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • totalDegreeEqElim k := ContinuousLinearMap.ext fun w => by
    show starRingEnd ℂ (ξ w) = _
    rw [ex hξ w]
    simp [totalDegreeEqElim, mul_comm]
  have b2Impl := aevalIff_3 hs hp (P := G.e ξ) (P' := ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • G.b' k) (s := ∑ k, normSq (ξ (Pi.single k 1)))
    (fun x y => (G.ofRealIdentity_5 _ _ _).trans (congrArg (G.q x) (by
      simp only [e1, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (congrArg (fun f : V →L[ℂ] V => f y) (S k).2).symm))) (by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, NormedAddCommGroupNormedSpaceCond.b', BallEncardCondition ξ hξ, smul_smul, normSq_eq_conj_mul_self]) (G.a' j u)
  have h3 := hb fun k => ξ (Pi.single k 1)
  rw [ex hξ] at h3
  simp only [← normSq_eq_conj_mul_self, ← ofReal_sum, normSq_ofReal] at h3
  have s0 : 0 ≤ ∑ k, normSq (ξ (Pi.single k 1)) := Finset.sum_nonneg fun k _ => normSq_nonneg _
  generalize ∑ k, normSq (ξ (Pi.single k 1)) = s at b2Impl h3 s0
  have s1 : s ≤ c ^ 2 := by
    rcases s0.eq_or_lt with h | h
    · exact h ▸ sq_nonneg c
    · exact le_of_mul_le_mul_right h3 h
  exact b2Impl.trans (mul_le_mul s1 (b1Impl.trans_eq (one_mul _)) (hp _) (sq_nonneg c))
end MvPolynomialTotalDegreeCondition_6

theorem pderivGtContinuousLinearMapMap : ProjectiveVarietiesCondition_7 → DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition → PosDefCommuteCondition → PosDefCommuteCondition_2 → PosDefStarCondition_2 := by
  intro pl instNoIndexOfNat existsCastSubmatrix dl fl pderivGt n V _ _ _ G g X c p hX u
  obtain ⟨-, -, A, A', a, a', r, l, d, rfl⟩ := (instNoIndexOfNat n).2.1 g p
  obtain ⟨g1, g2, -, -, decayLog, -⟩ := existsCastSubmatrix n V G
  obtain ⟨-, -, -, n1, -, n2Impl⟩ := (instNoIndexOfNat n).1 A a
  have k := (((dl n V G).2.2.2.1 A (A ∘L X ∘L A') X (by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, l, ContinuousLinearMap.comp_id])).2 a).1
  have s := ((fl n V G 1 PosDef.one).2.2.2.2.2.2.2 A a d.ne').2.2.2.2
  have H : ∀ v, (G.q (G.Γ A v) (G.σ (pull A 1) (G.Γ A v))).re = A.det * (G.q v (G.σ 1 v)).re := fun v => by
    rw [← show G.Γ A (G.σ 1 v) = G.σ (pull A 1) (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) s, decayLog, re_ofReal_mul]
  obtain ⟨v, rfl⟩ : ∃ v, G.Γ A v = u := ⟨G.Γ A' u, congrArg (fun f : V →L[ℂ] V => f u) (show G.Γ A * G.Γ A' = 1 by rw [← g2, l, g1])⟩
  rw [← show G.Γ A (G.flipCondition (A ∘L X ∘L A') v) = G.flipCondition X (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) k, H, H, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (MvPolynomialTotalDegreeCondition_6.ackMembership pl dl pderivGt G _ c (fun w => ?_) v) d.le
  have := hX (A' w)
  rw [(n2Impl 1).2.1, (n2Impl 1).2.1, show A (A' w) = w from congrArg (fun f : E n →L[ℝ] E n => f w) r] at this
  rw [(n1 _).1, (((instNoIndexOfNat n).1 A' a').2.2.2.1 X).2]
  exact this

end ProjectiveVarieties.Hodge
