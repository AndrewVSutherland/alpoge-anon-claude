import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

noncomputable section

open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties.Hodge
namespace subgroupInProof_6
section ring
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {T x y z : R}

def singleIdentity_8 (M : FlipCondition n) (x y : Fin n → R) : R := ∑ j, ∑ k, M j k • (x j * y k)

theorem singleIdentityEqSum (x y : Fin n → R) : singleIdentity_8 1 x y = ∑ j, x j * y j := by simp [singleIdentity_8, one_apply]

theorem singleIdentityEqSum_2 (M : FlipCondition n) (x y : Fin n → R) : singleIdentity_8 M x y = ∑ j, x j * ∑ k, M j k • y k := by
  simp only [singleIdentity_8, Finset.mul_sum, mul_smul_comm]

theorem singleIdentityEqSum_3 (M : FlipCondition n) (x y : Fin n → R) : singleIdentity_8 M x y = ∑ k, (∑ j, M j k • x j) * y k := by
  rw [singleIdentity_8, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem normLeBoundedContinuousFunction (P Q : FlipCondition n) (y : Fin n → R) (j : Fin n) : ∑ k, P j k • ∑ m, Q k m • y m = ∑ m, (P * Q) j m • y m := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem mapDomainEqDegree (P M Q : FlipCondition n) (x y : Fin n → R) :
    singleIdentity_8 M (fun j => ∑ l, P j l • x l) (fun k => ∑ m, Q k m • y m) = singleIdentity_8 (Pᵀ * M * Q) x y := by
  rw [singleIdentityEqSum_2]
  simp only [normLeBoundedContinuousFunction]
  refine ((singleIdentityEqSum_3 Pᵀ x fun j => ∑ m, (M * Q) j m • y m).symm.trans (singleIdentityEqSum_2 _ _ _)).trans ?_
  simp only [normLeBoundedContinuousFunction, singleIdentityEqSum_2, Matrix.mul_assoc]

theorem wt {x y : Fin n → R} {c d : ℂ} (h : ∀ j, submoduleInProof_3 T (x j) c) (h' : ∀ j, submoduleInProof_3 T (y j) d) (M : FlipCondition n) (s : ℂ) :
    submoduleInProof_3 T (s • singleIdentity_8 M x y) (c + d) := by
  have k : ∀ j k, T * (x j * y k) - x j * y k * T = (c + d) • (x j * y k) := fun j k => by
    rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h j, ← h' k]
    noncomm_ring
  rw [submoduleInProof_3, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (c + d)]
  simp only [singleIdentity_8, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, k]
  simp only [Finset.smul_sum, smul_comm (c + d)]

omit [Algebra ℂ R] in
theorem comapIffValuation_2 (h : x * z + z * x = 0) (h' : y * z + z * y = 0) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h', mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]

theorem existsIntermediateFieldCountable {x : Fin n → R} {c : Fin n → ℂ} (h : ∀ j, x j * z + z * x j = c j • 1) (d : Fin n → ℂ) :
    (∑ j, d j • x j) * z + z * ∑ j, d j • x j = (∑ j, d j * c j) • 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, h, smul_smul, Finset.sum_smul]

theorem sumEqZero_38 {x : Fin n → R} (h : ∀ j, x j * z + z * x j = 0) (d : Fin n → ℂ) : (∑ j, d j • x j) * z + z * ∑ j, d j • x j = 0 := by
  simpa using existsIntermediateFieldCountable (c := 0) (fun j => (h j).trans (zero_smul _ _).symm) d

theorem specIdentity_2 {a b a' b' : Fin n → R} (aaImpl : ∀ j k, a j * a' k + a' k * a j = (1 : FlipCondition n) j k • 1) (bbImpl : ∀ j k, b j * b' k + b' k * b j = (1 : FlipCondition n) j k • 1)
    (differentiableOnIdentity : ∀ j k, b' k * a j + a j * b' k = 0) (boundedDegreePolynomial : ∀ j k, b j * a' k + a' k * b j = 0) {g g' : FlipCondition n} (h : g * g' = 1) :
    singleIdentity_8 g a b * singleIdentity_8 g' b' a' - singleIdentity_8 g' b' a' * singleIdentity_8 g a b = ∑ j, (a j * a' j + b j * b' j - 1) := by
  have e : ∑ j, (∑ k, g' k j • b' k) * ∑ k, g j k • b k = ∑ j, b' j * b j := by
    have := mapDomainEqDegree g'ᵀ 1 g b' b
    rwa [transpose_transpose, Matrix.mul_one, mul_eq_one_comm.1 h, singleIdentityEqSum, singleIdentityEqSum] at this
  have k : ∀ j l, (∑ k, g j k • b k) * (∑ k, g' k l • b' k) + (∑ k, g' k l • b' k) * ∑ k, g j k • b k = (1 : FlipCondition n) j l • 1 := fun j l => by
    rw [← h, mul_apply]
    refine existsIntermediateFieldCountable (fun k => (add_comm _ _).trans ((existsIntermediateFieldCountable (fun m => (add_comm _ _).trans (bbImpl k m)) _).trans ?_)) _
    simp [one_apply]
  have k1Impl := fun j l => sumEqZero_38 (differentiableOnIdentity j) fun k => g' k l
  have k2Impl := fun j l => sumEqZero_38 (fun k => boundedDegreePolynomial k l) (g j)
  rw [singleIdentityEqSum_2, singleIdentityEqSum_3]
  generalize hβ : (fun j => ∑ k, g j k • b k) = β at k
  generalize hβ' : (fun j => ∑ k, g' k j • b' k) = β' at k
  simp only [congrFun hβ, congrFun hβ'] at e k k1Impl k2Impl ⊢
  have t : ∀ j l, a j * β j * (β' l * a' l) - β' l * a' l * (a j * β j) = (1 : FlipCondition n) j l • (a j * a' l - β' l * β j) := fun j l => by
    calc _ = a j * (β j * β' l + β' l * β j) * a' l - β' l * (a j * a' l + a' l * a j) * β j
        - (β' l * a j + a j * β' l) * (β j * a' l) + β' l * a j * (β j * a' l + a' l * β j) := by noncomm_ring
      _ = _ := by simp only [k, aaImpl, k1Impl, k2Impl, mul_smul_comm, smul_mul_assoc, mul_one, zero_mul, mul_zero, sub_zero, add_zero, smul_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l j => β' l * a' l * (a j * β j))]
  simp only [← Finset.sum_sub_distrib, t, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := bbImpl j j
  rw [one_apply_eq, one_smul] at this
  rw [← this]
  abel

theorem aevalEqZero_2 {a b : Fin n → R} (aaImpl : ∀ j k, a j * a k + a k * a j = 0) (bbImpl : ∀ j k, b j * b k + b k * b j = 0)
    (differentiableOnIdentity : ∀ j k, a j * b k + b k * a j = 0) (M : FlipCondition n) : IsNilpotent (singleIdentity_8 M a b) := by
  have caImpl : ∀ j k l, Commute (a j * b k) (a l) := fun j k l => comapIffValuation_2 (aaImpl j l) ((add_comm _ _).trans (differentiableOnIdentity l k))
  rw [singleIdentity_8, ← Fintype.sum_prod_type']
  refine Commute.isNilpotent_sum (fun p _ => IsNilpotent.smul ⟨2, ?_⟩ _) fun p q _ _ =>
    (((caImpl _ _ _).mul_right (comapIffValuation_2 (differentiableOnIdentity _ _) (bbImpl _ _))).smul_left _).smul_right _
  have : b p.2 * b p.2 = 0 := by
    rw [← one_smul ℂ (b p.2 * b p.2), ← add_halves (1 : ℂ), add_smul, ← smul_add, bbImpl, smul_zero]
  rw [sq, ← mul_assoc, (caImpl _ _ _).eq, mul_assoc, mul_assoc, this, mul_zero, mul_zero]

theorem contDiffAtEqFderiv_2 (sl : CommuteSubmoduleCondition) {L Λ L' Λ' h P P' : R} (s : SubmoduleNilIsNilpotentPeriodData L Λ h) (s' : SubmoduleNilIsNilpotentPeriodData L' Λ' h) (p : P * P' = 1) (p' : P' * P = 1)
    (hL : P * L = L' * P) (hh : P * h = h * P) : P * Λ = Λ' * P := by
  have i : ∀ {X Y : R}, P * X = Y * P → P' * Y = X * P' := fun {X Y} e => by
    rw [← mul_one (P' * Y), ← p, mul_assoc, ← mul_assoc Y, ← e, ← mul_assoc, ← mul_assoc, p', one_mul]
  have c : ∀ {X Y : R}, P * X = Y * P → Y * (P * Λ * P') - P * Λ * P' * Y = P * (X * Λ - Λ * X) * P' := fun {X Y} e => by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (P * Λ), i e]
    noncomm_ring
  have := sl R L' Λ' h (P * Λ * P' - Λ') 1 s' (sub_eq_zero.1 (by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, c hL, s.hMulEqH, s'.hMulEqH, hh, mul_assoc, p, mul_one, sub_self])) (by
    rw [submoduleInProof_3, mul_sub, sub_mul, sub_sub_sub_comm, c hh, s.hΛ, s'.hΛ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    norm_num)
  rw [← sub_eq_zero.1 this, mul_assoc (P * Λ), p', mul_one]
end ring

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

theorem matrixInProof_10 {x y : Fin n → V →L[ℂ] V} (h : ∀ j, G.ContDiffAtCondition_4 (x j) (y j)) {M : FlipCondition n} (hM : M.IsHermitian) {s : ℂ} (hs : starRingEnd ℂ s = -s) :
    G.ContDiffAtCondition_4 (s • singleIdentity_8 M x y) (-(s • singleIdentity_8 M x y)) := fun u v => by
  have h' : ∀ j u v, G.q (y j u) v = G.q u (x j v) := fun j u v => by rw [← G.hStarRingEndIdentity v, ← h j, G.hStarRingEndIdentity]
  have m : ∀ j k, starRingEnd ℂ (M j k) = M k j := fun j k => hM.apply k j
  simp only [singleIdentity_8, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp,
    map_neg, map_sum, ContinuousLinearMap.map_smulₛₗ, RingHom.id_apply, h _ _ v, h', hs, m, neg_smul]
  rw [Finset.sum_comm]

theorem mulEqY_2 (c c' d d' : ℂ) (w w' x x' : E n) : (c • (G.i w + d • G.i x)) * (c' • (G.i w' + d' • G.i x')) +
    (c' • (G.i w' + d' • G.i x')) * (c • (G.i w + d • G.i x)) = 0 := by
  have : _ = (c * c') • (G.i w * G.i w' + G.i w' * G.i w + d' • (G.i w * G.i x' + G.i x' * G.i w) + d • (G.i x * G.i w' + G.i w' * G.i x) +
    (d * d') • (G.i x * G.i x' + G.i x' * G.i x)) := rfl
  conv_lhs at this => simp only [G.ii, smul_zero, add_zero]
  rw [this]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

theorem relIndexEqComapIdentity (g : FlipCondition n) : G.L g = I • singleIdentity_8 g G.a G.b := rfl
theorem singleIdentityIdentity (g : FlipCondition n) : G.Λ g = -I • singleIdentity_8 g⁻¹ G.b' G.a' := by rw [NormedAddCommGroupNormedSpaceCond.Λ, singleIdentity_8, Finset.sum_comm]
theorem singleIdentity (j : Fin n) : G.a' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + -I • G.i (I • Pi.single j 1)) := by
  rw [neg_smul, ← sub_eq_add_neg, NormedAddCommGroupNormedSpaceCond.a', NormedAddCommGroupNormedSpaceCond.lieLeNorm]
theorem evalIdentity (j : Fin n) : G.b' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + I • G.i (I • Pi.single j 1)) := rfl
theorem aaImpl (j k : Fin n) : G.a' j * G.a' k + G.a' k * G.a' j = 0 := by rw [singleIdentity, singleIdentity, mulEqY_2]
theorem boundedDegreePolynomial (j k : Fin n) : G.b' j * G.a' k + G.a' k * G.b' j = 0 := by rw [singleIdentity, evalIdentity, mulEqY_2]
theorem bbImpl (j k : Fin n) : G.b' j * G.b' k + G.b' k * G.b' j = 0 := by rw [evalIdentity, evalIdentity, mulEqY_2]
theorem differentiableOnIdentity (j k : Fin n) : G.a j * G.b k + G.b k * G.a j = 0 := G.eeImpl _ _

theorem aevalElim (M : FlipCondition n) {x y : Fin n → V →L[ℂ] V} (h : ∀ j k, x j * y k + y k * x j = 0) {u : V} (h' : ∀ j, x j u = 0) : singleIdentity_8 M x y u = 0 := by
  simp [singleIdentity_8, fun j k => eq_neg_of_add_eq_zero_left (h j k), h']

theorem mulEqPull {A : E n →L[ℝ] E n} (l : ∀ w, A w = arithmeticEqMvPolynomial A *ᵥ w) (g : FlipCondition n) : G.Γ A * G.L g = G.L (pull A g) * G.Γ A := by
  have f1 : ∀ j, totalDegreeEqElim j ∘L A = ∑ l, arithmeticEqMvPolynomial A j l • totalDegreeEqElim l := fun j => ContinuousLinearMap.ext fun w => by simp [totalDegreeEqElim, l w, mulVec, dotProduct]
  have f2 : ∀ j, cjImpl (totalDegreeEqElim j) ∘L A = ∑ l, (arithmeticEqMvPolynomial A).map (starRingEnd ℂ) j l • cjImpl (totalDegreeEqElim l) := fun j => ContinuousLinearMap.ext fun w => by
    simp [totalDegreeEqElim, cjImpl, l w, mulVec, dotProduct]
  have e1 : ∀ j, G.Γ A * G.a j = (∑ l, arithmeticEqMvPolynomial A j l • G.a l) * G.Γ A := fun j => by simp only [NormedAddCommGroupNormedSpaceCond.a, G.hMulIdentity_3, f1, map_sum, map_smul]
  have e2 : ∀ j, G.Γ A * G.b j = (∑ l, (arithmeticEqMvPolynomial A).map (starRingEnd ℂ) j l • G.b l) * G.Γ A := fun j => by simp only [NormedAddCommGroupNormedSpaceCond.b, G.hMulIdentity_3, f2, map_sum, map_smul]
  rw [relIndexEqComapIdentity, relIndexEqComapIdentity, pull, ← mapDomainEqDegree, mul_smul_comm, smul_mul_assoc, singleIdentity_8, singleIdentity_8, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]

variable [FiniteDimensional ℂ V] (aevalEqPolynomial : SingleCondition)
include aevalEqPolynomial

theorem aevalIff_3 (j k : Fin n) : G.a j * G.a' k + G.a' k * G.a j = (1 : FlipCondition n) j k • 1 ∧ G.b j * G.b' k + G.b' k * G.b j = (1 : FlipCondition n) j k • 1 ∧
    G.a j * G.b' k + G.b' k * G.a j = 0 ∧ G.b j * G.a' k + G.a' k * G.b j = 0 := by
  have d := (aevalEqPolynomial n V G).1
  rw [NormedAddCommGroupNormedSpaceCond.a, NormedAddCommGroupNormedSpaceCond.b, NormedAddCommGroupNormedSpaceCond.a', NormedAddCommGroupNormedSpaceCond.b', (d _ _).1, (d _ _).1, (d _ _).2.1, (d _ _).2.1]
  rcases eq_or_ne j k with rfl | e
  · simp [totalDegreeEqElim, cjImpl]
    norm_num
  · simp [totalDegreeEqElim, cjImpl, e]

theorem mulIdentityOneAddOneEqTwo {g : FlipCondition n} (hg : g.PosDef) : SubmoduleNilIsNilpotentPeriodData (G.L g) (G.Λ g) G.h := by
  have mulIdentity_9 := (aevalEqPolynomial n V G).2.2.2.2.2.2.1
  have w1Impl := wt (fun j => (mulIdentity_9 j).2.2.2.2.1) (fun j => (mulIdentity_9 j).2.2.2.2.2.1) g I
  have w2Impl := wt (fun j => (mulIdentity_9 j).2.2.2.2.2.2.2) (fun j => (mulIdentity_9 j).2.2.2.2.2.2.1) g⁻¹ (-I)
  rw [one_add_one_eq_two] at w1Impl
  rw [← neg_add, one_add_one_eq_two] at w2Impl
  rw [relIndexEqComapIdentity, singleIdentityIdentity]
  refine ⟨?_, w1Impl, w2Impl, (aevalEqZero_2 (bbImpl G) (aaImpl G) (boundedDegreePolynomial G) _).smul _⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I), mul_neg, I_mul_I, neg_neg, one_smul, one_smul, NormedAddCommGroupNormedSpaceCond.h]
  exact specIdentity_2 (fun j k => (aevalIff_3 G aevalEqPolynomial j k).1) (fun j k => (aevalIff_3 G aevalEqPolynomial j k).2.1) (fun j k => (add_comm _ _).trans (aevalIff_3 G aevalEqPolynomial j k).2.2.1)
    (fun j k => (aevalIff_3 G aevalEqPolynomial j k).2.2.2) (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg.isUnit))

end subgroupInProof_6

open subgroupInProof_6 in
theorem singleCondition_4 : ProjectiveVarietiesCondition_7 → CommuteSubmoduleCondition → DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition → PosDefCommuteCondition := by
  intro inlEqX sl lin gam aevalEqPolynomial n V _ _ _ G g hg
  obtain ⟨d1, -, -, mulLePow, sumSubDistribSubEqAddNegGt, detIsHomogeneous, mulIdentity_9, -, dt, -, d0, -⟩ := aevalEqPolynomial n V G
  have w1Impl := wt (fun j => (mulIdentity_9 j).1) (fun j => (mulIdentity_9 j).2.1) g I
  have w2Impl := wt (fun j => (mulIdentity_9 j).2.2.2.1) (fun j => (mulIdentity_9 j).2.2.1) g⁻¹ (-I)
  rw [submoduleInProof_3, add_neg_cancel, zero_smul, sub_eq_zero] at w1Impl w2Impl
  rw [← relIndexEqComapIdentity] at w1Impl
  rw [← singleIdentityIdentity] at w2Impl
  refine ⟨mulIdentityOneAddOneEqTwo G aevalEqPolynomial hg, w1Impl, w2Impl, fun ξ => ?_, ?_, ?_, ?_, fun A hA a0 => ?_⟩
  · rw [NormedAddCommGroupNormedSpaceCond.L]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    exact comapIffValuation_2 (G.eeImpl (totalDegreeEqElim j) ξ) (G.eeImpl (cjImpl (totalDegreeEqElim k)) ξ)
  · rw [relIndexEqComapIdentity]
    exact matrixInProof_10 G (fun j => G.ofRealIdentity_5 (totalDegreeEqElim j)) hg.isHermitian conj_I
  · rw [singleIdentityIdentity]
    refine matrixInProof_10 G (fun j u v => ?_) hg.isHermitian.inv (by rw [map_neg, conj_I])
    rw [← G.hStarRingEndIdentity v, NormedAddCommGroupNormedSpaceCond.b', ← (d1 0 _).2.2.1 v u, G.hStarRingEndIdentity, NormedAddCommGroupNormedSpaceCond.a']
  · rw [NormedAddCommGroupNormedSpaceCond.T, relIndexEqComapIdentity, singleIdentityIdentity]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, aevalElim g (differentiableOnIdentity G) fun j => (d0 j).1, aevalElim g⁻¹ (boundedDegreePolynomial G) fun j => (d0 j).2, dt,
      smul_zero, sub_zero, add_zero]
  obtain ⟨-, l2Impl, -, -, -, addLePow_2⟩ := (lin n).1 A hA
  obtain ⟨g1, g2, -⟩ := gam n V G
  have pd := (addLePow_2 g).2.2.2 hg a0
  have hL := mulEqPull G l2Impl g
  obtain ⟨B, b1Impl, b2Impl⟩ : ∃ B : E n →L[ℝ] E n, B ∘L A = .id ℝ _ ∧ A ∘L B = .id ℝ _ :=
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero a0).coe_symm_comp_coe, (A.toContinuousLinearEquivOfDetNeZero a0).coe_comp_coe_symm⟩
  have hΛ : G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A := by
    refine contDiffAtEqFderiv_2 sl (mulIdentityOneAddOneEqTwo G aevalEqPolynomial hg) (mulIdentityOneAddOneEqTwo G aevalEqPolynomial pd) (P' := G.Γ B) (by rw [← g2, b1Impl, g1]) (by rw [← g2, b2Impl, g1]) hL ?_
    rw [detIsHomogeneous, mul_sub, sub_mul, (mulLePow A (.id ℝ _) (.id ℝ _) (by simp)).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨pd, (addLePow_2 g).2.2.1, hL, hΛ, ((inlEqX _ n (G.T g)).1 (G.T (pull A g)) (G.Γ A) ?_).2.symm⟩
  rw [NormedAddCommGroupNormedSpaceCond.T, NormedAddCommGroupNormedSpaceCond.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hΛ, sumSubDistribSubEqAddNegGt, mul_smul_comm, smul_mul_assoc,
    (mulLePow A (Jm n) (Jm n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1]

end ProjectiveVarieties.Hodge
