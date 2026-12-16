import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealL

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.A
open Matrix Complex PureShimura.L
open W (idealMvPolynomial_8 subgroupInProof_4)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (mvPolynomialEqSum normLeC connectedComponentInEqCastGtEq)
open Z.submonoidCondition (ofRealIdentity_16 mulIdentity_64)

section
variable {n : ℕ} {L L' : LieLattice n} {g g' h : FlipCondition n ℝ} {a a' : MatrixMvPolynomialCondition n ℝ} {m : a ∈ pts L} {m' : a' ∈ pts L'} (i : Is L L' g g')
  (b : g *ᵥ a ∈ PureShimura.hermitianDomain L' a')
include i b
lemma Is.aevalMemSubmodule (r : StarCastGtCondition ⟨n, L, a, m⟩ h) : StarCastGtCondition ⟨n, L', a', m'⟩ (g * (h * g')) :=
  have j := (i.symm.mul (mulNonsingInvAddBound r)).mul i
  ⟨⟨isUnit_det_of_right_inverse j.e, j.h⟩, fun y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact i.mvPolynomialEqAdjoin b m (r.2 _ (i.symm.mvPolynomialEqAdjoin (i.pNeNatDegree_2 b m m') m' hy))⟩
lemma Is.mvPolynomialIdentity_8 (r : h ∈ subgroupInProof_4 ⟨n, L, a, m⟩) : g * (h * g') ∈ subgroupInProof_4 ⟨n, L', a', m'⟩ :=
  (isPreconnected_connectedComponentIn.image (fun h => g * (h * g')) (continuous_const.matrix_mul
    (continuous_id.matrix_mul continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, r⟩), (congrArg _ (one_mul _)).trans i.e⟩
    (by rintro _ ⟨_, c, rfl⟩; exact i.aevalMemSubmodule b (connectedComponentIn_subset {g | StarCastGtCondition ⟨n, L, a, m⟩ g} 1 c)) ⟨h, r, rfl⟩
lemma Is.oneLtLog : ∃ h₀ G G', StarCastGtCondition ⟨n, L', a', m'⟩ h₀ ∧ Is L L' G G' ∧ a' = G *ᵥ a ∧ g = h₀ * G := by
  obtain ⟨h₀, k, r, r', e, z⟩ := mulIdentity_64 (D := ⟨n, L', a', m'⟩) b
  have j : Is L' L' h₀ k := ⟨e, r.1.2⟩
  exact ⟨h₀, _, _, r, i.mul j.symm, by rw [← mulVec_mulVec, ← show h₀ *ᵥ a' = _ from z, j.submatrixIdentity], by rw [← mul_assoc, e, one_mul]⟩
lemma Is.mulVecMulVecAddBoundGt (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) {f : MatrixMvPolynomialCondition n ℝ → ℂ} (k : Dt.OpensDifferentiableAtToMulData ⟨n, L', a', m'⟩ f) : Dt.OpensDifferentiableAtToMulData ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  obtain ⟨h₀, G, G', r, j, e, rfl⟩ := i.oneLtLog (m' := m') b
  simpa only [mulVec_mulVec] using j.differentiableAtGtTop (m := m) e (differentiableOnGt_3 addBound_2 r k)
lemma Is.pullIff (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (f : MatrixMvPolynomialCondition n ℝ → ℂ) : Dt.OpensDifferentiableAtToMulData ⟨n, L', a', m'⟩ f ↔ Dt.OpensDifferentiableAtToMulData ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) :=
  ⟨i.mulVecMulVecAddBoundGt b addBound_2, fun k => by simpa only [i.symm.submatrixIdentity] using i.symm.mulVecMulVecAddBoundGt (m := m') (i.pNeNatDegree_2 b m m') addBound_2 k⟩
end

theorem algebraicIndependentEqZero (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : FlipClosedCondition := by
  rintro ⟨n, L, a, m⟩ ⟨n', L', a', m'⟩ g ⟨h1, rfl : n = n', h2, b⟩
  have i : Is L L' g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℝ).symm))))), h2⟩
  have b' := i.pNeNatDegree_2 b m m'
  refine ⟨Set.InvOn.bijOn (f' := (g⁻¹ *ᵥ ·)) ⟨fun x _ => i.submatrixIdentity x, fun x _ => i.symm.submatrixIdentity x⟩ (fun x => i.mvPolynomialEqAdjoin b m) fun x => i.symm.mvPolynomialEqAdjoin b' m',
    i.instValuationSubringMax, i.co, i.pullIff b addBound_2, ?_⟩
  obtain ⟨h₀, G, G', r, j, e, eg⟩ := i.oneLtLog (m' := m') b
  have mG : ∀ x ∈ hermitianDomain L a, G *ᵥ x ∈ hermitianDomain L' a' := fun x => j.mvPolynomialEqAdjoin (by rw [← e]; exact mem_connectedComponentIn m') m
  have mvPolynomialInProof_10 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  have hTopEqBy_5 : ∀ h x, mvPolynomialInProof_22 ⟨n, L', a', m'⟩ (G * h * G') (G *ᵥ x) = mvPolynomialInProof_22 ⟨n, L, a, m⟩ h x := fun h x =>
    (congrArg (Dt.castGt _ · _) (j.ofRealIdentity_17 h)).trans (j.castGt e _ x)
  have coverInProof_2 : ∀ y x, Dt.castGt ⟨n, L', a', m'⟩ (kroneckerMapEqTrace _ (G *ᵥ y)) (G *ᵥ x) = Dt.castGt ⟨n, L, a, m⟩ (kroneckerMapEqTrace _ y) x := fun y x =>
    (congrArg (Dt.castGt _ · _) (j.kroneckerMapEqTrace e y)).trans (j.castGt e _ x)
  have minpolyIdentity : (fun x => mvPolynomialInProof_22 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)) ∈ Dt.castGtDet ⟨n, L, a, m⟩ := by
    have := hTopEqBy_5 (G' * h₀ * G)
    simp only [← mul_assoc, j.e, one_mul] at this
    simp only [mul_assoc, j.e, mul_one] at this
    simp only [this]
    exact AutomorphicForms.P.castGtMembership cn _
  have grImpl : ∀ x ∈ hermitianDomain L a, ‖mvPolynomialInProof_22 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖ ^ 2 * cardEqT ⟨n, L', a', m'⟩ (g *ᵥ x) = cardEqT ⟨n, L, a, m⟩ x :=
    fun x hx => by rw [mvPolynomialInProof_10]; exact (mvPolynomialIdentity_37 r (mG x hx)).trans (congrArg norm (coverInProof_2 x x))
  obtain ⟨C, c, s, -⟩ := (cn ⟨n, L, a, m⟩).2.2.2.2
  obtain ⟨_, _, s', -⟩ := (cn ⟨n, L', a', m'⟩).2.2.2.2
  have n0 : ∀ x ∈ hermitianDomain L a, mvPolynomialInProof_22 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x) ≠ 0 := fun x hx z => (s x hx).1.ne (by rw [← grImpl x hx, z]; simp)
  refine ⟨_, minpolyIdentity, ⟨?_, 1 + |C|, c, fun x hx => ?_⟩, fun x hx => ⟨grImpl x hx, fun y hy => ?_⟩, fun h₁ h submoduleGt_4 => ⟨?_, ?_, fun comapInProof_2 x hx => ?_⟩⟩
  · simpa only [pow_one, one_div] using AutomorphicForms.P.powGt (f := fun _ => 1) ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => rfl⟩ minpolyIdentity.1 n0 1
  · have p := norm_pos_iff.2 (n0 x hx)
    have q := (s x hx).2.2.2.1
    have o : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    replace q := q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ((grImpl x hx).symm.trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (s' _ (i.mvPolynomialEqAdjoin b m hx)).2.1)) (s x hx).1.le (by positivity))
    rw [← div_le_iff₀ (pow_pos p 2), one_div, ← inv_pow] at q
    rw [norm_inv]
    nlinarith [sq_nonneg (‖mvPolynomialInProof_22 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖⁻¹ - 1), inv_pos.2 p]
  · rw [mvPolynomialInProof_10, mvPolynomialInProof_10]
    exact (castGtIdentity_6 r (mG x hx) (mG y hy)).trans (coverInProof_2 y x)
  all_goals
    have e1 : h = g * (h₁ * g⁻¹) := by rw [← mul_assoc, ← show h * g = g * h₁ from submoduleGt_4, mul_assoc, i.e, mul_one]
    have e2 : h₁ = g⁻¹ * (h * g) := by rw [show h * g = g * h₁ from submoduleGt_4, ← mul_assoc, i.e', one_mul]
  · exact ⟨fun k => e2 ▸ i.symm.aevalMemSubmodule b' k, fun k => e1 ▸ i.aevalMemSubmodule b k⟩
  · exact ⟨fun k => e2 ▸ i.symm.mvPolynomialIdentity_8 b' k, fun k => e1 ▸ i.mvPolynomialIdentity_8 b k⟩
  have r1 := j.aevalMemSubmodule (m := m) (m' := m') (mG a (mem_connectedComponentIn m)) (e2 ▸ i.symm.aevalMemSubmodule b' comapInProof_2)
  have t := castGtIdentity_4 r1 (mG x hx) (h₀.map ofReal)
  rw [← mulVec_mulVec, ← mulVec_mulVec, j.submatrixIdentity, ← ofRealIdentity_16, ← mul_assoc G, hTopEqBy_5, ← mul_assoc, ← mul_assoc, ← eg,
    ← show h * g = g * h₁ from submoduleGt_4, eg, mul_assoc, mul_assoc, j.e, mul_one, ofRealIdentity_16] at t
  rw [mvPolynomialInProof_10]
  exact (castGtIdentity_4 r (mG x hx) _).symm.trans t

theorem pullIffSubring (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : ModelClosedConditionCondition := fun D y hy => by
  obtain ⟨g, g', r, r', e, z⟩ := mulIdentity_64 hy
  refine ⟨fun f => ?_, ?_, fun x hx => ⟨castGtEqStar_2 x y, fun c => ?_, ?_, fun g a => castGtIdentity_6 a hx hy⟩, fun θ x hx => ?_⟩
  · have := Is.pullIff (g := 1) (g' := 1) (m := AutomorphicForms.P.mvPolynomialEqAeval hy) (m' := D.mem) ⟨one_mul 1, by simp⟩ (by rwa [one_mulVec]) addBound_2 f
    simp only [one_mulVec] at this
    rw [DifferentiableOnMatrixCondition_2, ← connectedComponentInEqCastGtEq hy]
    exact this
  · have k := castGtIdentity_6 r mvPolynomialEqSum mvPolynomialEqSum
    have k' := congrArg ofReal (mvPolynomialIdentity_37 r mvPolynomialEqSum)
    rw [z, castGtEqOne_2 cn mvPolynomialEqSum, mul_assoc, star_def, mul_conj'] at k
    rw [z, show cardEqT D D.y₀ = 1 from (congrArg norm (castGtEqOne_2 cn mvPolynomialEqSum)).trans norm_one, ofReal_mul, ofReal_pow, ofReal_one] at k'
    exact (eq_inv_of_mul_eq_one_left k).trans (eq_inv_of_mul_eq_one_right k').symm
  · have k := castGtIdentity_6 r (r'.2 x hx) mvPolynomialEqSum
    rw [z, mulVec_mulVec, e, one_mulVec, c, zero_mul, zero_mul, castGtEqOne_2 cn (r'.2 x hx)] at k
    exact zero_ne_one k
  · have k : ∀ x y, derivLogDeriv D y x = -((x - y) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (x - y)) + 2 * ((ad D.L ℝ y *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ad D.L ℝ y *ᵥ x) :=
      fun x y => by
      rw [show ad D.L ℝ y *ᵥ x = ad D.L ℝ y *ᵥ (x - y) by rw [mulVec_sub, valueEqZero_5, sub_zero], vecMulTransposeDotProductMulVecEq, derivLogDeriv, instValuationSubringMax, Dt.summableGtExp, neg_mulVec,
        ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [k, k, mulVecDotProductEq y x, ← neg_sub x y]
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have a : StarCastGtCondition D (NormedSpace.exp (θ • ad D.L ℝ y)) := matrixMapSmulEq θ y ▸ expMembership_2 D _
  have c : (NormedSpace.exp (θ • ad D.L ℝ y)).map ofReal = NormedSpace.exp ((θ : ℂ) • D.ofRealIdentity_2 y) := by
    rw [N.HasStrictFDerivAtExpZeroMapExpTheory.expIdentity_26, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]
    exact congrArg _ (Matrix.ext fun _ _ => ofReal_mul _ _)
  have f : NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ y = y := funext fun j => ofReal_injective (congrFun (show comapIdentity _ = comapIdentity y by
    rw [comapIdentityEqOfReal, c, normedSpaceEqExp (a := 0) (by rw [smul_mulVec, Dt.ofRealIdentity_2, valueEqZero_5, smul_zero, zero_smul]), exp_zero, one_smul]) j)
  have := (mulNonsingInvAddBound a).co (m := D.mem) (m' := D.mem) y x
  rw [f, c] at this
  refine this.trans (normedSpaceEqExp ?_)
  rw [smul_mulVec, show D.ofRealIdentity_2 y *ᵥ D.co y x = _ from N.AddEqOfEqSubTransposePowTheory.mulVecMulVecSmulMulVecEq_2 (N.AddEqOfEqSubTransposePowTheory.expIdentity hy) (((continuousContinuous D).1 y hy).2 x hx).1, smul_smul, mul_neg]

end PureShimura.InvariantKernel.A
