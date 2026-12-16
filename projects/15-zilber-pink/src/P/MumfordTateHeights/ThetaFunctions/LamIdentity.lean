import P.MumfordTateHeights.ThetaFunctions.CardMatrix
import P.MumfordTateHeights.ThetaFunctions.ContainsSpecialLinearCardCondition2
import P.MumfordTateHeights.ThetaFunctions.ExpIdentity
import P.MumfordTateHeights.ThetaFunctions.BlockDiagonalApplyEnv
import P.MumfordTateHeights.ThetaFunctions.EnvTraceSmul

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem cardRepeat : ContainsSpecialLinearCardCondition_28 := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, SiegelOptimalBounds.integralBoundEqMin hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), fun E J W X mNePolynomial hE hJImpl r st => ?_⟩
  clear hκ hR
  obtain ⟨P, p1, p2⟩ := matrixEqZero_66 mNePolynomial r st
  obtain ⟨f1, f2⟩ := mNePolynomial.natDegreeIdentity
  have fix : ∀ x ∈ W, matrixInProof_4 P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (mNePolynomial.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, subringIdentity E x y = x ⬝ᵥ matrixInProof_4 (isAlgebraicIff E) *ᵥ y := fun x y => by
    rw [subringIdentity]
    congr 2
  have sk : (matrixInProof_4 (isAlgebraicIff E))ᵀ = -matrixInProof_4 (isAlgebraicIff E) := (congrArg (fun x => matrixInProof_4 (isAlgebraicIff x)) mNePolynomial.equivPerm_3).trans (map_neg (matrixInProof_82.comp matrixInProof_222) E)
  have sq : matrixInProof_4 (isAlgebraicIff E) * matrixInProof_4 (isAlgebraicIff E) = -1 := by
    rw [← mulIdentity_4, ← mulIdentity_7, hE.1]
    exact (map_neg (matrixInProof_82.comp matrixInProof_222) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |matrixInProof_4 (isAlgebraicIff E) i j| ≤ 1 := fun i j => by
    simp only [matrixInProof_4, isAlgebraicIff, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * matrixInProof_4 P = matrixInProof_4 P * J ∧ ∀ i j, |matrixInProof_4 P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize matrixInProof_4 (isAlgebraicIff E) = e at *
  generalize matrixInProof_4 P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have a4Impl : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], a4Impl, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have ackBound_2 : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← a4Impl, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [ackBound_2, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, ackBound_2, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := cardAbsSumLeSumAbs_3 (cardAbsSumLeSumAbs_3 hJImpl b) (aBound_10 s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (cardAbsSumLeSumAbs_3 b hJImpl l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, mNePolynomial.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have xNeZeroIsHomogeneousXNotMem := (abs_nonneg _).trans (hJImpl i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nLePow (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

theorem addIdentityCard (P : ContainsSpecialLinearCardCondition_39) (valuationIdentity_8 : MatrixSubringIdentityCondition) : ContainsSpecialLinearCardCondition_25 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, b1Impl, P⟩ := P (ι × ι) _ (hR.E 1) (SiegelOptimalBounds.sq1Impl hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at b1Impl
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hR (by have := SiegelOptimalBounds.up (k := 3) b1Impl; have := SiegelOptimalBounds.cardLeMinpoly 3 hκ; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), ?_⟩
  clear b1Impl hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE xNeZeroIsHomogeneousXNotMem hJImpl env inlInr_2 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hValuePos_3 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, eW⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => comapIffValuation_3 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (valuationIdentity_8 ι E J θ).2.2.2.1 T
    have ne : comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (comapIffValuation_3 (2 • 1)) W T' ((valuationIdentity_8 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨comapIffValuation_3 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N inlInr_2 => by
        obtain ⟨u, isUnitComap, hu⟩ := G σ hσ N inlInr_2
        refine ⟨_, (valuationIdentity_8 ι E J θ).2.2.2.2.2 N σ u isUnitComap, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((mulIdentity_131 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z) →
        Dual (valuationLePow E) (𝒪.map φ) (comapIffValuation_3 (matrixInProof_4 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = comapIffValuation_3 (2 • a) from rfl, matrixTraceEq, traceIdentity_30 valuationIdentity_8, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.mNePolynomial.pos (toSubmoduleInProof (comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((comapIffValuation_3 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := detIdentityLeCard_6 valuationIdentity_8 hE hJImpl
      have n2Impl := nLePow p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize detIdentity (valuationLePow E) (valuationLePow J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right n2Impl (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 xNeZeroIsHomogeneousXNotMem, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) hValuePos_3, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((eW _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((eW _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [traceIdentity_30 valuationIdentity_8] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem cardRepeatAddIdentity (valuationIdentity_8 : MatrixSubringIdentityCondition) (r1 : R1Impl) : ContainsSpecialLinearCardCondition_46 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, b1Impl, e1⟩ := cardRepeat (ι × ι) _ (hR.E 1) (SiegelOptimalBounds.sq1Impl hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at b1Impl
  refine ⟨c, SiegelOptimalBounds.up b1Impl, fun E J X C mNePolynomial hE xNeZeroIsHomogeneousXNotMem hJImpl env => ?_⟩
  obtain ⟨W, ⟨⟨w1Impl, w2Impl, -⟩, -⟩, eW⟩ := env.least
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := e1 _ _ W X ((valuationIdentity_8 ι E J 0).2.1 mNePolynomial) ((valuationIdentity_8 ι E J 0).2.2.1 hE) (fun p q => by
    rw [valuationLePow, blockDiagonal_apply]
    split_ifs
    exacts [hJImpl _ _, abs_zero.trans_le xNeZeroIsHomogeneousXNotMem]) w1Impl w2Impl
  obtain ⟨e, Q, e0, hQ⟩ := aevalIdentity_34 P
  have fix : ∀ x ∈ C, matrixInProof_44 P x = x := fun x hx => injectiveMatrix_3 (Matrix.ext fun i j =>
    congrFun ((matrixIdentity_636 P x).trans (p2 _ ((eW _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • matrixInProof_44 P (isAlgebraicIff z) = isAlgebraicIff (matrixInProof_44 Q z) := fun z => by rw [matrixIdentity_350, ← hQ, matrixIdentity_71]
  refine ⟨matrixInProof_44 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((eW _).1 (matrixIdentity_636 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := p3Impl (comapIffValuation_3 (matrixInProof_4 x)) (comapIffValuation_3 (matrixInProof_4 y))
    rw [← matrixIdentity_636, ← matrixIdentity_636, traceIdentity_30 valuationIdentity_8, traceIdentity_30 valuationIdentity_8] at this
    exact_mod_cast this
  · convert primrecGt (a, b) (i, j)
    simp [matrixInProof_44, comapIffValuation_3, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : valuationLePow J * matrixInProof_4 (isAlgebraicIff Q) = matrixInProof_4 (isAlgebraicIff Q) * valuationLePow J := by
      have : matrixInProof_4 (isAlgebraicIff Q) = (e : ℝ) • matrixInProof_4 P := by
        rw [← hQ]
        ext p q
        simp [matrixInProof_4]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show valuationLePow J * matrixInProof_4 P = _ from primrecGtPair]
    have q1Impl : matrixInProof_44 Q 1 = (e : ℤ) • 1 := injectiveInProof_5 (by rw [← int, matrixMapInjectiveEq, matrixEqOne_5, fix 1 C.one_mem, Int.cast_natCast])
    have natDegreeBound : ∀ i j, (e : ℤ) * N ∣ (matrixInProof_44 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * fromBlocksIdentity Q j l) i l := by
        rw [show (e : ℤ) • u = u * matrixInProof_44 Q 1 by rw [q1Impl, Matrix.mul_smul, mul_one], mul_apply]
        simp only [matrixEqSum_21, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, matrixEqSum_21, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (fromBlocksIdentity Q j l) (mulIdentity_643 c1 j l) i l)
    choose m hm using natDegreeBound
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← matrixMapInjectiveEq]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem lamIdentity_30 (c0 : addSubgroupToAffine) (z1Impl : ContainsSpecialLinearCardCondition_34) (z2Impl : ContainsSpecialLinearCardCondition_21) (lamIdentity : SiegelOptimalBounds.ContainsSpecialLinearCardCondition_20) (e2 : AlgebraicNumbersCondition) (e3Impl : ContainsSpecialLinearCardCondition_25) (e4 : ContainsSpecialLinearCardCondition_46) : ContainsSpecialLinearCardCondition_23 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, hAevalEqDFunLike, z1Impl⟩ := z1Impl ι R₀ hR hκ
  obtain ⟨a2, hCardEqPolynomialIdentity, z2Impl⟩ := z2Impl ι R₀ hR hκ
  obtain ⟨c, hValuePos_27, lamIdentity⟩ := lamIdentity ι R₀ hR hκ
  obtain ⟨a3, hCardEqPolynomialIdentity_2, e3Impl⟩ := e3Impl ι R₀ hR hκ
  obtain ⟨a4Impl, hFinrankEqBy_7, e4⟩ := e4 ι R₀ hR hκ
  refine ⟨(a3 + a4Impl + 2) * a2 + (c.factorial + (a3 + (a3 + a4Impl + 2) * a1)) * c, SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hR (by have := SiegelOptimalBounds.up (k := 4) hValuePos_27; have := SiegelOptimalBounds.up (k := 4) hAevalEqDFunLike; have := SiegelOptimalBounds.up (k := 4) hCardEqPolynomialIdentity; have := SiegelOptimalBounds.up (k := 4) hFinrankEqBy_7; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), ?_⟩
  clear hValuePos_27 hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 hFinrankEqBy_7 hκ hR
  intro E J θ k _ η X 𝔫 q T D hE xNeZeroIsHomogeneousXNotMem hJImpl pf mt totalDegreeIffEval G
  obtain ⟨C, env⟩ := e2 ι E J T.mNePolynomial
  obtain ⟨pr, e, e0, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3⟩ := e4 E J X C T.mNePolynomial hE xNeZeroIsHomogeneousXNotMem hJImpl env
  have q0 := totalDegreeIffEval.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    MatrixCoreConditionCondition_3 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ MatrixMatrixCondition_7 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := e3Impl E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE xNeZeroIsHomogeneousXNotMem hJImpl env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N inlInr_2 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, isUnitComap, u1, primrecGtUnpair⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.mNePolynomial.aevalIdentity isUnitComap).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N inlInr_2).1 _ p isUnitComap, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (hvImpl | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 hvImpl
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => matrixIffMulAssoc (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := primrecGtUnpair y hy
        exact ⟨z, hz, matrixIffMulAssoc h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear e3Impl e4 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • isAlgebraicIff l))ᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z := fun l r aevalIff_2 hl => traceEqZ_2 fun a ha => by
    have tendstoGtAtTop : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aevalIff_2 q0).ne'
    have hAevalIffIdentity_3 : (r : ℤ) ∣ q := by exact_mod_cast aevalIff_2
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (isAlgebraicIff a) = isAlgebraicIff b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := modelInProof_3 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((hAevalIffIdentity_3.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := sizeInProof m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, matrixMapInjectiveEq, matrixMapInjectiveEq, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact hAevalIffIdentity_3.mul_right _
    refine ⟨z, ?_⟩
    rw [maxLeMaxRightMap, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (isAlgebraicIff l)ᵀ = isAlgebraicIff lᵀ from rfl,
      ← mulIdentity_7, ← mulIdentity_7, traceIdentity_6, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (isAlgebraicIff x * pr (isAlgebraicIff y)).trace = r * z := fun x r aevalIff_2 hx y => by
    have tendstoGtAtTop : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aevalIff_2 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r aevalIff_2 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [maxLeMaxRightMap, prodEqMul _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (isAlgebraicIff (-(x * E))ᵀ)ᵀ = isAlgebraicIff (-(x * E))ᵀᵀ from rfl, ← mulIdentity_7, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hValuePos_3 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have pXImpl : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 pXImpl hδ ⊢
  have intermediateFieldSubmatrix := matrixInProof_192 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + a4Impl)) δ0 m1 prodEqMul (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((modelInProof i j a b).trans (pow_le_pow_left₀ (by linarith) pXImpl _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [singleIdentity_49, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have pYImpl : ∀ n, (p ^ (a3 + a4Impl) + 2) ^ n ≤ p ^ ((a3 + a4Impl + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + a4Impl) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, modularFormDiscriminant_2, hN⟩ := (z1Impl _ _ (by positivity) intermediateFieldSubmatrix).2 env.nd
  have inlInr_2 := modularFormDiscriminant_2.1
  refine ⟨(z2Impl _ (by positivity)).1 _ _ ((pYImpl a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, matrixInProof_242 (U := 𝔫.toSubmodule) totalDegreeIffEval (by positivity)
      (lamIdentity 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r aevalIff_2 x hx h i j => ?_), ?_⟩
  · rw [env.cenImpl]
    exact ((z2Impl _ (by positivity)).2.2 _ ⊥ intermediateFieldSubmatrix fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := modularFormDiscriminant_2.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r aevalIff_2 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, singleIdentity_49, trace_single_mul, sub_eq_zero] at this
    rw [prodEqMul _ hB, trace_mul_comm, ← this] at hz
    simp only [isAlgebraicIff, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nLePow p2 _) (mul_le_mul hδ (hN.trans (pYImpl a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end ThetaFunctions
