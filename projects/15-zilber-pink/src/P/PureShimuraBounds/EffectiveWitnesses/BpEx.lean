import P.PureShimuraBounds.EffectiveWitnesses.DvdRflIff
set_option autoImplicit false
noncomputable section

namespace PureShimura.AlgebraicCoordinates.T
open Matrix PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.AlgebraicCoordinates.K
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition PowLePowRightOneLeTwoCondition CardCondition KeepKeepData RankMatrixCondition matrixInProof_7 MvPolynomialAnalyticOnNhdCondition LamDetCondition EtaleCoordinates)
open InvariantKernel (CutOutInWeightImpl)
open InvariantKernel.J (arithmeticActionIff)
variable {D₀ : Dt} {y₀ : MatrixMvPolynomialCondition D₀.n ℝ} {t₀ : Fin 2 → FlipCondition D₀.n ℚ} {n w₀ C₀ : ℕ} {S : EvenAevalIdentityValuationData}

theorem logBound_7 {N q a b ν L e : ℕ} (inlInr_2 : 0 < N) (q0 : 0 < q) (a0 : 0 < a) (hValuePos_28 : 0 < ν) (h : ν ≤ ((q * N * a) ^ 2 * b) ^ e)
    (l : Real.log N ≤ L) : Real.log ((q * N * a : ℕ) * ν) ≤ (q + L + a + (2 * (q + L + a) + b) * e : ℕ) := by
  have k : ∀ m : ℕ, (m : ℝ) ≤ Real.exp 1 ^ m := fun m => by
    rw [Real.exp_one_pow]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have k1Impl : ((q * N * a : ℕ) : ℝ) ≤ Real.exp 1 ^ (q + L + a) := by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul (k q) ((Real.le_exp_of_log_le l).trans_eq (Real.exp_one_pow L).symm) N.cast_nonneg
      (by positivity)) (k a) a.cast_nonneg (by positivity)
  rw [Real.log_le_iff_le_exp (by positivity), ← Real.exp_one_pow, pow_add, pow_mul, pow_add _ (2 * _), mul_comm 2, pow_mul]
  refine mul_le_mul k1Impl ((Nat.cast_le.2 h).trans ?_) ν.cast_nonneg (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) k1Impl 2) (k b) b.cast_nonneg
    (by positivity)) e

theorem mvPolynomialIff (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (colIdentity : ElimMvPolynomialCondition) (aevalMemSubmodule : MvPolynomialAnalyticOnNhdCondition S) (hk : LamDetCondition) (avImpl : FixedLocusForms.IsNoetherianRingSubmoduleCondition) (mulIdentity_9 : FixedLocusForms.EvalInlCondition) (cut : CutOutInWeightImpl D₀ y₀ t₀) (submoduleInProof_2 : MvPolynomialTotalDegreeCondition_18 t₀ n w₀)
    (valuationLtOne : ContainsSpecialLinearCardCondition_3 t₀ n w₀ S C₀) : ∃ C, C₀ ≤ C ∧ ∀ s, subalgebraInProof_3 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : Dt) p q, AdImpl t₀ n D ι (s 0) t M → TwoFamGenSymData w₀ S C₀ D t M (s 0) w z → AdImpl t₀ n D' ι' (s 0) t' M' →
      TwoFamGenSymData w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → IsStarProjectionCondition E → E.n = D.n → PrimeMatrixCondition D' E p 1 (s 1) →
      (∀ finrankEqLinearMap y, matrixInProof_7 E p t' finrankEqLinearMap → subringInProof_3 D' t' (s 11) y → subringInProof_3 E finrankEqLinearMap (s 12) (aevalIff_2 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', subalgebraInProof_3 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition (s' 5) d ∧ ∀ η, E.subsemiringDep D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.OpensDifferentiableAtToMulData j ∧
            KeepKeepData D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (aevalIff_2 (η * p) y)) z' := by
  obtain ⟨c₁, hk⟩ := hk n
  obtain ⟨c₂, _, -, avImpl⟩ := avImpl D₀ y₀ t₀ cut n
  obtain ⟨c₃, mulIdentity_9⟩ := mulIdentity_9 n
  obtain ⟨C₁, submoduleInProof_2⟩ := submoduleInProof_2
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by omega, ?_⟩
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 toNNRealInProof en bp up q0 lq
  obtain ⟨-, totalDegreeIffEval, hSubmoduleSubfieldNatural, -, -, -, valueEqZero_22, ln⟩ := a
  obtain ⟨hSaIdentity, hAddEqCastLe, hEx_2, ex', hCastNonnegIdentity_6, -, hLogEqBy_30, -⟩ := a'
  have := Q.submatrixIdentity 0 1
  have := Q.submatrixIdentity 1 2
  have := Q.submatrixIdentity 2 3
  have := Q.submatrixIdentity 3 4
  have := Q.submatrixIdentity 4 5
  have := Q.submatrixIdentity 5 6
  have := Q.submatrixIdentity 6 7
  have := Q.submatrixIdentity 7 12
  have := Q.submatrixIdentity 12 18
  have := Q.submatrixIdentity 18 21
  have := Q.submatrixIdentity 21 23
  have := Q.submatrixIdentity 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨finrankEqLinearMap, algebraMapInl_3⟩ := FixedLocusForms.Bc.mulIdentityFlipCondition D' E p 1 (s 1) t' hSaIdentity toNNRealInProof bp fun i => (ex' i).2
  have aE : AdImpl t₀ n E (p * ι') (s 1) finrankEqLinearMap 3 := ⟨toNNRealInProof, en.trans_le totalDegreeIffEval, impOfNatLe_3 (denIdentityRankMulLeRight hSaIdentity hEx_2 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (algebraMapInl_3 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (algebraMapInl_3 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨heightOneSpectrum_37, matrixZModEqEval, hEMembership_4, -, hInl_2, inlInProof_2⟩ := valuationLtOne E _ _ _ _ aE
  obtain ⟨cardInProof_2, ⟨hCardInl, lE, LE⟩, pE⟩ := inlInProof_2 _ (Q.mvPolynomialPolynomial_2 1).totalDegreeIffEval le_rfl
  obtain ⟨eD, ⟨β, lam, MatrixPosDefCondition⟩, -⟩ := g.2.2 _ (Q.mvPolynomialPolynomial_2 1).totalDegreeIffEval (show s 0 ≤ s 1 by omega)
  obtain ⟨hLeRfl_6, -, hLeRfl_7⟩ := g'.2.2 s Q.totalDegreeIffEval le_rfl
  obtain ⟨k, prodEqZero, v, stepSub, normedFieldEqNorm, hvImpl⟩ : TotalDegreeCondition E finrankEqLinearMap 3 (s 13) (s 3) fun y => CardCondition (s 23) (hEMembership_4 y) := pE 12
  change RankMatrixCondition E 3 heightOneSpectrum_37 hEMembership_4 (s 2) at cardInProof_2
  change RankMatrixCondition D M w z (s 2) at eD
  obtain ⟨A, iA, hAuxBnd⟩ := avImpl E _ _ finrankEqLinearMap toNNRealInProof aE.2.1 aE.2.2.1 aE.2.2.2.1 (E.subMembership 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨arithmeticActionIff.2 stepSub, normedFieldEqNorm⟩
  replace iA : InvariantKernel.submonoidInProof_4 E (s 4) A := ⟨iA.1, iA.2.1, FixedLocusForms.Bc.impDenIdentity iA.2.2 (Q.p 3 4 (by omega))⟩
  have vIdentity_4 := bp.2.2.2.2.1
  have primeWittVector := hSubmoduleSubfieldNatural.2.2.2.2.1
  have bp' : PrimeMatrixCondition D' E (A * p) (s 4) (s 4) := impOfNatLe_3 (denIdentityRankMulLeRight toNNRealInProof bp (sumProdMatrix iA.1 iA.2.2 vIdentity_4)) (by omega) (by omega)
  obtain ⟨q', j₁, q1Impl, frameIterateAddApply, hj, j0Impl, isHomogeneousIdentity, it⟩ := mulIdentity_9 E D' (A * p) (s 4) aE.2.1 toNNRealInProof hSaIdentity bp'
    (hEx_2.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace frameIterateAddApply := frameIterateAddApply.trans (Q.p 4 5 (by omega))
  have eeImpl : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [eeImpl] at isHomogeneousIdentity it
  generalize D.n / D'.n = e at e0 le isHomogeneousIdentity it ⊢
  obtain ⟨-, -, -, hCardPos, hCardPos_2⟩ := cardInProof_2.pos
  obtain ⟨-, -, -, finsuppStrictBound, hPosInProof_3⟩ := eD.pos
  obtain ⟨-, -, -, hNormIdentity_3, hPosInProof_2⟩ := hLeRfl_6.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have prodEqMul := Q.m 2 3 (a := e) (b := heightOneSpectrum_37) (by omega) (by omega)
  have M1Impl : 0 < M' * (3 * q') := by positivity
  have y' := hEx_2.2.2.2.1 _ cut.existsMvPolynomialIdeal.2.2.2
  have sz : TotalDegreeCondition D' t' (3 * q') (s 11) (s 4) fun y => CardCondition (s 23) (j₁ y ^ heightOneSpectrum_37 • hEMembership_4 (aevalIff_2 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, isHomogeneousIdentity 3 k v stepSub, ⟨_, y', mul_ne_zero (pow_ne_zero _ (j0Impl _ y')) (by
      rwa [aevalIffIdentity, ← aevalIffIdentity p])⟩, fun y o nz => cardCondition_22 (hvImpl _ (by
        rw [aevalIffIdentity]
        exact (up finrankEqLinearMap y algebraMapInl_3 o).valuationStrictBound iA vIdentity_4 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (j0Impl y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, hZModIdentity_16, z1Impl, T2Impl⟩ := submoduleInProof_2 _ (Q.normLeBoundedContinuousFunction Q (fun _ => le_rfl) 6 17).totalDegreeIffEval D' ι' t' (M' * (3 * q')) ⟨hSaIdentity, hAddEqCastLe,
    impOfNatLe_3 hEx_2 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', M1Impl, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * heightOneSpectrum_37) w' matrixZModEqEval r' (fun y => j₁ y ^ heightOneSpectrum_37 • hEMembership_4 (aevalIff_2 (A * p) y)) z' M' _ (mul_pos e0 hCardPos) g'.1
    (show _ ≤ s 6 by omega) (fun i => subringInProof_38 (isHomogeneousIdentity 3 heightOneSpectrum_37 _ (cardInProof_2.isHomogeneousIdentity i)) (dvd_mul_left _ _)) hLeRfl_6 (dvd_mul_right _ _)
    (fun f => it 3 heightOneSpectrum_37 matrixZModEqEval hEMembership_4 _ _ w' f cardInProof_2 M1Impl) (((sz.instMaxInProof (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).depGt colIdentity
      ((hLeRfl_7 11).instMaxInProof (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).instMaxInProof dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, cardCondition_3 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change PowLePowRightOneLeTwoCondition (s 24) d₁ at z1Impl
  simp only [smul_smul] at T2Impl
  obtain ⟨matrixInProof_10, hMatrixMemDet_2, hMatrixMemDet, dA⟩ := FixedLocusForms.Bc.memDet iA.1 vIdentity_4 iA.2.2
  replace hMatrixMemDet := hMatrixMemDet.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', hElimIdentity_5⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) hCardPos
  obtain ⟨c', -⟩ := addBound_2 D'
  obtain ⟨subalgebraMatrixOfReal, -⟩ := addBound_2 E
  refine ⟨heightOneSpectrum_37, hCardPos, by omega, fun N s' Q' inlInr_2 l1 l2Impl => ?_⟩
  have submoduleMatrix : 0 < q * N * matrixInProof_10 := by positivity
  obtain ⟨ν, hValuePos_28, placeMax_2, co⟩ := aevalMemSubmodule D E r matrixZModEqEval M 3 w heightOneSpectrum_37 z hEMembership_4 _ _ submoduleMatrix eD cardInProof_2 g.2.1 hInl_2
  obtain ⟨d₂, hAdjoinSimple, z2Impl, T1⟩ := hk D E r matrixZModEqEval M 3 w heightOneSpectrum_37 z hEMembership_4 (s 2) β hCardInl lam lE (s 18) _ ν totalDegreeIffEval (by omega) (by omega)
    (primeWittVector.trans (Int.ofNat_le.2 (by omega))) (vIdentity_4.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) submoduleMatrix hValuePos_28 eD cardInProof_2
    (lamInProof_32 MatrixPosDefCondition (Q.p 2 5 (by omega)) le_rfl) (lamInProof_32 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.submatrixIdentity 0 1
  have := Q'.submatrixIdentity 1 2
  have := Q'.submatrixIdentity 2 3
  have := Q'.submatrixIdentity 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * matrixInProof_10 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have k1Impl := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le primeWittVector)
    have k2Impl := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le vIdentity_4)
    generalize (isKillingDistinct D.L ℤ).det.natAbs = a at placeMax_2 k1Impl
    generalize (isKillingDistinct E.L ℤ).det.natAbs = b at placeMax_2 k2Impl
    have b1Impl := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have b2Impl := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have b3Impl := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have logLeNatAbs := logBound_7 (b := a * b * (M * 3)) (e := D.n ^ 2) inlInr_2 q0 hMatrixMemDet_2 hValuePos_28 (placeMax_2.trans_eq (by simp only [mul_assoc])) l2Impl
    generalize a * b * (M * 3) = c at b2Impl logLeNatAbs
    generalize D.n ^ 2 = f at b3Impl logLeNatAbs
    have b4Impl := Q'.m 1 2 (a := 2 * (q + s' 0 + matrixInProof_10) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + matrixInProof_10) + c) * f = u at b4Impl logLeNatAbs
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 submoduleMatrix) (Nat.one_le_cast.2 hValuePos_28))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl logLeNatAbs) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + matrixInProof_10 + u) + 2) (by omega))
  have expLeNorm : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace z1Impl := W.ConsInjectiveIffLinearIndependentTheory.mono z1Impl expLeNorm
  replace z2Impl := W.ConsInjectiveIffLinearIndependentTheory.mono z2Impl lb
  have linearIndependentInProof_56 : ((w' + e * heightOneSpectrum_37 : ℕ) : ℝ) * s' 3 + (heightOneSpectrum_37 + w : ℕ) * s' 3 ≤ s' 5 := by
    have b1Impl := Q'.m 3 4 (a := w' + e * heightOneSpectrum_37) (b := s' 3) (by omega) (by omega)
    have b2Impl := Q'.m 3 4 (a := heightOneSpectrum_37 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add b1Impl b2Impl).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ hAdjoinSimple) (pow_ne_zero _ hZModIdentity_16), W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.mul (W.ConsInjectiveIffLinearIndependentTheory.pow z2Impl _) (W.ConsInjectiveIffLinearIndependentTheory.pow z1Impl _)) linearIndependentInProof_56,
    fun η hIsIntegralIdentity_11 hPowBoundIdentity => ?_⟩
  have i' := padicAlgClEquiv hIsIntegralIdentity_11 (FixedLocusForms.Bc.subsemiringDep_3 iA.1)
  have d' := sumProd (mul_pos q0 inlInr_2) hMatrixMemDet_2 hPowBoundIdentity dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have SpanBoundArithmeticActionCondition := onePosLeRflGt (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ heightOneSpectrum_37) (show KeepKeepData D'.X _ d₂ heightOneSpectrum_37 w
    (fun y => j (aevalIff_2 (A * p) y) • z (aevalIff_2 (η * A⁻¹) (aevalIff_2 (A * p) y))) fun y => hEMembership_4 (aevalIff_2 (A * p) y) from
      ⟨fun i => impGt_2 (T1.1 i) bp'.2.2.2.1, fun i => impGt_2 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, hElimIdentity_5, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, aevalIff_2 (η * A⁻¹) (aevalIff_2 (A * p) y) = aevalIff_2 (η * p) y := fun y => by
    rw [← aevalIffIdentity, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.subringInProof.isUnitDet_4 iA.1)]
  simp only [smul_smul, e1] at SpanBoundArithmeticActionCondition
  rw [show heightOneSpectrum_37 * (e * w) = w * (e * heightOneSpectrum_37) by ring]
  exact ⟨_, (submoduleInProof_44 D').mul_mem ((submoduleInProof_44 D').smul_mem ((submoduleInProof_44 D').pow_mem hj w) ρ') (bijPullIffGt L.lieInProof_3 L.lieInProof_6 c' subalgebraMatrixOfReal
    (L.matrixIdentity_14 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    leRflMulPow (mulCommLeOfEq (leRflMulPow SpanBoundArithmeticActionCondition lb) (leRflMulPow T2Impl expLeNorm) z2Impl z1Impl hCardPos finsuppStrictBound hNormIdentity_3 (mul_pos e0 hCardPos)) linearIndependentInProof_56⟩

theorem comapEqValuation (cut : CutOutInWeightImpl D₀ y₀ t₀) (valuationLtOne : ContainsSpecialLinearCardCondition_3 t₀ n w₀ S C₀) (D : Dt) (M : ℕ) : ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), ∀ ι X, IsStarProjectionCondition D →
    D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι₀ t w, AdImpl t₀ n D ι₀ (X + n) t M ∧ TwoFamGenSymData w₀ S C₀ D t M (X + n) w z := by
  classical
  have ad : ∀ ι X, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι t, AdImpl t₀ n D ι (X + n) t M :=
    fun ι X a b c d e f => let ⟨t, x⟩ := FixedLocusForms.Bc.mulIdentityFlipCondition D₀ D ι X X t₀ cut.existsMvPolynomialIdeal.1 a c fun i => (cut.inv i).2.2.1
      ⟨ι, t, a, b, impOfNatLe_3 c le_self_add le_self_add, x, d, e, f.trans le_self_add, le_add_self⟩
  by_cases h : ∃ X ι t, AdImpl t₀ n D ι X t M
  · obtain ⟨ι₀, t, a⟩ := Nat.find_spec h
    obtain ⟨w, r, z, g⟩ := valuationLtOne D ι₀ _ t M a
    exact ⟨r, z, fun ι X a1 a2 a3 a4Impl ackBound_2 ackBound_3 => have l := Nat.find_min' h (ad ι X a1 a2 a3 a4Impl ackBound_2 ackBound_3)
      ⟨ι₀, t, w, a.mono l, g.1, g.2.1, fun s q l' => g.2.2 s q (l.trans l')⟩⟩
  · exact ⟨0, 0, fun ι X a1 a2 a3 a4Impl ackBound_2 ackBound_3 => (h ⟨_, ad ι X a1 a2 a3 a4Impl ackBound_2 ackBound_3⟩).elim⟩

theorem top (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : HImageDisjointAckConditionCondition := by
  rintro S colIdentity em starIdentity_2 zp logDetEqMax aevalMemSubmodule la ch hk re fa avImpl mulIdentity_9 D₀ ⟨y₀, t₀, cr⟩ n
  classical
  have cut : CutOutInWeightImpl D₀ y₀ t₀ := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  obtain ⟨w₀, finsuppStrictBound, zp⟩ := valuePos_153 zp cr n
  have starIdentity_2 := matrixCondition_49 (n := n) colIdentity starIdentity_2 cut
  have em := matrixInj_2 em cut finsuppStrictBound zp
  have submoduleInProof_2 := submoduleEqZero_3 colIdentity re zp em (matrixInProof_576 colIdentity zp starIdentity_2)
  obtain ⟨C₀, valuationLtOne⟩ := intermediateFieldIff colIdentity logDetEqMax cut.existsMvPolynomialIdeal.2.1 zp starIdentity_2 em submoduleInProof_2 (valuationRelativeInequalityAt colIdentity la (matrixInProof_576 colIdentity zp starIdentity_2))
  obtain ⟨C₁, hInjectiveDistinct, mvPolynomialIff⟩ := mvPolynomialIff addBound_2 colIdentity aevalMemSubmodule hk avImpl mulIdentity_9 cut submoduleInProof_2 valuationLtOne
  obtain ⟨c₁, ch⟩ := ch n
  obtain ⟨c₂, fa⟩ := fa n
  choose r z hz using comapEqValuation cut valuationLtOne
  obtain ⟨c, hc⟩ := gMembership_9 (C₁ + c₁ + c₂ + n) n 31
  refine ⟨c, r, z, fun D ι X M sD totalDegreeIffEval hSubmoduleSubfieldNatural M0 M3Impl valueEqZero_22 => ?_⟩
  obtain ⟨s, Q, s0, factorialBound⟩ : ∃ s, subalgebraInProof_3 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', subalgebraInProof_3 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨cardEqA _ (X + n), subalgebraInProof_64, rfl, fun L l =>
    ⟨_, (subalgebraInProof_64 (Y := X + n + ⌈L⌉₊)).mvPolynomialPolynomial_2 24, subalgebraInProof_64.oneLeFinrank le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (subalgebraInProof_64.submatrixIdentity 0 24))), hc X L l⟩⟩
  have := Q.submatrixIdentity 0 1
  have := Q.submatrixIdentity 1 2
  have := Q.submatrixIdentity 2 3
  have := Q.submatrixIdentity 3 4
  have := Q.submatrixIdentity 4 11
  have := Q.submatrixIdentity 11 17
  have := Q.submatrixIdentity 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, expLeNorm⟩ := factorialBound 0 le_rfl
    have := Q'.submatrixIdentity 0 7
    rw [add_zero] at expLeNorm
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast expLeNorm)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X sD totalDegreeIffEval hSubmoduleSubfieldNatural M0 M3Impl valueEqZero_22
  rw [s0] at a g
  obtain ⟨eD, ⟨β, lam, MatrixPosDefCondition⟩, -⟩ := g.2.2 s Q.totalDegreeIffEval le_rfl
  refine ⟨⟨w, supIdentityBound eD (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' hSaIdentity hEx_2 hCastNonnegIdentity_6 bpInProof hLogEqBy_30 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) totalDegreeIffEval (by omega) eD β lam (s 17) (Nat.cast_nonneg _)
      (lamInProof_32 MatrixPosDefCondition (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have analyticAtInProof : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, l2Impl, expLeNorm⟩ := factorialBound _ analyticAtInProof
    exact ⟨σ, 𝔇, β, h, etaleCoordinates_3 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl l2Impl) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans expLeNorm), h2⟩
  by_cases ddImpl : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.ConsInjectiveIffLinearIndependentTheory.mono W.ConsInjectiveIffLinearIndependentTheory.ackMembership (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (ddImpl (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X hSaIdentity (ddImpl.trans totalDegreeIffEval) hEx_2 hCastNonnegIdentity_6 bpInProof hLogEqBy_30
  rw [s0] at a' g'
  obtain ⟨-, -, -, w1Impl, lw⟩ := eD.pos
  obtain ⟨-, -, -, hSuccIdentity, lw'⟩ := (g'.2.2 s Q.totalDegreeIffEval le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X totalDegreeIffEval sD hSaIdentity hEx_2.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos ddImpl (Nat.pos_of_ne_zero fun z => hSaIdentity.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have mulVecLinArithmeticAction := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => mvPolynomialIff s Q.totalDegreeIffEval D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (impOfNatLe_3 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun finrankEqLinearMap y x ⟨l', b1Impl, b2Impl, b3Impl⟩ =>
      subringInProof_3.mono ((f2 p hp).2.2.2.1 t' finrankEqLinearMap _ l' y x b1Impl b2Impl b3Impl) mulVecLinArithmeticAction) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have natDegreeBound := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp natDegreeBound
  have b1Impl := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have b2Impl := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 hSuccIdentity, mul_pos p0 (mul_pos e0 w1Impl), b2Impl.trans (by omega), fun N inlInr_2 => ?_⟩
  obtain ⟨s', Q', l1, l2Impl, expLeNorm⟩ := factorialBound _ (Real.log_natCast_nonneg N)
  choose! d d0 totalDegreeEqElim hd using fun p hp => hm p hp N s' Q'.totalDegreeIffEval inlInr_2 l1 l2Impl
  have := Q'.submatrixIdentity 0 5
  have := Q'.submatrixIdentity 5 6
  have hT : ∀ T ⊆ 𝓓, PowLePowRightOneLeTwoCondition (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.inlMemInr T d _ fun p m => totalDegreeEqElim p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.ConsInjectiveIffLinearIndependentTheory.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have logLeMul : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) expLeNorm
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.pow zp μ) logLeMul, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, hIsIntegralIdentity_11, rfl, hPowBoundIdentity⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := natDegreeBound p hp
  refine (hd p hp η hIsIntegralIdentity_11 hPowBoundIdentity).imp fun j T => ⟨T.1, ?_⟩
  have T1 := bInProof_2 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have prodEqZero := Nat.le_mul_of_pos_left k (m0 p hp)
  have T2Impl := bInProof_2 (powLeExp_3 T1 (Nat.pos_of_mul_pos_left p0)) (W.ConsInjectiveIffLinearIndependentTheory.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le prodEqZero]) logLeMul)
  rwa [← pow_add, Nat.sub_add_cancel prodEqZero, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at T2Impl

end PureShimura.AlgebraicCoordinates.T
