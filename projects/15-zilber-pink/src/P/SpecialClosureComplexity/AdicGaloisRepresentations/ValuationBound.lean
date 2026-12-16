import P.SpecialClosureComplexity.AdicGaloisRepresentations.PolynomialIdentity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.subgroupInProof_6
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {𝔱 V : CoeffConstantZeroCondition D.n} {N d : ℕ} {z : MatrixMvPolynomialCondition D.n ℤ} {f : Polynomial ℤ}

theorem valuationBound_5 (chartAtEqFderiv : EqvSymCondition → SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) (oneIdentity_20 : PrimeNumberFieldCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (jd : RangeFilterMatrixCondition) (wf : ArithmeticBoundConditionCondition) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (ta : subalgebraExpSym) (submoduleInProof_140 : DifferentiableDimCondition)
    (sl : MvPolynomialSubgroupCondition) (submodulePderivGt : DiagonalFMembershipSubalgebra) (morSubalgebraEndGt : AdicIndexBounds.IntermediateFieldIsAlgClosed) (S : EvenAevalIdentityValuationData) : ArtinLSeriesCondition_8 S := by
  intro ch ty fixedFieldMemIcc f₀ D
  obtain ⟨c₁, ch⟩ := chartAtEqFderiv ch
  obtain ⟨c₂, fixedFieldMemIcc⟩ := fixedFieldMemIcc D
  obtain ⟨c₃, tr⟩ := tor ta D
  obtain ⟨c₄, wf⟩ := wf D.n
  obtain ⟨diagonalInProof_6, morSubalgebraEndGt⟩ := morSubalgebraEndGt ((D.n + 1) ^ (D.n + 1))
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * diagonalInProof_6 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h primeInProof => ?_⟩
  have matrixInProof_6 := (ty D U y G.evalInProof_2.1).1
  obtain ⟨s1, -, s3Impl⟩ := st D U y G.evalInProof_2.1.1
  obtain ⟨smImpl, -, cm, -⟩ := s3Impl e F
  obtain ⟨le, B', z, f, d, b', T⟩ := tr h
  obtain ⟨-, caImpl, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.evalInProof_2.1.1 F T le
  obtain ⟨fd, fr, rtImpl, st'⟩ := detIdentity_2 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := existsNumberFieldFinrank F₁
  have natStarIdentityGt := morSubalgebraEndGt F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.mNePolynomial.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.mNePolynomial.2.2.2.2 _ (rtImpl σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, dbImpl, cbImpl, fixedFieldMemIcc⟩ := fixedFieldMemIcc k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  obtain ⟨hEval_6, nb, totalDegreeIffEval⟩ := G.evalInProof_2.2
  obtain ⟨⟨Ω, optionEquivLeftEqPolynomial, oneMemPow, evalEqFderiv⟩, -⟩ := wf D.L e _ (detNeZero D.mem) smImpl caImpl
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * hEval_6 := ⟨_, rfl⟩
  have p3Impl := h.1
  have tendstoGtAtTop : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.valuationBound_5.1; have := totalDegreeIffEval.1; rw [hr]; positivity
  have mvPolynomialInProof := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => primeInProof _ (oneMemPow ω.2)
  choose l u _ l1 l2Impl expLeNorm logLeMul using fun ω : Ω => ch (matrixInProof_61 F₁ ⊓ matrixInProof_61 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (GaloisRepresentations.B.matrixBound_23 le_sup_left) (GaloisRepresentations.B.matrixBound_23 le_sup_right)⟩ (fun ρ m => ⟨matrixIff_2.2 fun a i => (congrArg (τ ω)
      (matrixIff_2.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (matrixInProof_61 K).mul_mem ((matrixInProof_61 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(fullCondition_65 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (fullCondition_65 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have natDegreeBound : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' divisorsInProof_3 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := tr h'
    obtain ⟨-, ca', -, eeImpl, -⟩ := sl D U y e divisorsInProof_3 _ z' f' d' G.evalInProof_2.1.1 F T' le'
    have lv := subringInProof_30 v.hp.1 p3Impl fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have natAbsInProof_2 := subringInProof_30 v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin jd (a := matrixInProof_8 (isAlgebraicIff (w (3 * N)).1)) (a' := (matrixInProof_8 (isAlgebraicIff (w' (3 * N)).1))⁻¹) smImpl caImpl evalEqFderiv fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := existsNumberFieldFinrank (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', supportEqUpdate, elimMono⟩, -⟩ := oneIdentity_20 _ (u ω) (F₁ ⊔ K)
    have hStarRingAutEqStar : ∀ {A : snocLast}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ matrixInProof_61 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (elimMono a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (matrixIff_2.1 j a m))
    exact polynomialIdentity_2 oneLtValuation prodEqZero genIdentity st submoduleInProof_140 submodulePderivGt R G matrixInProof_6 F s s' h h' T T' caImpl ca' eeImpl totalDegreeIffEval (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (natDegreeBound ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (natDegreeBound ω) cn
      (fun W => fixedFieldMemIcc _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (l2Impl ω)) lv natAbsInProof_2 supportEqUpdate
      (matrixIff_2.2 fun a m => (hStarRingAutEqStar le_sup_right (expLeNorm ω).2 a m).trans (matrixIff_2.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => hStarRingAutEqStar le_sup_left (expLeNorm ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have analyticAtInProof : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have hLogNonnegIdentity := Real.log_nonneg q0
    have b0Impl : (0 : ℝ) ≤ B := B.cast_nonneg
    have y1Impl : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (natStarIdentityGt.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.valuationBound_5.2.1.trans ‹_›)) (dbImpl.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have hRLeY := Real.log_le_log (Nat.cast_pos.2 tendstoGtAtTop) (Nat.cast_le.2 y2)
    have maxInProof := Real.log_le_log (by positivity) (Nat.cast_le.2 (cbImpl.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at hRLeY maxInProof
    have ofRealInv : ((matrixInProof_61 F₁ ⊓ matrixInProof_61 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((fullCondition_65 F₁).1.trans_le fr) ((fullCondition_65 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at logLeMul
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have x2Impl : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using optionEquivLeftEqPolynomial)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((logLeMul ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (GaloisRepresentations.B.powBoundInProof_41 x2Impl _) (by linarith))) _)) _
    push_cast at maxInProof hRLeY y1Impl ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]

end PureShimura.GaloisRepresentations.subgroupInProof_6
