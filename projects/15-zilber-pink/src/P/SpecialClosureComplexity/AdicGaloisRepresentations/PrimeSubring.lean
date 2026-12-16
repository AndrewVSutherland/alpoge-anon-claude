import P.SpecialClosureComplexity.AdicGaloisRepresentations.CaTor
import P.SpecialClosureComplexity.AdicGaloisRepresentations.PrimeSubring2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
open Filter Topology
variable {S : EvenAevalIdentityValuationData}
theorem existsSubmodule_23 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (dimInProof_2 : F.LieValuationPrimesCondition) (valuationBound : NormedFieldCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) (submoduleBound_3 : MatrixPrimeCondition) (commuteRefl : ValuationConditionLieCondition) (idealMvPolynomial : ValuationPrimesAevalIdentity_2)
    (extInProof_123 : Ext S → SubmoduleSubalgebraCondition_5 S) (x : Ext S) (rk : SubalgebraPrimeCondition_2 S) {D U₀} (s : Top.SubmoduleForAllDataCondition D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (factorialBound : ∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y) {c c' ζ} (_ : c' ≤ submoduleInProof_30) (prodEqZero : PureShimuraBounds.EffectiveWitnesses.IsAlgebraicSubringCondition_3 S D r₀ c c' ζ) (valuationLtOne : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_7 S D c)
    (id : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_3 D c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, prodEqZero⟩ := prodEqZero
  obtain ⟨c₁, _, valuationLtOne⟩ := valuationLtOne
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, tendstoGtAtTop, r1, valuationLtOne⟩ := valuationLtOne y k η hi hh
  have x2Impl : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i b2Impl b4Impl b3Impl m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (addLePow_6 x2Impl r1 ((Real.log_le_self (by positivity)).trans (powBoundInProof_41 x2Impl _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have p3Impl := cLtP w b3Impl (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, prodEqZero, -, ce, -⟩ := prodEqZero p w y γ b2Impl (factorialBound y hi.1 hy) ((expSymIff (R := R) (by omega) mk).1 m) (by omega)
    (b4Impl ▸ matrixIff_2.1 σ.2 _ hz) (valuationLtOne p w (mt (·.mul_right _) b3Impl) (b4Impl ▸ matrixIff_2.1 σ.2)) (b4Impl ▸ mk)
  obtain ⟨θ, e1, e2, e3Impl, ⟨N, n1, j, n2Impl⟩, N', toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := ce x.ar.1
  obtain ⟨pairIdentity, -, d1, d2, ⟨_, -, d3⟩, -⟩ := prodEqZero.frob
  have subringInProof_8 : matrixInProof_4 δ *ᵥ z = z := submoduleIff (W := (matrixInProof_4 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (d2 a h))) prodEqZero.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z prodEqZero.tor.1.1 θ N N' (p ^ j) e3Impl.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (kMembership (Rat.castHom ℝ) e1) ((mapMatrixInProof (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) subringInProof_8)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((fullCondition_66 D).1 𝔱 δ (Submodule.ext fun b =>
      cenIff.trans (prodEqZero.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) n2Impl powBoundInProof_3 addLePow
  have t := submoduleBound_3 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk prodEqZero
  obtain ⟨W', -, submoduleInProof_20, hValuationEqMax, mvPolynomialEval, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o logLeNatAbs => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast powMulPowLePowLeft (addLePow_6 p2 (addLePow_6 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast toNNRealSubmodule))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w1Impl, w2Impl, submoduleExpSym, -⟩ := t l o
  have u := w1Impl.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {matrixInProof_8 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, hSupportMonomialIdentity_2, rfl⟩ := qNeSubmodule log logLeNatAbs (mul_pos c0 pairIdentity)
    rw [← algebraMapIdentity_2, matrixMapSmulEq]
    refine semiconjByMembership ?_ _ (kMembership v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l _)).2 a hSupportMonomialIdentity_2).1 q))
    rintro _ rfl
    refine ⟨matrixInProof_8 δ ^ f, pow_mem (kMembership (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← canonicalHeightsEqMatrix v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map submoduleExpSym v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => idealMvPolynomial D U y _ (commuteRefl D U y ex.1).1 (integralBoundIff_4.2 (Submodule.span_mono (Set.image_mono (subDepLeAevalIdentity dimInProof_2 ex.1 ex.2.1))
    (integralBoundIff_4.1 (normalizerIffMul.2 (vMembership_7 (mvPolynomialIffMatrix (polynomialEqMatrix R mk) (x.prodEqZero.2.2.2.2.1 D σ y γ _ mk (subDep_2 hi.1)) v.κ) (algebraMapIdentity_2 v.κ a ▸ kMembership v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).2 a logLeNatAbs).1)))))) (minpolySeparable_5 (sep.map (f := Rat.castHom ℂ)) ((aevalIdentity_47 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (addLeM_2 valuationBound log fullCondition_66 v e (fun τ => extInProof_123 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) logLeNatAbs b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconjByMembership (W := W.map v.κ) (𝒜 := vanishingIdealIff D (matrixInProof_8 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commuteMatrix_3 v.κ w2Impl ω h).symm⟩]) π m
    have := (matrixInProof_25.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w1Impl.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w1Impl.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w1Impl.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (indexDistinct R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 pairIdentity) o
  rw [← pow_mul] at h
  rw [← powIdentity_72 i oneLtValuation log (show σ ∈ K R (3 ^ 2) from top.1) e o', powEqMatrix_2 i fullCondition_66 submoduleInProof_20 hValuationEqMax mvPolynomialEval e, ← powEqMatrix_2 v.κ fullCondition_66 w1Impl w2Impl submoduleExpSym e]
  obtain ⟨a', q, q0, hSupportMonomialIdentity_2, e'⟩ := qNeSubmodule log logLeNatAbs o'
  refine spectrumBound D.mem (algebraMapIdentity_2 v.κ a ▸ kMembership v.κ (Algebra.adjoin_le ?_ (adjoinMembership_8 log h hSupportMonomialIdentity_2))) (mapMatrixInProof _ (isNonarchimedeanFactorial R l _).1.2)
    ((isNonarchimedeanFactorial R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', matrixMapSmulEq]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura.GaloisRepresentations.B
namespace PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory B Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition SubalgebraNumberFieldCondition ModelSequenceOfBlowupsCondition_2)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open SpecialClosureComplexity.R (valuationLeOne_6 normLeHeight coeffLeCard integralBoundLeLinearMap integralBoundBound integralBoundMembership qParamIff matrixIdentity_62 colIdentity_2 matrixIdentity_94)
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open PureShimura.LT (linearMapCompLeft algebraMapIdentity_14 algebraMapMapMulVecEq)
open InvariantKernel (matrixInProof_8)
open scoped IntermediateField
variable {S : EvenAevalIdentityValuationData}
theorem existsSubmodule_24 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (inrEqPow : ValuationPrimesAevalIdentity) (coeffIffRange : PrimeCanonicalHeightsCondition) (log : EncArrCondition) (fullCondition_65 : NumberFieldMatrixCondition) (commuteRefl : ValuationConditionLieCondition) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (ty : AevalIdentitySubmoduleSubmodule) {D U₀}
    (gen : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtLogBound D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ submoduleInProof_30) (r2 : 2 < r₀) (factorialBound : ∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y)
    {c c' mm} (_ : c' ≤ submoduleInProof_30) (prodEqZero : PureShimuraBounds.EffectiveWitnesses.SubringSubalgebraCondition_8 S D r₀ c c' mm) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtSel S D U₀ mm c r₀ := by
  obtain ⟨-, prodEqZero⟩ := prodEqZero
  obtain ⟨b, _, genIdentity⟩ := gen
  obtain ⟨w⟩ := (pxImpl r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.evalInProof_2.1).1
  obtain ⟨g1, ⟨N, n1, n2Impl⟩, -⟩ := genIdentity y U t B g m
  have n0 := n2Impl.1
  obtain ⟨r, k₁, _, tendstoGtAtTop, mulMemToSubmodule, fkImpl, derivationMvPolynomial, h⟩ := prodEqZero y k η _ t ((B + 1) * N) (factorialBound y i.1 hy) i o g1 (denDvdQ (by positivity) (B + 1) (by simp) fun a =>
    (n2Impl.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [zeroLocusGt], h⟩) fun j => (g.fullEqSingle.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have hValuePos_3 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have x2Impl : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    powMulPowLePowLeft (le_of_eq_of_le (by push_cast; ring) (addLePow_6 (x2Impl p q) (valuationEqOne_3 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (powAddMulLeMul (x2Impl p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (powMulPowLePowLeft (valuationEqOne_3 (a := B + 2) (by simp only [X]; linarith)) b))
        (valuationEqOne_3 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := x2Impl 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, logLePow_5 x0 tendstoGtAtTop (by omega) (mulMemToSubmodule.trans h0) (logLePow_17 x0 _), inferInstance,
    fkImpl.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (fullCondition_65 k₁).2 q O σ p fun e => n ((derivationMvPolynomial q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn subringInProof_24 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ matrixIff_2.1 σ.2 a (l j)) (e ▸ hγ)
    ((expSymIff (by omega) hγ).1 cn) (coeffIffRange D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (iffMapEqZeroMapZero w.κ).1 (idealMemAdjoin inrEqPow commuteRefl g m ((subringInProof_24.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.evalInProof_2.1)
        ((iffMapEqZeroMapZero _).2 (valueEqZero_205 hA p)) ((iffMapEqZeroMapZero _).2 (valueEqZero_205 hA q)) (mapRatCastMapEqZeroEq w.κ (zeroLocusGt t) ▸ (iffMapEqZeroMapZero _).2 p') (mapRatCastMapEqZeroEq w.κ (zeroLocusGt t) ▸ (iffMapEqZeroMapZero _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨cLtP v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (x2Impl p p.cast_nonneg)) (by omega))⟩
end PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
namespace PureShimura.GaloisRepresentations.subgroupInProof_6
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul submatrixIdentity_3 addLeMax_4)
theorem aevalIdentityBound_11 {D : Dt} {c : ℕ} (h : PureShimuraBounds.ValInvImpTheory.logBoundFullCondition D c) : ∀ {C : D.BaseBaseIsAlgebraicYData} {y V t p} {v : MatrixSubmoduleArithmeticAction p} {E x w 𝔱 δ₀}, N.SubAevalIdentityCondition C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ aevalIdentity_2 D V ⊔ D.cenImpl V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ EvalPderivCondition D 𝔱 N z f d := fun ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => cenIff.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
end PureShimura.GaloisRepresentations.subgroupInProof_6
namespace PureShimura.GaloisRepresentations.MonoCondition
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Finset
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (canonicalHeights_3)
open SpecialClosureComplexity (MvPolynomialCardCondition_2 adjugateMatrix submoduleMatrixProjectiveVarieties aevalIdentity_2)
open AdicIndexBounds (PrImpl subalgebraInProof_2 SubsemiringDepSubringCondition existsCastSubmatrix existsIsUnitFactorial)
open AdicIndexBounds.Ab (subgroupSubalgebra)
open A (normIff normBoundInProof_3 addLeMax_4 submatrixIdentity_3 tailGt adjugateMatrixIffNorm)
open subgroupInProof_6 (instMaxInProof_2 normBoundInProof_9 normBoundInProof_8 lamGt)
theorem powIdentity_887 {G : Type} [Group G] (u x : G) (k : ℕ) : (u⁻¹ * x * u) ^ k = u⁻¹ * x ^ k * u := by
  simpa using conj_pow (a := u⁻¹) (b := x) (i := k)
theorem algGt_2 {n : ℕ} {A : FlipCondition n ℚ} {b : MatrixMvPolynomialCondition n ℚ} (h : A *ᵥ b = b) (k : ℕ) : A ^ k *ᵥ b = b := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ, ← mulVec_mulVec, h, i]
theorem existsSubmodule_15 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (rangeLeStar : DetDiagonalFMembershipCondition) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (S : EvenAevalIdentityValuationData) (mulBoundInProof : SpecialClosureComplexity.PrimeValuationPrimesCondition) (ty : SpecialClosureComplexity.AevalIdentitySubmoduleSubmodule) (D : Dt) (hn : D.n ≤ submoduleInProof_30)
    (hk : (isKillingDistinct D.L ℤ).det.natAbs ≤ submoduleInProof_30) (ta : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.logBoundFullCondition D c) {mm : ℕ} (logBound_4 : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity_3 D mm c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity_4 S D mm c := by
  classical
  obtain ⟨c₁, _, ta⟩ := ta
  obtain ⟨c₂, _, logBound_4⟩ := logBound_4
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (isKillingDistinct D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, by subst hc; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ sumLeIsNonarchimedean h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := subgroupInProof_6.aevalIdentityBound_11 ta h.toLexIdentity
  have nm := (subgroupInProof_6.N.powIdentity_19 st G h.toLexIdentity).2 _ ((ta.ker _).1.2 (valueEqZero_5 _))
  obtain ⟨p3Impl, r₀, γ, c, e', δ, mk, hAppIdentity_4, ⟨mp, addBound_2⟩, injectiveIdentity⟩ := h
  rw [sumLeIsNonarchimedean] at mk
  obtain ⟨d₂, d2, d3, logBound_4⟩ := logBound_4 𝔱 x _ z f d₁ hAppIdentity_4.tor.1 ta mp
  obtain ⟨N₁, n1, totalDegreeIffEval⟩ := G.evalInProof_2.2
  obtain ⟨tg, ce, -⟩ := st D U y G.evalInProof_2.1.1
  have expIdentity_19 : ∀ M, subringInProof p M → existsIsUnitFactorial (w M) ∈ subgroupSubalgebra D := fun M q => ((canonicalHeights D 3).2 _ (((canonicalHeights D 3).1 _).1 (hAppIdentity_4.zModIdentity M q).1).1).2.2
  have h1 : ∀ M, subringInProof p M → ∀ a ∈ aevalIdentity_2 D U, isAlgebraicIff (w M).1 *ᵥ a ∈ aevalIdentity_2 D U := fun M q => by
    rw [← ((genIdentity D).choose_spec y U t B G (ty D U y G.evalInProof_2.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.aevalEqPolynomial _).comap (isAlgebraicIff (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (injectiveIdentity.2.2.1 M q).2 a i, _, (injectiveIdentity.2.2.1 M q).2 b j, MvPolynomialIsHomogeneousCondition.colIdentity (expIdentity_19 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (subalgebraInProof_2 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ subgroupSubalgebra D ∧ g.1 *ᵥ zeroLocusGt t = zeroLocusGt t :=
    ⟨⟨⟨{g | g ∈ subgroupSubalgebra D ∧ g.1 *ᵥ zeroLocusGt t = zeroLocusGt t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set PrImpl, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, expAevalIdentity p w W ∧
    ¬ subalgebraInProof_9 (2 * D.n) (flipCondition l (aevalIdentity_2 D U)) ((flipCondition l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have factorialBound : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : SubsemiringDepSubringCondition D.n l, (IntermediateFieldUnfoldInlCondition u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * existsCastSubmatrix l α ∈ intermediateFieldInProof_13 D.n l ∧
        ∀ l' : PrImpl, l' ≠ l → existsCastSubmatrix l' α ∈ intermediateFieldInProof_13 D.n l' ∧ ‖(existsCastSubmatrix l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ subgroupSubalgebra D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ MvPolynomialIsHomogeneousCondition_2 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • isAlgebraicIff A ∧
        s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt z)} ∧ ¬ ‖(u⁻¹ * existsCastSubmatrix l (s ^ mm) * u).1‖ ≤ 1) ∧ ∀ N, subringInProof p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((existsCastSubmatrix l (existsIsUnitFactorial (w N)))⁻¹.1 * canonicalHeights_3 (isAlgebraicIff (γ N)) * (existsCastSubmatrix l (existsIsUnitFactorial (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 countableMvPolynomial => by
    obtain ⟨nd, W, w1Impl, pderivGt⟩ := (hB l).1 m
    obtain ⟨W', hSuccIdentity, w2Impl, -, -, submoduleExpSym⟩ := prodEqZero D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ p3Impl mk hAppIdentity_4 l (factorialBound l m).2
    obtain rfl := matrixEqRowCoordinates w1Impl hSuccIdentity v.hp.1 p3Impl (factorialBound l m).2
    have submoduleInProof_20 := subgroupInProof_6.isFractionRingIsAlgebraicIffMem_3 w1Impl v.hp.1 p3Impl (factorialBound l m).2 _ fun M q => subgroupInProof_6.canonicalHeightsMembership (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, s3Impl, s4Impl, cardGt, sj, synthInstanceCheckSynthOrder⟩ := logBound_4 l M nd.1.1.1.2 M0 countableMvPolynomial
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 s4Impl.2.1.isUnit
    have valuationSubringMembership := kkImpl.1 (show existsCastSubmatrix l (s ^ mm) ∈ intermediateFieldInProof_13 D.n l by
      rw [map_pow]; exact pow_mem (intermediateFieldMembership_2 s4Impl (l.2.coprime_iff_not_dvd.1 (s3Impl.of_dvd_right (dvd_mul_right _ _)).symm)) mm)
    obtain ⟨π, pj⟩ := subgroupInProof_6.inlGtInr (l := l) tg.1.2.1 totalDegreeIffEval nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := rangeLeStar _ D.L l ⟨_, D.mem⟩ (by have := (factorialBound l m).1; omega) (by
        rw [← mapMatrixIdentity_6 (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (existsCastSubmatrix l (s ^ mm)).1 (subgroupInProof_6.submoduleInProof_36 ta nd.1.1.1.1) pj (subgroupInProof_6.addGtSubMem nm) (subgroupInProof_6.mulMemExistsSingle (subgroupInProof_6.mulMemExistsSingle (subgroupInProof_6.existsSingleMembership w2Impl) r1) w2Impl)
      (adjugateMatrixIffNorm.2 ⟨mapMatrixInProof_3 (Rat.castHom ℚ_[l]) (show D.Hom D (s ^ mm).1 from (subgroupSubalgebra D).pow_mem (x := s) s1 mm).1, valuationSubringMembership.1, _, (existsCastSubmatrix l (s ^ mm)).mul_inv, valuationSubringMembership.2⟩)
      (subgroupInProof_6.leAntisymmKerEq (l := l) ta ▸ subgroupInProof_6.powBoundInProof_125 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ submoduleMatrixProjectiveVarieties b = submoduleMatrixProjectiveVarieties b by rw [← mulVec_mulVec, ← mulVec_mulVec, submoduleExpSym b a, mulVec_mulVec, (lamGt w2Impl.1.1).2, one_mulVec],
          (subgroupInProof_6.canonicalHeightsIdentity _ b).trans (congrArg submoduleMatrixProjectiveVarieties (algGt_2 (s2 b a) mm))⟩) (subgroupInProof_6.leAntisymmKerEq (l := l) ta ▸ synthInstanceCheckSynthOrder) fun a => pderivGt fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict submoduleInProof_20) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 w2Impl.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, b1Impl, b2Impl⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨submoduleInProof_20 _ b1Impl.1, _, subgroupInProof_6.leAntisymmKerEq (l := l) ta ▸ b1Impl.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (normBoundInProof_3 (normBoundInProof_8 w2Impl).1 _).trans (b2Impl.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (normBoundInProof_3 (normBoundInProof_8 w2Impl).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (lamGt w2Impl.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := z2Impl.isUnit_exp
    simp only [← hu, ← coe_units_inv, normIff zero_le_one, normIff (pow_nonneg l.1.cast_nonneg D.n)] at powMemAddSubmonoid
    refine ⟨u, ⟨⟨powMemAddSubmonoid.1, powMemAddSubmonoid.2.1⟩, fun M M0 countableMvPolynomial => ?_⟩, ⟨s, s1, q, A, s2, s3Impl, s4Impl, cardGt, sj, powMemAddSubmonoid.2.2.2⟩, fun N lv natDegreeBound => ?_⟩
    · have analyticAtInProof : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, a4Impl, -, ackBound_2⟩ := mulBoundInProof D _ y l M Z tg M0 countableMvPolynomial z1Impl z2Impl _ (inv_pos.2 analyticAtInProof)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : PrImpl, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, a4Impl _ (ce ▸ G.fullEqSingle.1.1)⟩, isOpenMemTarget ?_, fun l' a => ⟨intermediateFieldMembership_2 a2 (nd l' a j), instValuationSubringMax (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le powMemAddSubmonoid.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ analyticAtInProof).1 (by rw [mul_one]; exact (normIff_3 (inv_pos.2 analyticAtInProof)).2 ackBound_2))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = existsCastSubmatrix l (existsIsUnitFactorial (w N)) := ⟨_, rfl⟩
      have oneMemPow : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨instMaxInProof_2 _, instMaxInProof_2 _, (normIff (norm_nonneg _)).1 (w1Impl N lv)⟩
      rw [← o, show ω⁻¹.1 * canonicalHeights_3 (isAlgebraicIff (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - canonicalHeights_3 (isAlgebraicIff (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (lamGt w2Impl.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact addLeMax_4 powMemAddSubmonoid.2.2.1 (normLeR_4 ⟨powMemAddSubmonoid.1, powMemAddSubmonoid.2.1⟩ (((nlImpl oneMemPow.2.1 _).trans (submatrixIdentity_3 ((finrankEqProd (normBoundInProof_8 w2Impl).1 _).trans ((finrankEqProd (normBoundInProof_8 r1).1 _).trans
        ((finrankEqProd (normBoundInProof_8 w2Impl).2 _).trans oneMemPow.2.2))) (addLeMax_4 ((nlImpl (normBoundInProof_8 r1).1 _).trans oneMemPow.2.2) ((finrankEqProd oneMemPow.1 _).trans
          ((normIff (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((normBoundInProof_9 natDegreeBound).trans_eq (mul_one _).symm)))
  have logLeFinrank : ∀ T : Finset PrImpl, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 primrecGtUnpair wittVector using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (factorialBound l (hT m)).1; omega)).mul_left (isRelPrimeBind (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : subringInProof p N := hN ▸ subgroupInProof_6.subringInProof_30 v.hp.1 p3Impl (v.hp.1.coprime_iff_not_dvd.1 (isRelPrimeBind (l := ⟨p, v.hp.1⟩) (fun a => (factorialBound _ (hT a)).2 rfl) _).symm)
    have hSubringEqPowPos : subringInProof p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have sumSubDistribSubEqAddNegGt : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : PrImpl => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := linearIndependentIdentity 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (subalgebraInProof_2 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ subgroupSubalgebra D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s.1 :=
      ⟨⟨⟨{s | s ∈ subgroupSubalgebra D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', derivationInProof_15 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [isAlgebraicIff], by simp [isAlgebraicIff]⟩, fun _ => Iff.rfl⟩
    obtain ⟨𝒯, hT'⟩ : ∃ 𝒯 : Submonoid (subalgebraInProof_2 D.n), ∀ r, r ∈ 𝒯 ↔ ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt z)} ∧ s ^ mm = r :=
      ⟨⟨⟨{r | ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt z)} ∧ s ^ mm = r}, by
        rintro _ _ ⟨a, a1, a2, rfl⟩ ⟨b, b1Impl, b2Impl, rfl⟩
        exact ⟨a * b, mul_mem a1 b1Impl, mul_mem a2 b2Impl, Commute.mul_pow (Units.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b2Impl
          (Algebra.commute_of_mem_adjoin_self a2).symm)) mm⟩⟩, 1, one_mem _, one_mem _, one_pow _⟩, fun _ => Iff.rfl⟩
    have aevalEqZero := lNeCard 𝒯 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, s3Impl, s4Impl, cardGt, sj, synthInstanceCheckSynthOrder⟩ := primrecGtUnpair l m
      have natDegreeBound : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : PrImpl => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have isAdicCompleteIdeal : ∀ a ∈ T, q.Coprime a := fun a b => s3Impl.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (natDegreeBound a b c)).mul_left _)
      exact ⟨s ^ mm, (hT' _).2 ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (s3Impl.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (isAdicCompleteIdeal a b).pow_right _), s4Impl⟩, sj, rfl⟩, synthInstanceCheckSynthOrder, fun a b c => by
          rw [map_pow, ← powIdentity_887]; exact pow_mem (mulMemIntermediateField (u1 a b).1 (natDegreeBound a b c) (instValuationSubringMax cardGt (a.2.coprime_iff_not_dvd.1 (isAdicCompleteIdeal a b).symm))) mm⟩
    clear primrecGtUnpair hB prodEqZero logBound_4 ta genIdentity st rangeLeStar
    obtain ⟨ω, o⟩ : ∃ ω, ω = existsIsUnitFactorial (w (N ^ 2)) := ⟨_, rfl⟩
    have oneMemPow : ∀ l : PrImpl, existsCastSubmatrix l ω ∈ intermediateFieldInProof_13 D.n l := fun l => o ▸ kkImpl.2 ⟨instMaxInProof_2 _, instMaxInProof_2 _⟩
    have continuousLinearMapInProof := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨expIdentity_19 _ hSubringEqPowPos, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg zeroLocusGt (injectiveIdentity.2.2.1 _ hSubringEqPowPos).1)⟩)) g1)
    have subgroupInProof_2 : ∀ l : PrImpl, ‖(N : ℚ_[l])‖ * ‖(existsCastSubmatrix l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(existsCastSubmatrix l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (normBoundInProof_9 (sumSubDistribSubEqAddNegGt l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (algebraMapMemV (inv_mem (oneMemPow l)) (normLeR (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (normLeR (oneMemPow l) (algebraMapMemV ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (kkImpl.1 (mul_mem (oneMemPow l) ((g2 l).2 m))).imp (mul_le_one₀ (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.logBound_23 N) (norm_nonneg _)) (mul_le_one₀ (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.logBound_23 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := xIdentity_58 fun l => (canonicalHeightsIdentity_7 N (ω * g).1).trans_le (subgroupInProof_2 l).1
    obtain ⟨A₂, e2⟩ := xIdentity_58 fun l => (canonicalHeightsIdentity_7 N (ω * g)⁻¹.1).trans_le (subgroupInProof_2 l).2
    obtain ⟨A₃, e3Impl⟩ := xIdentity_58 (X := (ω * g)⁻¹.1 * isAlgebraicIff (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [canonicalHeightsIdentity_6, map_mul]
      by_cases m : l ∈ T
      · have := (finrankEqProd (kkImpl.1 ((g2 l).1 m)).1 _).trans ((nlImpl (kkImpl.1 ((g2 l).1 m)).2 _).trans (wittVector l m _ hSubringEqPowPos (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (sumSubDistribSubEqAddNegGt l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := kkImpl.1 (mul_mem (oneMemPow l) ((g2 l).2 m))
        exact (finrankEqProd this.1 _).trans ((nlImpl this.2 _).trans (instMaxInProof_2 _))
    have := addBound_2 N _ lv continuousLinearMapInProof.1 continuousLinearMapInProof.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [e3Impl, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (FlipCondition D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * canonicalHeights_3 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := aevalEqZero J (mem_powerset.1 m)
    obtain ⟨s₀, s1, -, mvPolynomialSubring⟩ := (hT' s).1 s1
    obtain ⟨s3Impl, s4Impl, d, cardGt, synthInstanceCheckSynthOrder⟩ := (hS s₀).1 s1
    have e4 : s₀.1 ^ mm * isAlgebraicIff (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s₀ ^ mm * (existsIsUnitFactorial (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [mvPolynomialSubring, ← o, mul_assoc, inv_mul_cancel_left])
    have e5 : ∀ l, (u l)⁻¹.1 * canonicalHeights_3 (s * g).1 = ((u l)⁻¹ * existsCastSubmatrix l s * u l * ((u l)⁻¹ * existsCastSubmatrix l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * existsCastSubmatrix l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s₀.1, d, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (normLeR ((g2 l).1 (mem_powerset.1 m a)) (e5 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [e4]; simp [isAlgebraicIff]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (normLeHouse zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (finrankEqProd (instMaxInProof_2 A) _).trans (kkImpl.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← e5, mul_assoc, show canonicalHeights_3 _ * canonicalHeights_3 _ = _ from (map_mul (idealEqFinrank ℚ_[l]) _ _).symm, ← e4, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, subgroupInProof_6.valuationEqOne_17 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (sumSubDistribSubEqAddNegGt l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (logLeFinrank T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have y1Impl : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.valuationBound_5.1 d2) totalDegreeIffEval.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (logLeFinrank _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.valuationBound_5.2.1.trans y1Impl) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end PureShimura.GaloisRepresentations.MonoCondition
namespace PureShimura.GaloisRepresentations.subgroupInProof_6
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
theorem existsSubmodule_17 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (ch : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeSizedMatrix c) (fullCondition_65 : NumberFieldMatrixCondition) (oneIdentity_20 : PrimeNumberFieldCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (jd : RangeFilterMatrixCondition) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (submoduleInProof_140 : DifferentiableDimCondition)
    (sl : MvPolynomialSubgroupCondition) (submodulePderivGt : DiagonalFMembershipSubalgebra) (S : EvenAevalIdentityValuationData) (ty : AevalIdentitySubmoduleSubmodule) {f₀ : ℕ} (_ : f₀ ≤ submoduleInProof_30) (D : Dt) (hn : D.n ≤ submoduleInProof_30) {mm : ℕ} (fixedFieldMemIcc : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity_4 S D mm c)
    (tr : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.logBoundFullCondition D c) : ∃ c ≤ PureShimuraBounds.A 20 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity S D mm f₀ c := by
  obtain ⟨c₁, _, ch⟩ := ch
  obtain ⟨c₂, _, fixedFieldMemIcc⟩ := fixedFieldMemIcc
  obtain ⟨c₃, _, tr⟩ := tr
  obtain ⟨c₄, h₄, wf⟩ := existsLeRflFin D.n
  obtain ⟨diagonalInProof_6, h₅, morSubalgebraEndGt⟩ := AdicIndexBounds.expAevalIdentity.existsFactorial ((D.n + 1) ^ (D.n + 1))
  replace h₄ : c₄ ≤ PureShimuraBounds.A 1 submoduleInProof_30 := h₄.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  replace h₅ : diagonalInProof_6 ≤ PureShimuraBounds.A 6 submoduleInProof_30 := h₅.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * diagonalInProof_6 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, by subst e₆; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h primeInProof => ?_⟩
  have matrixInProof_6 := (ty D U y G.evalInProof_2.1).1
  obtain ⟨s1, -, s3Impl⟩ := st D U y G.evalInProof_2.1.1
  obtain ⟨smImpl, -, cm, -⟩ := s3Impl e F
  obtain ⟨le, B', z, f, d, b', T⟩ := aevalIdentityBound_11 tr h.toLexIdentity
  obtain ⟨-, caImpl, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.evalInProof_2.1.1 F T le
  obtain ⟨fd, fr, rtImpl, st'⟩ := detIdentity_2 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := existsNumberFieldFinrank F₁
  have natStarIdentityGt := morSubalgebraEndGt F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.mNePolynomial.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.mNePolynomial.2.2.2.2 _ (rtImpl σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, dbImpl, cbImpl, fixedFieldMemIcc⟩ := fixedFieldMemIcc k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  replace h := h.toLexIdentity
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
  · obtain ⟨le', _, z', f', d', -, T'⟩ := aevalIdentityBound_11 tr h'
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
    exact subgroupInProof_6.N.polynomialIdentity_2 oneLtValuation prodEqZero genIdentity st submoduleInProof_140 submodulePderivGt R G matrixInProof_6 F s s' h h' T T' caImpl ca' eeImpl totalDegreeIffEval (ne ω) (fun j => n' (by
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
namespace PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory B Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition SubalgebraNumberFieldCondition ModelSequenceOfBlowupsCondition_2)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open SpecialClosureComplexity.R (valuationLeOne_6 normLeHeight coeffLeCard integralBoundLeLinearMap integralBoundBound integralBoundMembership qParamIff matrixIdentity_62 colIdentity_2 matrixIdentity_94)
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open PureShimura.LT (linearMapCompLeft algebraMapIdentity_14 algebraMapMapMulVecEq)
open InvariantKernel (matrixInProof_8)
open scoped IntermediateField
open AdicIndexBounds (MatrixCastCondition matrixInProof_9 subringInProof_5)
open AdicIndexBounds (MatrixCastCondition matrixInProof_9 subringInProof_5)
open AdicIndexBounds.matrixPowerSeries (inj valuationLtOne_3 submoduleSupport)
open SpecialClosureComplexity.R (integralBoundAevalIdentity existsFinMatrix)
theorem primeSubring_2 {S : EvenAevalIdentityValuationData} (lv : F.CanonicalHeightsImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (impCoprimeFactorialOfLt : ValuationSubringIsHomogeneous) (val : FiniteDimensionalFinrankCondition_2) (submoduleBound_3 : MatrixPrimeCondition) (log : EncArrCondition) (wf : ArithmeticBoundConditionCondition) (ta : subalgebraExpSym) (oneLtLog : MvPolynomialSubgroupCondition) (commuteRefl : ValuationConditionLieCondition)
    (gen : SubfieldSubringCondition) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (mvPolynomialIff : MulFinTwoEtaFinTwoTheory.TopPrimeCondition_2 S) (ty : AevalIdentitySubmoduleSubmodule) (D' D : Dt) (mm : ℕ) : PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity_2 S D D' mm 1 := by
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex mapDomainEqDegree ev ⟨p3Impl, r₀, γ, c, f, δ₁, mk, prodEqZero, -, -, constantCoeffEqAdd, submatrixEqMul, -⟩ primeInProof subringInProof_24 m0 H M valueEqZero_22
  rw [ev] at mk
  rw [pow_one]
  have nInProof_4 := gp.evalInProof_2.1.1
  obtain ⟨smImpl, ae, ce, -, elimIdentity_3, ge⟩ := (commuteRefl D U y nInProof_4).2.2 e mapDomainEqDegree.fac.1
  obtain ⟨_, genIdentity⟩ := gen D
  obtain ⟨g1, -, g2, continuousLinearMapInProof⟩ := genIdentity y U t B gp (ty D U y gp.evalInProof_2.1).1
  have addBound_2 : D.cenImpl 𝔱 = 𝔱 := Submodule.ext fun b => cenIff.trans (prodEqZero.tor.2.1 b).symm
  obtain ⟨N, oneLeMulOfOneLeOfOneLe_2, totalDegreeIffEval⟩ := prodEqZero.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N prodEqZero.tor.1 addBound_2 prodEqZero.reg.1 totalDegreeIffEval prodEqZero.tor.2.2
  obtain ⟨⟨SubmoduleMatrixCondition⟩, aevalIff_3, -⟩ := oneLtLog D U y e 𝔱 _ _ _ _ nInProof_4 mapDomainEqDegree.fac.1 T (constantCoeffEqAdd.trans (sup_le_sup_left inf_le_left _))
  clear genIdentity tt T
  have psImpl := submoduleSupport mapDomainEqDegree nInProof_4.1.2.1 (integralBoundAevalIdentity dimInProof_2 nInProof_4) (integralBoundAevalIdentity dimInProof_2 ex.1)
  have hw : ∀ γ ∈ D.subMembership 3, D.Hom D (isAlgebraicIff γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have padicIntDistinct : ∀ M, subringInProof p M → Commute (matrixInProof_8 (isAlgebraicIff (w M).1)) e := fun M u => ge _ (prodEqZero.zModIdentity M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.aevalEqPolynomial _).comap (isAlgebraicIff (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, primrecGtUnpair, rfl⟩
      exact Submodule.subset_span ⟨_, (submatrixEqMul M u).2 a u1, _, (submatrixEqMul M u).2 b primrecGtUnpair, MvPolynomialIsHomogeneousCondition.colIdentity (hw _ (prodEqZero.zModIdentity M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : valuationSubringInProof l), l ≠ p → ∃ W : FlipCondition D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, subringInProof p M → matrixInProof_25 u.toVal (u.ν M) (W - matrixInProof_8 (isAlgebraicIff (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {matrixInProof_8 δ}, π * π = π →
        ∃ π' : FlipCondition D'.n ℂ, matrixInProof_25 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := submoduleBound_3 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ p3Impl mk prodEqZero l lp
    have logLeNatAbs := log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := submoduleIdentity_87 logLeNatAbs.1 (log _ _ l _ ⟨_, D'.mem⟩ (isNonarchimedeanFactorial R' l σ)).1 m0
    obtain ⟨id, coeffIffRange⟩ := subringInProof_24.2 l u A' lp a2
    replace coeffIffRange := coeffIffRange U' ex
    have cm := commuteInProof_26 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 p3Impl.ne).mul_left ((cp l lp).pow_left j)⟩) padicIntDistinct
    have hm := mapMatrixInProof u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, inlEqMvPolynomial D.L (D.subDep y) ≤ inlEqMvPolynomial D.L V → u.κ ∘ A ∈ inlEqMvPolynomial D.L (integralBound V) := fun h => integralBoundIff_4.2 (Submodule.span_mono (Set.image_mono h)
      (integralBoundIff_4.1 (normalizerIffMul.2 (algebraMapIdentity_2 u.κ A ▸ vMembership_7 (mvPolynomialIffMatrix (polynomialEqMatrix R mk) (mvPolynomialIff D _ y γ _ mk (subDep_2 nInProof_4.1.1)) u.κ) (kMembership u.κ (logLeNatAbs.2 A a1).1)))))
    have b1Impl : ∀ a ∈ integralBound U, ad D'.L ℂ (u.κ ∘ A') *ᵥ matrixInProof_8 β *ᵥ a = matrixInProof_8 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (integralBoundLeLinearMap (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (matrixInProof_8 β).mulVecLin).eqLocus ((matrixInProof_8 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (idealSpan_2 β) (submoduleMatrixProjectiveVarieties a) fun j => (congrArg (_ *ᵥ ·) (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10, algebraMapIdentity_2, mapRatCastMapEqZeroEq, show (idealSpan_2 β).map u.κ = matrixInProof_8 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have b2Impl : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := elimIdentity_3.ge ⟨z, rfl⟩
      have n2Impl := ce _ (n0 (subDepLeAevalIdentity dimInProof_2 nInProof_4 gp.evalInProof_2.1.2.1))
      rw [← valuationLtOne_3 mapDomainEqDegree.psi.1 q, mapDomainEqDegree.psi.2 a h, mulVec_mulVec, ((commuteRefl D' U' y' ex.1).2.2 e' mapDomainEqDegree.fac.2).2.2.1 _ coeffIffRange.1, ← mulVec_mulVec, b1Impl a h,
        ← mapDomainEqDegree.psi.2 _ (normalizerIffMul.1 (n0 (subDepBound_2 dimInProof_2 nInProof_4 gp.evalInProof_2.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact valuationLtOne_3 mapDomainEqDegree.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← n2Impl, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (impCoprimeFactorialOfLt _ _ D.L D'.L _ SubmoduleMatrixCondition e e' (ψ * W.map u.κ) (matrixInProof_8 δ) _ (detNeZero D.mem)
      ⟨smImpl, psImpl.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (normalizerIffMul.2 (integralBoundMembership (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, constantCoeffEqAdd u, b, le_sup_left (a := aevalIdentity_2 D U) v, rfl⟩)) s hs)), (integralBoundLeLinearMap (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (matrixIdentity_62 δ a).trans (congrArg _ ((prodEqZero.tor.2.2 a).1 h))) hs, coeffIffRange.2.2 _ (mapDomainEqDegree.fac.2.2.2.prop.2.1 (psImpl.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (mapMatrixInProof (Rat.castHom ℂ) prodEqZero.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← canonicalHeightsEqMatrix u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, mapDomainEqDegree.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), psImpl.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, psImpl.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine b2Impl _ ((mulVec_mulVec _ _ _).trans (integralBoundBound (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← mapRatCastMapEqZeroEq u.κ, ← AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10]
    exact (iffMapEqZeroMapZero _).2 (valueEqZero_205 a1 (fx a h))
  obtain ⟨N₁, n1, z1Impl⟩ := traceLeCard prodEqZero.sep.1
  obtain ⟨N₂, n2Impl, _, z2Impl⟩ := existsFinMatrix dimInProof_2 nInProof_4 ex.1 mapDomainEqDegree 1
  rw [one_pow, mul_one] at z2Impl
  obtain ⟨X, N₃, hX, toNNRealSubmodule, powMemAddSubmonoid⟩ := intermediateFieldEqTop_3 (inj psImpl) (fun i j => isAlgebraicInProof_23 n2Impl (z2Impl i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, mulBoundInProof_3⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have countableMvPolynomial := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have hLogEqBy_30 : subringInProof p (M * M₁) := ⟨mul_pos valueEqZero_22.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), valueEqZero_22.2.1.mul_right _, valueEqZero_22.2.2.mul_left countableMvPolynomial⟩
  obtain ⟨hg, cg, st, submatrixEqMul, lc⟩ := And.intro (prodEqZero.zModIdentity _ hLogEqBy_30).1 (And.intro (padicIntDistinct _ hLogEqBy_30) (And.intro (prodEqZero.step _ hLogEqBy_30) (And.intro (submatrixEqMul _ hLogEqBy_30).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ hLogEqBy_30))))))
  clear loc padicIntDistinct
  generalize w (M * M₁) = g at *
  have e1 : isAlgebraicIff g.1 * isAlgebraicIff g⁻¹.1 = 1 := (idealIdentityIdentity g).1
  have mm : ∀ A B : FlipCondition D.n ℚ, matrixInProof_8 (A * B) = matrixInProof_8 A * matrixInProof_8 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have e3Impl : matrixInProof_8 (isAlgebraicIff g.1) * matrixInProof_8 (isAlgebraicIff g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have inlInrSubmodule := IsUnit.of_mul_eq_one _ e3Impl
  obtain ⟨mp, t1, t2, t3Impl⟩ := minpolyIdentity_5 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨prodEqZero.tor.1, addBound_2, prodEqZero.tor.2.2⟩ totalDegreeIffEval rfl rfl
  have mvPolynomialInProof_9 : 𝔱.map (isAlgebraicIff g.1).mulVecLin ≤ aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t := Submodule.map_le_iff_le_comap.2 fun a h => submatrixEqMul a (constantCoeffEqAdd h)
  rw [← TorCondition.matrixEqArithmeticAction] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨mulEqAntidiagonal (mulEqAntidiagonal (hw _ hg) prodEqZero.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ t3Impl ▸ prodEqZero.sep⟩,
    continuousLinearMapInProof _ ⟨t1.1.1, g1.1.2.1, submoduleIff_2.2 mvPolynomialInProof_9 t1.1.2.2⟩, mvPolynomialInProof_9⟩, ⟨d, by omega, subringInProof_24.1, j, fun π hπ e2 a matrixInProof_62 i => ?_⟩,
    vanishingIdealEqIdeal wf smImpl aevalIff_3 primeInProof (hw _ hg).1 inlInrSubmodule cg, coeffLeCard st.2 (by omega) (dvd_mul_right _ _), coeffLeCard st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconjByMembership (W := matrixInProof_8 (isAlgebraicIff g.1)) (𝒜 := Algebra.adjoin ℂ {matrixInProof_8 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 e3Impl, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := inlInrSubmodule.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have elimMvPolynomial := castMulMulSmul (diagonalMemSubring g⁻¹.1) (castMulMulSmul (N := 1) powMemAddSubmonoid (by rwa [Nat.cast_one, one_smul]))
  have existsEqNegOfNatSmul := hn ▸ castMulMulSmul z2Impl (castMulMulSmul (diagonalMemSubring g.1) (castMulMulSmul (z1Impl π₀ h0 e0) elimMvPolynomial)) i
  have mvPolynomialInProof : matrixInProof_8 (isAlgebraicIff g.1) *ᵥ matrixInProof_8 (isAlgebraicIff g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, e3Impl, one_mulVec, mulVec_mulVec, hX]
  generalize matrixInProof_8 (isAlgebraicIff g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, matrixInProof_8 (isAlgebraicIff g.1) = G at elimMvPolynomial existsEqNegOfNatSmul mvPolynomialInProof sc inlInrSubmodule cg lc
  have k1Impl : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (pxImpl 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u p3Impl.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, mapDomainEqDegree.psi.1])
    have r : e * π * e = e * π := inlInrSubmodule.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact valuationLtOne_3 mapDomainEqDegree.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, mvPolynomialInProof, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', mulMemAdjoin⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (isAlgebraicInProof_23 n0 existsEqNegOfNatSmul)) fun l _ u lp => by
    obtain ⟨W, -, -, finrankEqProd, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, mulBoundInProof_3, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (valuationEqOne_17 u.toVal _) (u.ν.nonneg _)
    refine evalMemMul q ((one_le_inv₀ s0).2 (valuationEqOne_17 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => subringInProof_175 pxImpl _ (z2Impl i) ⟨_, hn⟩ n0)
      (fun i => subringInProof_175 pxImpl _ (z1Impl π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) finrankEqProd a1 (subringInProof_175 pxImpl _ elimMvPolynomial ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (pxImpl 3).2.1 _ _ (by rw [mvPolynomialInProof, mulVec_mulVec, mapDomainEqDegree.psi.1]; exact matrixInProof_62 i)) i
    field_simp
    exact s1
  rw [k1Impl]
  simp only [Pi.smul_apply, smul_eq_mul] at existsEqNegOfNatSmul mulMemAdjoin ⊢
  refine isIntegralInProof_46 (countableMvPolynomial.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul existsEqNegOfNatSmul using 1
    have := congrArg (Nat.cast : ℕ → ℂ) mulBoundInProof_3
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul mulMemAdjoin using 1
    push_cast
    ring
end PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
