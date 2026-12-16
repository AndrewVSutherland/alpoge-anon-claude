import P.SpecialClosureComplexity.AdicGaloisRepresentations.MulEqZero
import P.SpecialClosureComplexity.AdicGaloisRepresentations.BrBt

set_option autoImplicit false
set_option linter.all false
noncomputable section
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
theorem existsSubmodule_65 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (inrEqPow : ValuationPrimesAevalIdentity) (coeffIffRange : PrimeCanonicalHeightsCondition) (log : EncArrCondition) (fullCondition_65 : NumberFieldMatrixCondition) (commuteRefl : ValuationConditionLieCondition) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (ty : AevalIdentitySubmoduleSubmodule) {D U₀}
    (gen : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtLogBound D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ submoduleInProof_30) (r2 : 2 < r₀) (factorialBound : ∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y)
    (prodEqZero : ∃ c, ∃ c' ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.SubringSubalgebraCondition_8 S D r₀ c c') : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtLogBound_2 S D U₀ c r₀ := by
  obtain ⟨c, c', _, -, prodEqZero⟩ := prodEqZero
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
theorem subalgebraBound_8 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (fullCondition_65 : NumberFieldMatrixCondition) {D : Dt} (memSupportIffCoeffSum : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D c) {ζ : ℂ} (az : PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, ∀ {y k η}, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
    ∃ (k₀ : snocLast) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).subalgebraInProof k₀ y ∧ (S.C D).DerivationMvPolynomialCondition k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ ValuationSubringIdealCondition r (matrixInProof_61 k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, _, h⟩ := memSupportIffCoeffSum
  obtain ⟨a, -, r, tendstoGtAtTop, u, mulMemToSubmodule⟩ := PureShimuraBounds.ValInvImpTheory.isAlgebraicLeFullCondition az fullCondition_65
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  refine ⟨c + 2 * (submoduleInProof_30 * (submoduleInProof_30 * (submoduleInProof_30 * (submoduleInProof_30 + 1)) + submoduleInProof_30)) + 1, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    valuationLeOne_6 i' le_sup_left inferInstance, normLeHeight o' le_sup_left le_rfl, mul_pos d0 tendstoGtAtTop, matrixInProof_650 (fullCondition_65 k₀).2 u,
    logLePow_5 (x2Impl k o.1) d0 tendstoGtAtTop (by rwa [Nat.cast_natAbs, Int.cast_abs]) (mulMemToSubmodule.trans (powBoundInProof_41 (x2Impl k o.1) _))⟩
theorem existsSubmoduleSubalgebra_2 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (fullCondition_65 : NumberFieldMatrixCondition) (mk : SubalgebraPrimeCondition_3) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) {D U₀ D' factInProof_3} (memSupportIffCoeffSum : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D c)
    (mf' : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D' c) (polynomialIdentityLog : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_2 S D D' c) (factorialBoundFactorial_2 : ∃ N ≤ submoduleInProof_30, ∃ ζ, PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ ∧ ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D U₀ c N ζ)
    (hSubmoduleBound_6 : ∃ N ≤ submoduleInProof_30, ∃ ζ, PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ ∧ ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D' factInProof_3 c N ζ) {a : ℕ} (_ : a ≤ PureShimuraBounds.A 3 submoduleInProof_30) {n₀ : ℕ} (_ : n₀ ≤ submoduleInProof_30) (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c ≤ PureShimuraBounds.A 40 submoduleInProof_30, ∀ y ∈ submoduleInProof_2 U₀, ∀ y' ∈ submoduleInProof_2 factInProof_3, ∀ k η (k₁ : snocLast) (r₁ : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
    (S.C D').subalgebraInProof k y' → (S.C D').DerivationMvPolynomialCondition k y' η → FiniteDimensional ℚ k₁ → ValuationSubringIdealCondition r₁ (matrixInProof_61 k₁) →
    ∃ (k' : snocLast) (R : PrimeMatrixLimTopData (S.C D) k' y) (R' : PrimeMatrixLimTopData (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).subalgebraInProof k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ToMonoidHomUnderTheory.affineHeightIdeal v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.addSubgroupLam N σ τ ∧
        R.SmoothSmoothBijContDiffOnData σ p d ∧ R'.SmoothSmoothBijContDiffOnData σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨N₁, _, ζ, z₁, c₁, _, n1, az, h₁⟩ := factorialBoundFactorial_2
  obtain ⟨N₂, _, ζ', z₂, c₂, _, n2Impl, hMemUnionLeftIdentity_3, h₂⟩ := hSubmoduleBound_6
  obtain ⟨b₁, _, g₁⟩ := subalgebraBound_8 factorialBoundIdentity fullCondition_65 memSupportIffCoeffSum z₁
  obtain ⟨b₂, _, g₂⟩ := subalgebraBound_8 factorialBoundIdentity fullCondition_65 mf' z₂
  obtain ⟨c, _, h⟩ := polynomialIdentityLog
  obtain ⟨w⟩ := (pxImpl 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional hMemUnionLeftIdentity_3.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  have := (IntermediateField.finrank_sup_le _ _).trans (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 0) factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.isAlgebraicLeFullCondition z₁ fullCondition_65).2.1 (PureShimuraBounds.ValInvImpTheory.isAlgebraicLeFullCondition z₂ fullCondition_65).2.1)
  constructor
  constructor
  swap
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, unitsEqMul, prodEvalIdentity⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', hZeroLtOneDistinct, hMulEqMulIdentity, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := valuationLeOne_6 j m inferInstance
  replace j' := valuationLeOne_6 j' m' inferInstance
  replace q := normLeHeight q m le_rfl
  replace q' := normLeHeight q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, tendstoGtAtTop, colIdentity, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', submoduleSubsetSpan, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g inlInr_2 r1 natDegreeBound x fkImpl bN mulMemToSubmodule => ?_⟩
  obtain ⟨p, v, σ, cp, e, valuationIdentity_7, evalEqSuccAbove, tp', cn, hContinuousIdIdentity, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (finiteDimensionalMatrix (matrixInProof_650 (matrixInProof_650 unitsEqMul hMulEqMulIdentity) u) ((mul_dvd_mul_left _ natDegreeBound).mul_right _))
    (monotoneLe_2 ((dvd_mul_right _ _).mul_right _) g.1) (monotoneLe_2 ((dvd_mul_right _ _).mul_right _) g.2)
  have G := subAddSubCancelMatrix (distBoundLeCard cn (dvd_mul_left _ _)) g.1
  have G' := subAddSubCancelMatrix (distBoundLeCard hContinuousIdIdentity (dvd_mul_left _ _)) g.2
  obtain ⟨d, valuationLePow, subringInProof_24⟩ := n p v σ _ cp e (fun a => valuationIdentity_7 ((a.mul_right _).mul_left _)) (distBoundLeCard G ((dvd_mul_right _ _).mul_left _)) evalEqSuccAbove
  obtain ⟨d', sumGtNorm, hValuationIdentityMulLeft⟩ := n' p v σ _ cp e (fun a => valuationIdentity_7 ((a.mul_left _).mul_left _)) (distBoundLeCard G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => valuationIdentity_7 ((a.mul_left _).mul_right _), distBoundLeCard cn (dvd_mul_right _ _), subringInProof_24, hValuationIdentityMulLeft, ?_⟩
  have hValuePos_3 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hMap_6 := (x2Impl k hValuePos_3).trans x
  have e1 := addLePow_6 hMap_6 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (powAddMulLeMul hMap_6 fkImpl (powBoundInProof_41 hMap_6 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (powAddMulLeMul hMap_6 (valuationEqOne_3 (a := finrank ℚ k) (by linarith)) (valuationEqOne_3 (a := η) (by linarith)))
  have e2 := addLePow_6 hMap_6 e1 (valuationEqOne_3 hMap_6)
  have e3Impl := bp.trans (powMulPowLePowLeft (addLePow_6 hMap_6 (addLePow_6 hMap_6 (addLePow_6 hMap_6 e1 ((Nat.cast_mul _ _).trans_le (powAddMulLeMul hMap_6 (valuationEqOne_3 bN) (powBoundInProof_41 hMap_6 _)))) (logLePow_5 hMap_6 (by positivity)
    (by positivity) (logLePow_5 hMap_6 (by positivity) r1 (logLePow_5 hMap_6 t0 hZeroLtOneDistinct (prodEvalIdentity.trans (powMulPowLePowLeft (valuationEqOne_3 x) _)) (bt'.trans (powMulPowLePowLeft (valuationEqOne_3 x) _))) mulMemToSubmodule)
      (logLePow_5 hMap_6 tendstoGtAtTop submoduleSubsetSpan (colIdentity.trans (powMulPowLePowLeft e2 _)) (br'.trans (powMulPowLePowLeft e2 _))))) (valuationEqOne_3 hMap_6)) c)
  exact addLePow_6 hMap_6 e3Impl (addLePow_6 hMap_6 (le_trans (by exact_mod_cast valuationLePow) (powMulPowLePowLeft e3Impl c₁)) (le_trans (by exact_mod_cast sumGtNorm) (powMulPowLePowLeft e3Impl c₂)))
  exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
theorem coefficientNormInProof_20 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (fullCondition_65 : NumberFieldMatrixCondition) (mk : SubalgebraPrimeCondition_3) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (commuteRefl : ValuationConditionLieCondition) (log : EncArrCondition) (addBound_3 : F.LieSubmoduleCondition) (ty : AevalIdentitySubmoduleSubmodule) {D U₀}
    (memSupportIffCoeffSum : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D c) (polynomialIdentityLog : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_2 S D D c) (factorialBoundFactorial_2 : ∃ N ≤ submoduleInProof_30, ∃ ζ, PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ ∧ ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D U₀ c N ζ)
    (continuousLinearMapProj : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.mulIdentity_169 D c) : ∃ c ≤ PureShimuraBounds.A 60 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.IntermediateFieldAdjoinCondition_10 S D U₀ c := by
  obtain ⟨N₀, -, -, c, _, h⟩ := existsSubmoduleSubalgebra_2 factorialBoundIdentity fullCondition_65 mk pxImpl memSupportIffCoeffSum memSupportIffCoeffSum polynomialIdentityLog factorialBoundFactorial_2 factorialBoundFactorial_2 (a := 1) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) (le_trans (by decide) factorialBoundIdentity) one_pos
  obtain ⟨b, _, b0Impl, pj⟩ := continuousLinearMapProj
  constructor
  constructor
  swap
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => matrixIff_2.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have hValuePos_3 := o.1
  have x := x2Impl k hValuePos_3
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, subringInProof_24, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (valuationEqOne_3 (by linarith))
    (by push_cast; linarith) (logLePow_17 x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, valuationIdentity_7, -, hValuationIdentityMulLeft, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (valuationEqOne_3 (by linarith)) (by push_cast; linarith) (valuationEqOne_3 ((Real.log_le_self p0).trans (by linarith)))
  have t := (commuteRefl D U y e.1).1
  obtain ⟨⟨N, totalDegreeIffEval⟩, dp, -⟩ := addBound_3 D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 totalDegreeIffEval
  have inlInr_2 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 totalDegreeIffEval.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.SmoothSmoothBijContDiffOnData σ p d → l ≠ p → matrixInProof_25 (subIffIdeal l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • isAlgebraicIff P).map (Rat.castHom _)) := fun {p d} d' σ l _ subringInProof_24 a i j => by
    obtain ⟨w⟩ := (pxImpl l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((subringInProof_24.2 l w A a hA).2 U e) (subringInProof_24.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (matrixIff_3 (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • isAlgebraicIff P) N inlInr_2 fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l hValuationIdentityMulLeft fun a' => valuationIdentity_7 (a' ▸ a ▸ dvd_rfl)
    · exact key d' l subringInProof_24 a
  have := subringInProof_24.1
  have := hValuationIdentityMulLeft.1
  refine ⟨b * d ^ 2 * d' ^ 2, denDvdQ (by positivity) (_ / N) (div_mul_cancel₀ _ inlInr_2) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ inlInr_2, TorCondition.castInProof, TorCondition.castInProof, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact powAddMulLeMul x (powAddMulLeMul x (powBoundInProof_41 x b) (powMulPowLePowLeft ((u ..).2.trans bp) 2)) (powMulPowLePowLeft (((u ..).2.trans bp').trans (powMulPowLePowLeft (addLePow_6 x (valuationEqOne_3 le_rfl) ((u ..).1.trans bp)) c)) 2)
  exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
theorem existsSubmoduleSubalgebra_4 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (fullCondition_65 : NumberFieldMatrixCondition) (mk : SubalgebraPrimeCondition_3) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (uniformBoundsArtinLSeries : ArtinLSeriesImpl S) {D U₀ D' factInProof_3} (memSupportIffCoeffSum : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D c)
    (mf' : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D' c) (polynomialIdentityLog : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_2 S D D' c) (factorialBoundFactorial_2 : ∃ N ≤ submoduleInProof_30, ∃ ζ, PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ ∧ ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D U₀ c N ζ)
    (hSubmoduleBound_6 : ∃ N ≤ submoduleInProof_30, ∃ ζ, PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ ∧ ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D' factInProof_3 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ submoduleInProof_30)
    (factorialBoundCut : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtLogBound_2 S D U₀ c n₀) (valuationBound_5 : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.fullCondition_6 S D f c) (out : PureShimuraBounds.ValInvImpTheory.factInProof S D D' 1) : ∃ c ≤ PureShimuraBounds.A 70 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.subalgebraInProof_45 S D D' U₀ factInProof_3 f c := by
  obtain ⟨a, _, n0, prodEqZero⟩ := factorialBoundCut
  obtain ⟨N₀, inlInr_2, natDegreeBound, c, _, h⟩ := existsSubmoduleSubalgebra_2 factorialBoundIdentity fullCondition_65 mk pxImpl memSupportIffCoeffSum mf' polynomialIdentityLog factorialBoundFactorial_2 hSubmoduleBound_6 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) ‹_› n0
  obtain ⟨_, st⟩ := uniformBoundsArtinLSeries D
  obtain ⟨b, _, supportEqUpdate⟩ := valuationBound_5
  obtain ⟨o, _, addBoundMinpolyIdentity⟩ : ∃ o ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.factInProof S D D' o := ⟨1, le_trans (by decide) factorialBoundIdentity, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ PureShimuraBounds.A 46 submoduleInProof_30 := hg.trans_le (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨e₀, _, de⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 60) (E.existsSubmodulePrime (PureShimuraBounds.ValInvImpTheory.factorialBound (j := 51) factorialBoundIdentity) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ mapDomainEqDegree lo F _ r submoduleZMod_2 tendstoGtAtTop
  obtain ⟨r₁, k₁, r1, colIdentity, f1, fkImpl, u, pl⟩ := prodEqZero y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, subringInProof_24⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have hValuePos_3 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have l2Impl : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have hMap_6 : 2 ≤ Y := by linarith
  have specialisesElim : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, MvPolynomialSubringCondition R U t e F N τ → ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ SubAevalIdentityCondition (S.C D) y U t v E x w 𝔱 δ₀ ∧ BaseBaseInjAckData D.L e (etaleLam e 𝔱) F ∧ R'.SmoothSmoothBijContDiffOnData σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := valuationEqOne_3 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, valuationIdentity_7, cn, n1, n2Impl, bp⟩ := subringInProof_24 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos tendstoGtAtTop cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast fkImpl) (powAddMulLeMul Z (powBoundInProof_41 Z a) (valuationEqOne_3 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (logLePow_5 Z r1 (mul_pos tendstoGtAtTop cl.1) (colIdentity.trans (powMulPowLePowLeft X a))
          (logLePow_5 Z tendstoGtAtTop cl.1 (valuationEqOne_3 (by linarith)) (valuationEqOne_3 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, mulIdentity_5, cardFactorial_2⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) valuationIdentity_7) (monotoneLe_2 natDegreeBound G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => valuationIdentity_7 ((a.mul_right _).mul_left _), mulIdentity_5,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => valuationIdentity_7 ((a.mul_left _).mul_left _)) cn mulIdentity_5, n2Impl, le_trans (by linarith)
        (hg ▸ addLePow_6 Z bp (cardFactorial_2.trans (powMulPowLePowLeft (addLePow_6 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, MvPolynomialSubringCondition R U t e F N τ) Y hMap_6 (st k' y R U t B j gp e F _ mapDomainEqDegree.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (indexDistinct R inlInr_2).1 (indexDistinct R' inlInr_2).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, mulIdentity_5, primeInProof, -, bp⟩ := specialisesElim N τ m cl
    obtain ⟨N', hContinuousEqContinuousOfFinite, bN⟩ := supportEqUpdate k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ mapDomainEqDegree.fac.1 submoduleZMod_2 ev mulIdentity_5 primeInProof
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have expLeNorm := Real.log_natCast_nonneg N
    have logLeMul := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have addBound_3 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have addLePow_2 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, hContinuousEqContinuousOfFinite⟩, bN.trans (powMulPowLePowLeft (le_trans (by linarith) (addLePow_6 Z (valuationEqOne_3 le_rfl)
      (addLePow_2.trans (powAddMulLeMul Z (powBoundInProof_41 Z g) (valuationEqOne_3 addBound_3) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, valuationIdentity_7, mulIdentity_5, primeInProof, n2Impl, bp⟩ := specialisesElim N τ m cl
  have := i.2.1
  have := existsNumberFieldFinrank k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((fullCondition_65 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (powMulPowLePowLeft (addLePow_6 hMap_6 (valuationEqOne_3 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, valuationIdentity_7, ?_, addBoundMinpolyIdentity k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex mapDomainEqDegree ev mulIdentity_5 primeInProof n2Impl m0
    fun l _ z => ?_⟩
  · push_cast
    exact addLePow_6 hMap_6 ((le_add_of_nonneg_right (by positivity)).trans bp) (powMulPowLePowLeft ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact idealSpanIdentity_13 (polynomialEqMatrix R a) (polynomialEqMatrix R' a') (lo _ γ γ' (matrixIff_2.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
end PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
