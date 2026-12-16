module

public import P.ResidueBoxFamilies.GaloisShiftParameters.QuantitativeLogCondition
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleExpIdentityCondition
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.LoBlock
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure QuantitativeNeZeroStartScData (β₀ A a : ℝ) (c : ℕ) (B : ℝ) where
  x : ℝ
  η : ℝ
  K : ℕ
  w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L
  sc : UltrafilterTendstoAtTopRepData
  h : ℝ
  q : ℕ
  neZeroInProof : NeZero q
  N : ℕ
  I : ℕ
  detEqFromCols : Fin N → Fin I
  start : Fin N → ℕ
  num : Fin N → ℕ
  ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  D : ℝ
  J : ∀ ν : Fin N, w.MulSemiringActionCarrier sc ((fun _ => q) ν) fun τ' =>
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 K (start ν) (ψ ν τ'))) h η
  hPowBound_8 : x ^ (-a) ≤ η
  hLe_3 : η ≤ 1 / 50
  valuationIdentityIdentity_5 : (K : ℝ) * η = Real.log x
  isDedekindDomainNeIsIntegral : IndepConditionNumberFieldIsGalois w c B x sc h
  hPowLeLog : x ^ 2 ≤ Real.log q
  logBound_14 : Real.log q ≤ 2 * x ^ 2
  expBound_3 : (N : ℝ) ≤ x ^ a
  bMembership_3 : (I : ℝ) ≤ x ^ a
  hUnivLeX : ∀ b, ((Finset.univ.filter fun ν => detEqFromCols ν = b).card : ℝ) ≤ x
  hNumBound : ∀ ν τ j, ψ ν τ j ≤ num ν
  num_le : ∀ ν, (num ν : ℝ) ≤ x
  ψ_zero : ∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0
  powBoundInProof_61 : ∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x
  matrixInProof_15 : ∀ ν ν', ν ≠ ν' → detEqFromCols ν = detEqFromCols ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
    (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η
  hNeZeroGt : @SubmoduleExpIdentityCondition_2 L _ _ _ w (Fin N) _ _ sc (fun _ => q) (fun _ => neZeroInProof) _ J (x ^ a) D (x ^ (-A))


def QuantitativeNeZeroCondition (c₁ c : ℕ) : Prop :=
  ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.AlgebraMapCondition_4 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def NeZeroExpCondition (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (c₁ c : ℕ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.AlgebraMapCondition_4 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

theorem existsSc_2 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) (c₁ : ℕ) : ∃ c, QuantitativeNeZeroCondition L c₁ c := hH c₁

variable {L}

structure QuantitativeMatrixToExtScData (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (B : ℝ) (matrixInProof_11 : ℕ) (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (Z : ℝ)
    (cp : ExtSpecSubgroupEquivToExtData w.toExt) (p : valuationSubringInProof L) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) where
  mBound : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  frameInProof : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (frameInProof • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : TendstoFinsetSumCondition
  logBound : w.RpowNonnegCondition matrixInProof_11 sc g
  hMulLeB : g.β * sc.T ≤ B
  monotoneLe_2 : (g.K : ℝ) ≤ Z
  expBound_4 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  intermediateFieldAlgebraicClosure : ℕ
  hLe_11 : 2 ≤ N₁
  hOneBound_2 : 1 ≤ m₁
  hLe_27 : m₁ ≤ intermediateFieldAlgebraicClosure
  hMulBound_4 : (N₁ : ℝ) * g.η ≤ 1 / 50
  cellInProof : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  valuationIdentityIdentity_5 : g.K = N₁ * intermediateFieldAlgebraicClosure
  υ : ℕ
  hPowBound_9 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  hPowBound_21 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  γ : ℝ
  hValuePos_13 : 0 < γ
  indep : Indep S (neZeroSubmodule ℛ g) (g.β * Z).toNNReal sc.T γ

def QuantitativeMatrixToExtScData.localResolutionData_8 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {B : ℝ} {matrixInProof_11 : ℕ} {ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B} {Z : ℝ}
    (hZBound : 100 ≤ Z) (algebraMapLeS : w.algebraMapInProof ^ 10 ≤ Z) (hZLeSc : Z ≤ sc.n) (hLogLeSqrt_2 : Real.log sc.lo ≤ Real.sqrt Z)
    (hLogLeSqrt : Real.log sc.Y ≤ Real.sqrt Z) {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L} {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p}
    (E : QuantitativeMatrixToExtScData w sc B matrixInProof_11 ℛ Z cp p S) : LocalResolutionData L where
  w := w
  sc := sc
  B := B
  matrixInProof_11 := matrixInProof_11
  ℛ := ℛ
  Z := Z
  hZBound := hZBound
  algebraMapLeS := algebraMapLeS
  hZLeSc := hZLeSc
  hLogLeSqrt_2 := hLogLeSqrt_2
  hLogLeSqrt := hLogLeSqrt
  p := p
  mBound := E.mBound
  pow_le := E.pow_le
  frameInProof := E.frameInProof
  frob := E.frob
  g := E.g
  logBound := E.logBound
  hMulLeB := E.hMulLeB
  monotoneLe_2 := E.monotoneLe_2
  expBound_4 := E.expBound_4
  N₁ := E.N₁
  m₁ := E.m₁
  intermediateFieldAlgebraicClosure := E.intermediateFieldAlgebraicClosure
  hLe_11 := E.hLe_11
  hOneBound_2 := E.hOneBound_2
  hLe_27 := E.hLe_27
  hMulBound_4 := E.hMulBound_4
  cellInProof := E.cellInProof
  valuationIdentityIdentity_5 := E.valuationIdentityIdentity_5
  υ := E.υ
  hPowBound_9 := E.hPowBound_9
  hPowBound_21 := E.hPowBound_21
  cp := cp
  S := S
  γ := E.γ
  hValuePos_13 := E.hValuePos_13
  indep := E.indep


structure SubalgebraGamPrimitiveElementData {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ) where
  I_pos : 1 ≤ subalgebraInProof.I
  rBound_4 : 12 ≤ A
  hANonneg : 0 ≤ a
  hValuePos_23 : 0 < β₀
  hLogBound_23 : β₀ ≤ 1 / 10
  hQBound : Q ≤ K₀
  logLeFinrank_3 : |NumberField.discr L| ≤ K₀
  hNumberFieldDivisibility : ¬ (Q : ℤ) ∣ NumberField.discr L
  expIdentityBound : NeZeroExpCondition L subalgebraInProof.w 20 cH
  hOneLeCH : 1 ≤ cH
  hCHLeC : cH ≤ c
  hSubalgebraBound_7 : (subalgebraInProof.x ^ (a + 12)) ^ (cH + 1) ≤ subalgebraInProof.sc.T
  primeInProof_3 : Q.Prime
  hQBound_2 : 5 ≤ Q
  M₀ : ℕ
  hValuePos_9 : 0 < M₀
  hSubalgebraBound_8 : subalgebraInProof.η * subalgebraInProof.x ^ (-7 : ℝ) ≤ subalgebraInProof.η / M₀
  hSubalgebraBound_4 : subalgebraInProof.η / M₀ ≤ subalgebraInProof.η * subalgebraInProof.x ^ (-6 : ℝ)
  q₀ : ℕ
  primeInProof_2 : q₀.Prime
  hPrimeDiscrEqOne : frobeniusWeight L 1 q₀ = 1
  hSubalgebraBound_2 : subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ q₀
  hSubalgebraBound : (q₀ : ℝ) ≤ 2 * subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8))
  Z : ℝ
  hCardLeZ : (q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) ≤ Z
  sBound_2 : Z ≤ subalgebraInProof.x ^ (40 * Fintype.card (L ≃ₐ[ℚ] L) * ((a + 12) * cH + 11 * (a + 31)))
  hZBound : 100 ≤ Z
  sc' : UltrafilterTendstoAtTopRepData
  B' : ℝ
  matrixInProof_11 : ℕ
  ℛ : QuantitativeNeZeroSubmoduleDepthData subalgebraInProof.w sc' matrixInProof_11 B'
  hScEqGam : sc'.T = Z ^ gam_2
  n'_eq : sc'.n = ⌈Z⌉₊
  hScEqSubalgebra_2 : sc'.ω = subalgebraInProof.sc.ω
  hScEqSubalgebra : sc'.lo = subalgebraInProof.sc.lo
  Y'_eq : sc'.Y = subalgebraInProof.sc.Y
  algebraMapLeS : subalgebraInProof.w.algebraMapInProof ^ 10 ≤ Z
  hZLeSc : Z ≤ sc'.n
  hLogLeSqrt_2 : Real.log sc'.lo ≤ Real.sqrt Z
  hLogLeSqrt : Real.log sc'.Y ≤ Real.sqrt Z
  hLtInProof_5 : K₀ < q₀
  hGamLeSubalgebra : Z ^ (10 * (gam_2 + primitiveElementConstantImpl) + 100) ≤ subalgebraInProof.h
  mulLeSubring_3 : sc'.T ^ 20 ≤ subalgebraInProof.sc.T
  hMatrixBound_6 : 4 ≤ matrixInProof_11
  e'_eq : sc'.e = (sc'.T ^ matrixInProof_11)⁻¹
  addLeLog : subalgebraInProof.sc.e ≤ sc'.e / sc'.T ^ 2
  scInProof_4 : TendstoFinsetSumCondition
  naturalInProof_22 : ℕ
  hSubalgebraIdentity_4 : scInProof_4.η = subalgebraInProof.η / M₀
  hSubalgebraIdentity_3 : scInProof_4.β = subalgebraInProof.h * Real.exp (-(naturalInProof_22 * (subalgebraInProof.η / M₀)))
  hSubalgebraBound_6 : subalgebraInProof.h * subalgebraInProof.x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ scInProof_4.β
  hSubalgebraBound_5 : scInProof_4.β ≤ subalgebraInProof.h * subalgebraInProof.x / (q₀ : ℝ) ^ 2
  subalgebraMatrix_3 : subalgebraInProof.w.RpowNonnegCondition matrixInProof_11 sc' scInProof_4
  hScBound_2 : scInProof_4.β * sc'.T ≤ B'
  hSubalgebraIdentity_2 : scInProof_4.K = naturalInProof_22 + M₀ * subalgebraInProof.K
  cp : ExtSpecSubgroupEquivToExtData subalgebraInProof.w.toExt
  valuationSubringSubalgebra : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData subalgebraInProof.w.toSubmoduleMaskElimMaskData cp p
  supp : Finset (valuationSubringInProof L)
  mem_supp : ∀ p : valuationSubringInProof L, p ∈ supp ↔ (K₀ < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨ (p.1.P : ℕ) = Q
  β : ℝ
  β_eq : β = subalgebraInProof.h * subalgebraInProof.x / (q₀ : ℝ) ^ 3
  γ : ℝ
  pl : ∀ p ∈ supp, QuantitativeMatrixToExtScData subalgebraInProof.w sc' B' matrixInProof_11 ℛ Z cp p (valuationSubringSubalgebra p)
  hEqInProof_5 : ∀ p hp, (pl p hp).g.β = β
  hEqInProof_26 : ∀ p hp, (pl p hp).γ = γ
  hSubalgebraIdentity : ∀ p hp, (pl p hp).N₁ = ⌈subalgebraInProof.x ^ (2 * (a + 30))⌉₊
  hLogIdentity_2 : ∀ p hp, (pl p hp).m₁ = ⌈Real.log (p.1.P : ℕ) * subalgebraInProof.x ^ (a + 30)⌉₊
  hSubalgebraLeExp : ∀ p hp, subalgebraInProof.h * subalgebraInProof.x ≤ β * Real.exp ((((pl p hp).intermediateFieldAlgebraicClosure : ℝ) - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η)
  hExpStrictBound : ∀ p hp, β * Real.exp ((((pl p hp).intermediateFieldAlgebraicClosure : ℝ) - 1 - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η) <
    subalgebraInProof.h * subalgebraInProof.x
  hZBound_2 : ∀ p hp, (QuantitativeMatrixToExtScData.localResolutionData_8 hZBound algebraMapLeS hZLeSc hLogLeSqrt_2 hLogLeSqrt (pl p hp)).SubringLamCondition gamPrimitiveElementConstant_8
  logHeightLeBound : aevalIdentity_4 valuationSubringSubalgebra supp ≤ Real.exp (Z ^ primitiveElementConstantImpl)
  r' : ℕ
  hSubalgebraBound_3 : (Q : ℝ) ^ r' * (q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 ≤ subalgebraInProof.q
  hSubalgebraStrictBound : subalgebraInProof.q < (Q : ℝ) ^ (r' + 1) * (q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3

namespace SubalgebraGamPrimitiveElementData

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
  (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

def detLog (p : valuationSubringInProof L) (hp : p ∈ R.supp) : LocalResolutionData L :=
  QuantitativeMatrixToExtScData.localResolutionData_8 R.hZBound R.algebraMapLeS R.hZLeSc R.hLogLeSqrt_2 R.hLogLeSqrt (R.pl p hp)

def valuationBound_2 : ℝ := subalgebraInProof.η / R.M₀

end SubalgebraGamPrimitiveElementData

end ArtinLSeries
