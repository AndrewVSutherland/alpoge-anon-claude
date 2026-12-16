module
public import P.ResidueBoxFamilies.RationalPointProperty.FamMatrix
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.Filter ArtinLSeries.CoefficientNets

def toNNRealInProof_12 (h : ℝ) : ℝ≥0 := (2 / 5 * h).toNNReal

open Classical in
def matrixInProof_128 (η : ℝ) (m i : ℕ) : MatrixInProof := fun j k => if RampProfiles.ExpCondition_6 η k then RampProfiles.subringIdentity m i j k else 0

def matrixInProof_230 (η : ℝ) (m i : ℕ) : MatrixInProof := fun j k => matrixInProof_128 η m i j k / 5

structure InjectiveMulVecCondition (ce C c : ℕ) (B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) : Prop where
  isDedekindDomainNeIsIntegral : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h
  hh : 0 < h
  hη : 0 < η
  existsCongr : η ≤ 1 / 50
  wide : SubringOrderExponentTestData c sc (expMulPos h η hh hη existsCongr kl hMap) sc.T
  hExistsCongrBound : ((expMulPos h η hh hη existsCongr kl hMap).β * sc.T) ^ c ≤ sc.G
  subfieldIdentity_2 : ResidueFamilyEstimates.TendstoNhdsCondition sc
  hExistsCongrBound_2 : (expMulPos h η hh hη existsCongr kl hMap).β⁻¹ ≤ sc.τ
  hLe_33 : 2 ≤ sc.n
  ε_pos : 0 < ε
  cardDepLe : ε ≤ 1 / 10
  hPowIdentity : κ = ⌈ε⁻¹ ^ 2⌉₊
  m_pos : 1 ≤ m
  natAbsLeSubgroup : m ≤ sc.n
  realInProof_9 : (m : ℝ) ≤ Θ
  realInProof_13 : (κ : ℝ) ≤ Θ
  hLe_39 : ε⁻¹ ≤ Θ
  hLogBound_28 : Real.log sc.Y ≤ Θ
  leTransLe : 100 ≤ Θ
  hPowBound_11 : Θ ^ c ≤ sc.T
  realInProof_20 : (C : ℝ) ≤ Θ
  hLogBound_18 : sc.n * Real.log sc.Y ≤ Θ
  hLogBound_11 : Real.log (h * sc.T) ≤ Θ
  hLe_37 : η⁻¹ ≤ Θ
  hLogIdentity : hMap = ⌈Real.log 2 / η⌉₊
  finCasesEq : kl = ⌈Real.log ε⁻¹ / η⌉₊
  posCardLe : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N
  expBound_3 : Real.log N ≤ Θ
  hMulBound_2 : (toNNRealInProof_12 h : ℝ) * Θ ^ C ≤ R

def InjectiveMulVecCondition.normLePow {ce C c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η ε Θ : ℝ} {m κ kl hMap N R : ℕ}
    (hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R) : TendstoFinsetSumCondition :=
  expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap

def InjectiveMatrixCondition (C : ℕ) {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) : Prop :=
  𝓔.Nonempty ∧ Function.Injective (matrixInProof_47 𝓔 N) ∧
    ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C

def matrixZMod_14 {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N Q : ℕ) (a : matrixInProof_2 κ m → ZMod Q) (x : CoeffEvalCondition 𝓔 N) :
    matrixInProof_2 κ m → ZMod Q :=
  fun α => a α + ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod Q)

abbrev ArtinLSeriesBaseCarrier (κ N n : ℕ) : Type := (Fin κ × Fin N) × Fin (n + 1)

open Classical in
def matrixInProof_355 {κ N : ℕ} (η : ℝ) (n : ℕ) (α : ArtinLSeriesBaseCarrier κ N n) : MatrixInProof := fun j k =>
  if RampProfiles.ExpCondition_6 η k then RampProfiles.subringIdentity n α.2 j k else 0

end ArtinLSeries.Base
