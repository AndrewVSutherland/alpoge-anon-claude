module
public import P.ResidueBoxFamilies.ParameterRegimes.SubfieldIdentityLogCeilData
public import P.ResidueBoxFamilies.ParameterRegimes.ExistsStFoldl
public import P.ResidueBoxFamilies.OrderReduction.EvalIffEqMove
public import P.ResidueBoxFamilies.ParameterRegimes.ACondition
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapMinSqrt
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapLeLog
public import P.ResidueBoxFamilies.ParameterRegimes.SumEqMatrixMatrix
public import P.ResidueBoxFamilies.ParameterRegimes.AevalCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

structure SqrtData (c₂ : ℝ) (c : ℕ) (Θ : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ) : Prop where
  leTransLe : 10 ^ 9 ≤ Θ
  natAbsLeSubgroup : m ≤ sc.n
  subInProof : AddMonoidAlgebraCondition η f
  valuationLeOne_2 : ∀ ℓ k, f ℓ k ≤ m
  addLeLog : ∀ s ≤ m, e s ≤ e' s
  aevalIffSumAlgEquiv : e' 0 = e 0
  hPowBound_5 : Θ ^ c₂ ≤ 2 ^ G
  completionIdentity : ∀ s < m, e s + G + 1 ≤ e (s + 1)
  floor : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2
  realInProof_25 : ∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ
  hTotalDegreeLeN : ρ ≤ Θ
  hENonneg : 0 ≤ E
  ackBound_10 : E ≤ Θ
  cardDepLe : ε ≤ Θ ^ (-c₂)
  hONonneg : 0 ≤ o
  powBoundInProof_47 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2
  padicNormPLtOne : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)
  hLogBound_27 : ∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)
  mulBoundInProof_2 : 2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo
  lo_le : lo ≤ 3 * Θ
  monotoneLe : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  hValueNonneg_8 : 0 ≤ δ
  arithmeticAllDegreesFormLe : 2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U
  hZcNonneg : 0 ≤ zc
  addLeMul_4 : zc ≤ lo
  logInProof_10 : NumberFieldFinrankCondition_9 w sc h η m 0 (logInProof_3 η) lo (U + 30 * Real.log sc.T) zc
  env : padicAlgCl c Θ sc h η (Fintype.card Λ * (m + 1))
  hCardLePow : (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)

def toNNRealAlgebraMap (Θ : ℝ) : ℝ≥0 := (Θ ^ (-(10 : ℝ))).toNNReal
def matrixValuationSubring (algebraMapInProof : ℕ) (Θ : ℝ) : ℕ := ⌈(Θ ^ 4) ^ algebraMapInProof * Θ ^ 20⌉₊
def algebraMapToNNReal (h Θ : ℝ) : ℝ := 2 * h * Θ ^ 10
def generalTypeAdjoin (algebraMapInProof : ℕ) (h Θ : ℝ) : ℝ≥0 := (algebraMapToNNReal h Θ / matrixValuationSubring algebraMapInProof Θ).toNNReal
def minSqrtMin (k : ℕ) : Fin k → ℤ := fun v => (v : ℤ) + 1
def minSqrt (sc : UltrafilterTendstoAtTopRepData) (G k : ℕ) : ℝ := min (2 ^ G / (2 * k)) sc.T
def sqrtLog_4 (J : ℝ) : ℝ := Real.sqrt (10 * Real.log J / J)

structure AlgebraMapMatrixSqrtData (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ Θ : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U zc : ℝ) (L : List ℕ) : Prop where
  algebraMapMinSqrt : LamEnvCardCeilData algebraMapInProof (Θ ^ 4) w sc h η m f (toNNRealAlgebraMap Θ) (minSqrtMin (matrixValuationSubring algebraMapInProof Θ)) (matrixValuationSubring algebraMapInProof Θ) (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))
    (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (algebraMapToNNReal h Θ) (generalTypeAdjoin algebraMapInProof h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)
  matrixLog_7 : SubfieldIdentityLogCeilData matrixInProof_11 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)
  hG : 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) * minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) ≤ 2 ^ G
  valueNonneg_58 : 0 ≤ h
  hValuePos_2 : 0 < η
  aevalIffSumAlgEquiv : 1 ≤ e 0
  logBound : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ (e' α : ℝ) + 2 ≤ Θ + 2
  bMembership : 1 / 2 + 2 * L.sum * (toNNRealAlgebraMap Θ : ℝ) ≤ 1
  hSumIdentity_2 : ((1 - 2 * L.sum * toNNRealAlgebraMap Θ : ℝ≥0) : ℝ) = 1 - 2 * L.sum * (toNNRealAlgebraMap Θ : ℝ)
  hMatrixMatrixMemRange : matrixMatrix_3 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) +
      elimInrDep_3 η m f m) + L.sum * lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ)
      (Θ ^ (-c₁) / 4) (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  sqrtCard_2 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4
  hSumBound_2 : o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4
  sumAlgebraMap : ε + L.sum * ((Θ ^ 4) ^ algebraMapInProof * (Real.sqrt (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4
  logAlgebraMap : (Θ + 2) * Real.log 2 + (Real.log (matrixValuationSubring algebraMapInProof Θ) + (70 + algebraMapInProof) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (matrixInProof_11 + 30) * Real.log sc.T) + (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U
  valueNonneg_4 : 0 ≤ matrixMatrix_3 h η m f e E
  valueNonneg_128 : 0 ≤ lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ algebraMapInProof * (Real.sqrt (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (matrixValuationSubring algebraMapInProof Θ) + (70 + algebraMapInProof) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (matrixInProof_11 + 30) * Real.log sc.T
  matrixLog_8 : ∀ α, (matrixInProof_106 m f α).SubringLamCondition m 0 (logInProof_3 η)
  hSumGeMatrix : ∀ α, (matrixInProof_119 (1 - 2 * L.sum * toNNRealAlgebraMap Θ : ℝ≥0) (matrixInProof_106 m f) α).SubringLamCondition m 0 (logInProof_3 η)
  hZcLeLog : ∀ s ≤ m, zc ≤ Real.log (2 ^ e' s)
  castIdentity : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ (Θ + 2) * Real.log 2 + 1
  hLogBound_2 : ∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  hLogBound_31 : lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  divisorsImageMatrix : matrixMatrix_3 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) +
      L.sum * lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  hSumIdentity : ∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * toNNRealAlgebraMap Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (matrixMatrix_3 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) +
      L.sum * lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      matrixMatrix_3 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ algebraMapInProof * (Real.sqrt (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)

theorem sumLeRange_3 (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) : ∃ (c₂ : ℝ) (c : ℕ), ∀ {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ},
    1 ≤ m → SqrtData c₂ c Θ w sc h η m f e e' G E ρ o ε lo U δ zc → (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) →
    L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) →
    AlgebraMapMatrixSqrtData algebraMapInProof matrixInProof_11 cS c₁ Θ w sc h η m f e e' G E ρ o ε lo U zc L := by
  refine ⟨(NSideTheory_2.maxNonneg algebraMapInProof matrixInProof_11 cS c₁ : ℝ), NSideTheory_2.maxNonneg algebraMapInProof matrixInProof_11 cS c₁, ?_⟩
  intro Θ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc L hm H hL hN
  have H' : NSideTheory_2.SqrtData (NSideTheory_2.maxNonneg algebraMapInProof matrixInProof_11 cS c₁ : ℝ) (NSideTheory_2.maxNonneg algebraMapInProof matrixInProof_11 cS c₁) Θ w sc h η m f e e' G
      E ρ o ε lo U δ zc :=
    ⟨SqrtData.leTransLe H, SqrtData.natAbsLeSubgroup H, SqrtData.subInProof H, SqrtData.valuationLeOne_2 H, SqrtData.addLeLog H,
      SqrtData.aevalIffSumAlgEquiv H, SqrtData.hPowBound_5 H, SqrtData.completionIdentity H, SqrtData.floor H, SqrtData.realInProof_25 H,
      SqrtData.hTotalDegreeLeN H, SqrtData.hENonneg H, SqrtData.ackBound_10 H, SqrtData.cardDepLe H, SqrtData.hONonneg H,
      SqrtData.powBoundInProof_47 H, SqrtData.padicNormPLtOne H, SqrtData.hLogBound_27 H, SqrtData.mulBoundInProof_2 H, SqrtData.lo_le H,
      SqrtData.monotoneLe H, SqrtData.hValueNonneg_8 H, SqrtData.arithmeticAllDegreesFormLe H, SqrtData.hZcNonneg H, SqrtData.addLeMul_4 H,
      SqrtData.logInProof_10 H, SqrtData.env H, SqrtData.hCardLePow H⟩
  have hc : 10 ^ 6 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ NSideTheory_2.maxNonneg algebraMapInProof matrixInProof_11 cS c₁ := le_rfl
  have hc' : 10 ^ 6 * (algebraMapInProof + 1) ≤ NSideTheory_2.maxNonneg algebraMapInProof matrixInProof_11 cS c₁ :=
    le_trans (Nat.mul_le_mul_left (10 ^ 6) (by omega)) hc
  have F := NSideTheory_2.algebraMapCard algebraMapInProof _ hc' hm H' hL hN
  obtain ⟨hG, hD, hR, hO, hE, hU, hD0, hK, hD1, hLogLeU, hLogEqBy_15⟩ :=
    NSideTheory_2.algebraMapLeLog algebraMapInProof matrixInProof_11 cS c₁ hc₁ _ hc hm H' hL hN F
  obtain ⟨zetaInProof_5, stInProof⟩ := NSideTheory_2.algebraMapMinSqrt_2 algebraMapInProof matrixInProof_11 cS c₁ hc₁ _ hc hm H' hL hN F
  have evalEqNatDegree := NSideTheory_2.sumEqMatrixMatrix algebraMapInProof matrixInProof_11 cS c₁ hc₁ _ hc hm H' hL hN F
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans F.tEqLeSelfPowLe
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hPowLeT_4 : (8 : ℝ) ≤ Θ := le_trans (by norm_num) F.leTransLe
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ : (toNNRealAlgebraMap Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    unfold toNNRealAlgebraMap
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hFrameIdentity_4.le _), Real.rpow_neg hFrameIdentity_4.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPowEqInvAnti : 8 * Θ ≤ Θ ^ 10 := by
    have h9Impl : 8 ≤ Θ ^ 9 := hPowLeT_4.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 8 * Θ ≤ Θ ^ 9 * Θ := mul_le_mul_of_nonneg_right h9Impl hFrameIdentity_4.le
      _ = Θ ^ 10 := by ring
  have hSumEqBy_6 : 2 * (L.sum : ℝ) * (toNNRealAlgebraMap Θ : ℝ) ≤ 1 / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hFrameIdentity_4 10)]
    linarith [F.expBound_3]
  have hcoe : ((2 * (L.sum : ℝ≥0) * toNNRealAlgebraMap Θ : ℝ≥0) : ℝ) = 2 * (L.sum : ℝ) * (toNNRealAlgebraMap Θ : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hle : 2 * (L.sum : ℝ≥0) * toNNRealAlgebraMap Θ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]
    linarith
  have honeImpl : matrixInProof_119 (1 : ℝ≥0) (matrixInProof_106 m f) = matrixInProof_106 m f := by
    funext β j k
    simp [matrixInProof_119]
  refine
    { algebraMapMinSqrt := zetaInProof_5
      matrixLog_7 := stInProof
      hG := hG
      valueNonneg_58 := ?_
      hValuePos_2 := F.hValuePos_2
      aevalIffSumAlgEquiv := F.hOneBound_17
      logBound := ?_
      bMembership := by linarith
      hSumIdentity_2 := by rw [NNReal.coe_sub hle, hcoe, NNReal.coe_one]
      hMatrixMatrixMemRange := hD
      sqrtCard_2 := hR
      hSumBound_2 := hO
      sumAlgebraMap := hE
      logAlgebraMap := hU
      valueNonneg_4 := hD0
      valueNonneg_128 := hK
      matrixLog_8 := fun α => by
        simpa [honeImpl] using LtCeilCoeNonnegTheory.ltSuccIffIsLt_2 F.hValuePos_2 (A := 1) le_rfl H.subInProof H.valuationLeOne_2 α
      hSumGeMatrix := fun α => LtCeilCoeNonnegTheory.ltSuccIffIsLt_2 F.hValuePos_2 tsub_le_self H.subInProof H.valuationLeOne_2 α
      hZcLeLog := ?_
      castIdentity := ?_
      hLogBound_2 := hLogLeU
      hLogBound_31 := hLogEqBy_15
      divisorsImageMatrix := hD1
      hSumIdentity := evalEqNatDegree }
  · have h0 := F.T_pow 0 (Nat.zero_le _)
    rw [pow_zero] at h0
    linarith
  · intro α hα
    have h1 : (e 0 : ℝ) ≤ e α := by exact_mod_cast (F.eqvInProof_4 α hα).1
    have h2 := F.realInProof_25 α hα
    constructor
    · linarith
    · linarith
  · intro s hs
    have h1 := H.hLogBound_27 s hs
    have h2 : Real.log (2 ^ e s) ≤ Real.log (2 ^ e' s) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by norm_num) (F.eqvInProof_4 s hs).2)
    have h3 : 0 ≤ (NSideTheory_2.maxNonneg algebraMapInProof matrixInProof_11 cS c₁ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogBound_37
    linarith
  · intro s hs
    rw [Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_right (F.realInProof_25 s hs) hLogIdentity_3.le
    linarith

end ArtinLSeries.FilterExpCondition
