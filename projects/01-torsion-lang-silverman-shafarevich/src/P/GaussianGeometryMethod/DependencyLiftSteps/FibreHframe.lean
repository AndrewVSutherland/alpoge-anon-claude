import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryEstimates.ShearFamilies.Arithmetic2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

namespace SubmoduleSubgroupEquivCondition_3

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n}

theorem mulBoundInProof_151 (hK : K.LamLowDepData) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.erImpl 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.erImpl 60 / 3 := by
  obtain ⟨hLogIdentity_18, -⟩ := hK.nodes
  obtain ⟨hPadicIntEqMul, hSizeLePow, -, hErrEqMulLeMulOfNonnegRight⟩ := hK.cardGt_2
  have hQ := hK.leTransOnePosLe
  have hNodes := hK.powStrictBound_2 60
  have hPowIdentity_180 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast hLogIdentity_18
  have hk1Impl : (1 : ℝ) ≤ K.k := (hK.oneLeLam 122).trans hPowIdentity_180
  have he := hK.valuePos_4 60
  have kInProof : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.erImpl 60 ^ 2 := by
    have h6Impl := Real.sq_sqrt kInProof
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.hValuePos_2
  have hOneBound_22 := hK.levelLeOne
  have hAddLeLog : 0 ≤ K.k * K.erImpl 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩, Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.erImpl 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have hlam : K.lam = (K.Q : ℝ) ^ 60 * K.erImpl 60 := by
      rw [hK.powIdentity_4 (a := 60) (i := 0) (j := 60) rfl, RealDepData.LamLowDepData.lamIdentity_3]
    have hnk := hK.mulLeLam
    rw [hlam] at hnk
    have hPowIdentity_307 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have hQ2Impl : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have hE2Impl : 0 ≤ ((K.Q : ℝ) ^ 60 * K.erImpl 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.erImpl 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.erImpl 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.erImpl 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.erImpl 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.erImpl 60 ^ 2 := by rw [hPowIdentity_307]
        _ ≤ K.k * K.erImpl 60 ^ 2 := by gcongr
    have hk0Impl : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.erImpl 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.erImpl 60 / 3) ^ 2 := by ring

theorem addBound_132 (hK : K.LamLowDepData) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, sqrtInProof_22, -, -, -, -, -, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hMulIdentity_55 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast sqrtInProof_22
  push_cast at hMulIdentity_55
  have hη := K.S.hValuePos_2
  have hOneBound_22 := hK.levelLeOne
  have hD := hK.valuePos_12
  have hValuationEqValuationLeOneIff := hK.low.2.2.1
  have hByIdentity_2 := hK.lamBinEntropy_2.2.2
  have hValuationSubringNonneg_3 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.powLeF (i := 0) (j := 20) (by norm_num)
  have kInProof : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.valueNonneg_10
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt_2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have hPowEqPowPos_7 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right hValuationSubringNonneg_3 (mul_nonneg kInProof hD.le)).trans hByIdentity_2
  have hMulEqMulLeOfLeOneLeft_4 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ hOneBound_22
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have hJImpl := hK.valuePos_3
      nlinarith
    nlinarith
  linarith

end SubmoduleSubgroupEquivCondition_3

open SubmoduleSubgroupEquivCondition_3 in
theorem fibreHframe : HeightTransferCondition_24 := by
  intro algebraMapGt _ atTopAlgebraMap fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc hNeInProof hilImpl hinj hNle hFilterGt
    hrep hframe algebraMapInProof_147
  obtain ⟨hfin, hlab, hDy⟩ := hFilterGt
  obtain ⟨hLogIdentity_18, sqrtInProof_22, hAddBound_22, hPowIdentity_31, -, hAlgebraMapBound_9, hNodes_5, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hk1Impl : 1 ≤ K.k := le_trans (hK.oneLePow 122) hLogIdentity_18
  have hzDImpl : ∀ v, A.D (g v • y) = A.D y := fun v => A.actNatAbsEq (g v) hfin
  obtain ⟨C⟩ := K.S.bGt.aevalEqAlgebraMap.cardInProof_4 K.k K.ρ₀ K.k N (fun v => g v • y) hinj hNle hk1Impl
    fun v => ⟨hfin.valuationStrictBound (g v), TransIsBigOCeilLtAddOneTheory.mapTopMapBot hlab (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [hzDImpl]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have hJImpl := hK.oneBound_6
  have hFactorialIdentity := hK.valuePos_12
  have hValuationEqValuationLeOneIff := hK.low.2.2.1
  have algebraMapInProof_148 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.matrixZModEqPow
  have hMulIdentity_55 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast sqrtInProof_22
  have hMulIdentity_134 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have hPowEqPowLePowLeft_5 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left hDy (Nat.cast_nonneg _)).trans hAddBound_22
  have hFinrankEqBy_14 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt_2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.bGt.aevalEqAlgebraMap.height C s hsN
    refine ⟨hf, hl.mono (sqrtInProof_22.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * varLocalHeight s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ hMulIdentity_134 hMulIdentity_55 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * logFinrank_2 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have hMinLeLeftIdentity : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have hJ0Impl : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right hMinLeLeftIdentity hJ0Impl]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (algebraMapInProof_148.trans hMinLeLeftIdentity) hJ0Impl]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have hallImpl : K.S.EvalGtNcardCondition ((1 : ℕ) * K.μ) fun P => MatrixCondition_2 P w' ∧ ∀ v, K.S.MatrixConditionZModCondition P Z
        (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.idealMvPowerSeries)) w') a (g v • y) (K.erImpl 60)
          ((99 : ℕ) * K.π) :=
      (algebraMapGt K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (atTopAlgebraMap K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (algebraMapInProof_147 v).1 (algebraMapInProof_147 v).2⟩
    have hinj2 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h hNeInProof
      · exact absurd h.symm hNeInProof
      · rfl
    have hENNRealGt : ∑ _β : Unit, (eNNRealLeMetric n K.S.κ (fun j => a (α, j)) - eNNRealLeMetric n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (Arithmetic.E.PminBigOperatorsTheory.offDataArithmetic.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.hValueNonneg_3 hilImpl).2
    have hX : ∑ v, A.D (g v • y) + logInProof_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : varLocalHeight s + K.k + 1 ≤ 5 * K.J := by linarith
    have hFibreIdentity := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.erImpl 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) hinj2 (fun _ => hilImpl) hENNRealGt hsN hPowIdentity_31 hX hT
      hallImpl
    obtain ⟨hη₁, hη₂⟩ := mulBoundInProof_151 hK
    have hm := addBound_132 hK
    refine (algebraMapGt K.S).mono hFibreIdentity ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.erImpl 60 := mul_nonneg (Nat.cast_nonneg _) (hK.valuePos_4 60).le
      linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
