import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic
import P.GaussianGeometryEstimates.ShearFamilies.Arithmetic2
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

theorem hyHi : ArithmeticConditionTypCondition := by
  intro parInProof_21 fderivInProof_19 lamInProof_85 hyInProof_4 hyInProof_3 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.valueNonneg_10
  have hByIdentity_2 := hK.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have hTraceIntermediateField : 0 ≤ K.S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  have hTrdegIdentity := hK.oneBound_26
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.powLeF (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.oneLeLam 59
    push_cast at h₁
    linarith
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 < K.S.card := by
    refine hK.xLtCard ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hPowIdentity_34 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num))
  have hlowImpl := (hyInProof_3 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hPowIdentity_34)
  have hLowIdentity_3 := (hyInProof_3 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hPowIdentity_34)
  have hπ := hK.arithmeticOrder.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.subsemiringMvPolynomial Z w d x f j m →
      K.S.SubmoduleFinrankBoundCondition Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (parInProof_21 K.S).mono hx.2 le_rfl fun P hP hR => (lamInProof_85 K.S P Z w d x f _ hP hR).isOpenMemTarget x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hyInProof_4 K.S Z w a b y y' e e' _ _ _ hF hlowImpl hLowIdentity_3 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hAddLeFoldl
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (fderivInProof_19 K.S a b).2.2⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (depInProof_3 eNNRealIdentity)
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

private theorem arithmeticAllDegreesForm_14 {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) : subalgebraMvPolynomial Z Z 0 := by
  simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]

private theorem locInProof_34 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → submoduleInProof_16)
    (hZImpl : ∀ α, ResidueGeometry.Loc (Z α)) (β : τ) : ResidueGeometry.Loc (eNNRealIdentity φ Z β) :=
  (ResidueGeometry.Loc.productSubmodules hZImpl).comp fun v => φ v β

theorem varArithmeticHComp : HeightTransferCondition_6 := by
  intro X _ _ _ σ _ Z pt hZImpl
  obtain ⟨-, -, -, -, hzInProof_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      liftCondition_216, dvdTrans_2,
    -, -, -, -, -⟩ := E.RuleSystemTransfer.varArithmetic.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact arithmeticAllDegreesForm_14 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : subalgebraMvPolynomial (submoduleInProof_21 g (submoduleInProof_21 g' Z)) (submoduleInProof_21 g (eNNRealIdentity φ' Z)) p' :=
        hHComp_2 _ _ _ g (fun α => (hZImpl α).locInProof g') (locInProof_34 φ' Z hZImpl) hg'
      have h2 : subalgebraMvPolynomial (eNNRealIdentity φ' (submoduleInProof_21 g Z)) (eNNRealIdentity φ' (eNNRealIdentity φ Z)) p :=
        hzInProof_2 (submoduleInProof_21 g Z) (eNNRealIdentity φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact dvdTrans_2 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ pt' ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + (dist (g • pt) pt + dist pt pt') :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist pt' pt + (dist (g • pt) pt + dist pt pt') := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt pt' := by rw [dist_comm pt' pt]; linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.ResidueGeometry
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)

namespace SubmoduleSubgroupEquivCondition_2

private theorem inlInrEqMul {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    valuationLtOne S (inlInr_5 a a) 0 = √2 * valuationLtOne S a 0 := by
  unfold valuationLtOne singleIdentityLeD
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, inlInr_5, cardEqT]
  ring

end SubmoduleSubgroupEquivCondition_2

theorem transferArithmetic : HeightTransferDepConditionCondition_6 := by
  intro finishInProof transfer finishInProof_3 finishInProof_5 arithmeticCondition A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c hZImpl hy hc
  obtain ⟨hSubmoduleConditionIdentity, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, uXYInProof, hArithmetic_4, -, -, -, hArithmetic_3, -⟩ := Arithmetic.E.arithmeticElimInr
  choose I hI using hZImpl.1
  obtain ⟨V, I', hdisj, hV⟩ := uXYInProof (Finset.univ.biUnion I) z
  have elimInProof_171 : LocMeasureCondition (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := hArithmetic_4 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      hZImpl (fun _ => le_rfl) (by simp [eventProbability])
    simpa using h
  have hLocEqInr : ∀ β, Loc (V β) := fun β => elimInProof_171.1 (.inr β)
  obtain ⟨g, hoff⟩ := hArithmetic_3 Z V 0 hZImpl.1 hLocEqInr (by rw [hV.2]; exact hZImpl.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have relIndexInProof_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    omega
  have bGt := arithmeticCondition K hK
  have hSubmoduleConditionEqBGt : K.SubmoduleCondition_8 c (g • y) := (bGt.mv g y hSubmoduleConditionIdentity.1).2.2.1 c hSubmoduleConditionIdentity
  have ht := transfer K.S y (g • y) (bGt.low c y hSubmoduleConditionIdentity hQ) (bGt.low c (g • y) hSubmoduleConditionEqBGt hQ)
  refine ⟨g, V, elimInProof_171, ⟨?_, ?_⟩, SubmoduleSubgroupEquivCondition_2.inlInrEqMul K.S a⟩
  · have h := bGt.box c c y (g • y) hSubmoduleConditionIdentity hSubmoduleConditionEqBGt (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (finishInProof K.S).mono ((finishInProof K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.leMulOfOneLeLeftMulLeMulOfNonnegLe, hK.valueNonneg_10]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.MatrixConditionZModCondition P V w a (g • y) e (i * K.π) := by
        simpa using (finishInProof_3 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 hZImpl.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := finishInProof_5 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.algebraicIndependentEqZero hP hZImpl.1 hLocEqInr hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.oneBound_26])⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι]
  {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem rangeInclusionEqDep (hR : RangeInclusionDepDepData K dep τ) (β : FamElimInrDepNilData dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) = (i : ℕ) + 1 ∧
      algebraMapIdentity K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
  unfold rangeInclusion at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem depEqRange_3 (u : ℤ) (β : FamElimInrDepNilData dep) {i : Fin (K.Q ^ 13 + 1)}
    (hrrImpl : rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) = (i : ℕ) + 1) (hb : algebraMapIdentity K dep τ (β, false) = .inl (β, i))
    (w : toLexInProof K dep → ℤ) :
    depInProof_8 K dep τ u w (algebraMapIdentity K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (zModGtSub K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, depInProof_8, hrrImpl, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [zModGtSub, Nat.sub_zero]

section REqIsGaloisTheory
variable [DecidableEq ι]

private theorem depEqInl (y : ι → K.C → ℤ) (v : toLexInProof K dep × K.C → ℤ) (x : DepMatrixCarrier K dep)
    (c : K.C) :
    depInProof_21 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [depInProof_21, topBot_2]

private theorem depEqInr (y : ι → K.C → ℤ) (v : toLexInProof K dep × K.C → ℤ)
    (β : FamElimInrDepNilData dep) (c : K.C) :
    depInProof_21 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.FamElimInrDepNilData.submatrixIdentity β) c * v (.inr (β, true), ∅) := by
  simp [depInProof_21, topBot_2]

private theorem depEqInr_2 (y : ι → K.C → ℤ) (v : toLexInProof K dep × K.C → ℤ)
    (β : FamElimInrDepNilData dep) (c : K.C) :
    depInProof_21 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [depInProof_21, topBot_2]

private theorem depIdentity_42 (hR : RangeInclusionDepDepData K dep τ) (z : ι → K.C → ℤ)
    (v : toLexInProof K dep × K.C → ℤ) :
    depInProof_11 K dep τ z v ∘ Prod.map (algebraMapIdentity K dep τ) id =
      matrixDep_3 K dep z (v ∘ Prod.map (algebraMapIdentity K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, depInProof_11, matrixDep_3, topBot_2, hR.injectiveInProof_2.eq_iff]
  rfl

private theorem depIdentity_31 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : toLexInProof K dep × K.C → ℤ) :
    powNeZero (depInProof_8 K dep τ u) (depInProof_21 K dep y v) ∘ Prod.map (algebraMapIdentity K dep τ) id =
      matrixDep_3 K dep (fun l I => y l I * u ^ rangeInclusion K τ l)
        (powNeZero (depInProof_8 K dep τ u) v ∘ Prod.map (algebraMapIdentity K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, hrrImpl, hb⟩ := rangeInclusionEqDep hR β
    have hsum : ∀ β' : FamElimInrDepNilData dep, ((β', false) : matrixInProof_2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, hsum]
    rw [depEqRange_3 u β hrrImpl hb, depEqRange_3 u β hrrImpl hb]
    simp only [zModGtSub, depEqInl, depEqInr, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hrrImpl]
    simp only [algebraMapIdentity, depInProof_8]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, algebraMapIdentity, depInProof_8, depEqInr_2]
    simp

end REqIsGaloisTheory

private theorem depEqInl_4 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (β : FamElimInrDepNilData dep) :
    ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depInProof_8 K dep τ u v (algebraMapIdentity K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, false)) := by
  obtain ⟨i, hrrImpl, hb⟩ := rangeInclusionEqDep hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [depEqRange_3 u β hrrImpl hb, hrrImpl]
  rfl

theorem depDepIdentity_2 : DepConditionHeightTransferCondition_6 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depIdentity_42 h, fun y v x c => depEqInl y v x c, depIdentity_31 h,
    depEqInl_4 h⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
