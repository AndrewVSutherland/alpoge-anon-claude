import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace StdLogCondition

theorem distBound_98 {A : SubmoduleMaskElimMaskData} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ _).1.trans ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.natDegreeNeEval_2 q).totalRank_eq_one x y) (Nat.cast_nonneg m)

theorem distIdentity_82 {A : SubmoduleMaskElimMaskData} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast]

theorem distLeMul_26 {A : SubmoduleMaskElimMaskData} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distIdentity_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Impl he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem coeffLeCard {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.erImpl 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt_2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt_2.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h6Impl := hK.cardGt_2.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end StdLogCondition

open StdLogCondition in
theorem varArithmeticVar : HeightTransferDepConditionCondition_2 := by
  intro finishInProof arithmeticAllDegreesForm_7 liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_5 liouvilleInProof_3 liouvilleInProof_29 A n K hK σ _ _ _ Z z α γ a y hc
    maxNonnegative_9 hcard hNeInProof hSubalgebraMemArithmetic hMatrixBound hFilterGt hrp hilImpl
  have hM := finishInProof K.S
  have mulLeAdd := (liouvilleInProof_6 K).1 σ
  have prodMulDistribHprod := (liouvilleInProof_5 K hK).2 Z z hc hcard
  have hL := liouvilleInProof_2 K hK Z (K.mvPolynomialIffEval σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hNodes_4, -, -⟩ := arithmeticAllDegreesForm_7 (F := A.F) 0 0
  have hk1Impl : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
  have hk2Impl : 2 ≤ K.k := by
    have := hK.powBoundInProof_13 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hk1Impl
  have he1 : 1 ≤ K.erImpl 60 := hK.oneBound_7 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.arithmeticOrder.1.le (hK.oneLeLam 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.powBoundInProof_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have finInfLeD : K.S.FamImpl Z ((10 : ℕ) * K.π) := prodMulDistribHprod.1 maxNonnegative_9 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hCasesm : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hInjectiveIdentity_13 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hExpIdentity_41 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realInProof_2) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.realInProof_2 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNle v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realInProof_2) ≤ Real.exp K.realInProof_2 * Real.exp (z γ + K.realInProof_2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.realInProof_2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hMatrixBound
  choose g hg using fun v => prodMulDistribHprod.2.1 α γ (N v) hNeInProof (maxNonnegative_9 γ) (hExpIdentity_41 v)
  obtain ⟨C, hDEqRange, hSLeUniv⟩ := liouvilleInProof_29 K hK Z (K.mvPolynomialIffEval σ) (K.mvPolynomialIffEval σ) α γ a y N g
    (fun v => updateTopUpdate (updateTop α γ (N v))) hloc hNeInProof hilImpl hInjectiveIdentity_13 hNle hFilterGt hrp mulLeAdd.frame
    fun v => ⟨le_trans (hg v) hπ, mulLeAdd.add α γ (N v) hNeInProof hSubalgebraMemArithmetic⟩
  obtain ⟨G, hRangeEqBy_4, hBGtStep⟩ := K.S.bGt.aevalEqAlgebraMap.step C hk2Impl hCasesm
  rw [hDEqRange] at hRangeEqBy_4
  have hOneBound_25 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt_2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt_2.1)
    exact_mod_cast this
  have hDivPosIdentity_2 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hDepGtIdentity := hM.of_prime hRangeEqBy_4 hDivPosIdentity_2
  have hX :
      2 * (K.k * A.D y + logInProof_6 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hFactorialIdentity := hK.valuePos_12
    have h1 : K.k * A.D y + logInProof_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hFilterGt.2.2 hValueEqZero_15.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have sqrtInProof_22 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have memComplSingletonIff : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.powLeF (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.lamBinEntropy_2.2.2
      have hη := hK.levelLeOne
      have hμ := hK.valueNonneg_10
      have hPowEqPowPos_7 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at memComplSingletonIff
      nlinarith [mul_le_mul_of_nonneg_right sqrtInProof_22 hFactorialIdentity.le]
    rw [div_le_iff₀ hDivPosIdentity_2, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hk1' : (1 : ℝ) ≤ K.k := by exact_mod_cast hk1Impl
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.valueNonneg_10 hk1'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hDepGtIdentity hX fun P _ hP m hm hIsLocalRingEqIdeal => ?_
  have hq1Impl : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have differentiableOnEqExp : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1Impl.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hExpEqBy_35 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.realInProof_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prodMulDistribHprod.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNeInProof (maxNonnegative_9 γ) hExpEqBy_35
  refine ⟨g', hg', ?_⟩
  have hy : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.erImpl 60) 100 1 :=
    hL.cardGt_2 a y (K.erImpl 60) 100 hFilterGt hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.idealMvPowerSeries) ≠ (N v : A.idealMvPowerSeries) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hCasesm v]
  have hUnfoldIdentity_3 : varLocalHeight (0 : A.idealMvPowerSeries) ≤ 3 * K.J := by
    have := hNodes_4 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.valuePos_3]
  have h0 := hSLeUniv 0 hUnfoldIdentity_3 (by simpa using hsN 0 le_rfl)
  have hAddNonneg :
      matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.idealMvPowerSeries)) (K.mvPolynomialIffEval σ) = K.mvPolynomialIffEval σ := by
    funext β l
    simp [matrixInProof_31]
  rw [hAddNonneg] at h0
  have d0 := liouvilleInProof_3 K hK Z _ _ _ _ _ _ _ 100 99 1 2 finInfLeD hy h0 (by norm_num) (by norm_num) hcc
  have A0Impl : dist y ((K.k : ℝ≥0)⁻¹ • C.ringHomBound 0) ≤ 4 * K.erImpl 60 := by
    refine distLeMul_26 hk1Impl he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hLogEqBy_29 : varLocalHeight (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.idealMvPowerSeries) ≤ 3 * K.J := by
    have := hNodes_4 _ _ differentiableOnEqExp hu.le
    linarith [hK.valuePos_3]
  have hU := hSLeUniv _ hLogEqBy_29 (hsN _ (by positivity))
  have hgy := hL.carry Z (updateTopUpdate (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (mulLeAdd.add α γ _ hNeInProof hSubalgebraMemArithmetic) hy
  have d1 := liouvilleInProof_3 K hK Z _ _ _ _ _ _ _ 99 99 1 2 finInfLeD hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.ringHomBound (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.idealMvPowerSeries)) ≤ 4 * K.erImpl 60 := by
    refine distLeMul_26 hk1Impl he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuImpl : g' • (A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • y) = (A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.placeEq P.1 g' ((m : ℝ≥0) • y) 0 L2Point.o).1]
    exact congrArg _ (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq g' _ y)
  have hstepImpl := (hBGtStep P.1 m).trans (coeffLeCard hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.idealMvPowerSeries) = ((P.1 : ℕ) : A.idealMvPowerSeries) ^ m := by push_cast; rfl
  have e1 := (distBound_98 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3Impl := (distBound_98 P.1 m y _).trans (mul_le_mul_of_nonneg_left A0Impl (Nat.cast_nonneg m))
  rw [dist_comm] at e3Impl hstepImpl
  rw [hcast] at e1
  have hMulLeMulOfNonnegLeftIdentity_5 := mul_le_mul_of_nonneg_left (hK.mulBoundInProof_6 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.erImpl 60 := mul_nonneg (Nat.cast_nonneg m) (hK.valuePos_4 60).le
  rw [hnuImpl]
  calc _ ≤ _ := dist_triangle4 _
        ((A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.ringHomBound (((P.1 : ℕ) : A.idealMvPowerSeries) ^ m)))
        ((A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.ringHomBound 0)) _
    _ ≤ m * (4 * K.erImpl 60) + m * K.erImpl 60 + m * (4 * K.erImpl 60) := add_le_add (add_le_add e1 hstepImpl) e3Impl
    _ ≤ m * K.erImpl 59 := by linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
