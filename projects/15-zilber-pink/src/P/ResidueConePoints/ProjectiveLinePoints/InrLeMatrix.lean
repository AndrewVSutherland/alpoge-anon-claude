module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix
import P.ResidueConePoints.ProfileSpans.SumLeMatrix
import P.GaloisPrimeEstimates.ParameterInequalities.LogBound
import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi
import P.ResidueConePoints.PrimewiseSpans.InlIdentity
import P.ResidueConePoints.PrimewiseSpans.DistEqCone
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.GaloisPrimeEstimates.ParameterInequalities.ExistsLift
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.SysCoreTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

private theorem resIdentity_38 (w : PairMemDomUpperData) (P : Nat.Primes) (evalFinrankIdentity : FamElimInrDepNilData) :
    w.A.reduceFiltration P (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P) := by
  unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
  rw [resIdentity_7, ArithmeticGaussianGeometry.resIdentity_8 _ _ (submoduleCondition _)]

private theorem coreEqRes (w : PairMemDomUpperData) (P : Nat.Primes) (evalFinrankIdentity : FamElimInrDepNilData) :
    (w.core P).evalEqZero_2 (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.core P).W') = evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P) := by
  unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
  rw [Core.submoduleLocEq]
  congr 1
  exact (w.core P).F _ (submoduleCondition _)

variable (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 lo hi isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)

private theorem inlInrCastPos {A : ArithmeticGaussianGeometry} {y : A.M.F} {r : ℕ} (hy : IsIntegerStepWithin y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : (r : ℝ) ≤ S) : StepLogCondition y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have hdivImpl : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [hdivImpl]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have completionEqZero : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast completionEqZero) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem zModToFunGt {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m]
    {E : σ → MixedSampleSpace → ZMod m} (hE : IsUniformLocal fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    IsUniformLocal fun o α => submoduleZMod_3 E i j' s α o := by
  have h := ArithmeticProofFramework.Ultralimits.CombToNNRealTheory.updateGt hE hij (isUnit_one (M := ZMod m)) s
  simpa only [submoduleZMod_3, one_mul] using h

private theorem topIdentity_51 {K : Type} [Field K] (W : GaussianGeometry K) (evalFinrankIdentity : FamElimInrDepNilData) :
    radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) = radius (evalFinrankIdentity.top W) := by
  have hnt : evalFinrankIdentity.existsCharZeroIsAlgClosed W ⊞₂ evalFinrankIdentity.top W = 0 := LevelLift.topEqZero (W := W) evalFinrankIdentity
  have hsq : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) ^ 2 + radius (evalFinrankIdentity.top W) ^ 2 + 2 * conePairing (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W) = 0 := by
    rw [← powEqMatrix, hnt, valueEqZero_8]; ring
  have hip := matrixLeMul (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W)
  have hgeImpl : -(radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) * radius (evalFinrankIdentity.top W)) ≤ conePairing (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W) := by
    linarith [neg_abs_le (conePairing (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W))]
  have h1 : (radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) - radius (evalFinrankIdentity.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) - radius (evalFinrankIdentity.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem inrIdentity_38 {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) :
    rangeIoi_3 n b = rangeIoi_3 n (fun b' : σ₁ => b (some (.inr b'))) + (rangeIoi_2 n (b none) +
      rangeIoi_3 n (fun a : σ₀ => b (some (.inl a)))) := by
  unfold rangeIoi_3
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

private theorem mulBoundInProof_263 {X S CoeffWeightedHomogeneousComponent T Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (coefficientNormInProof : 1 ≤ T)
    (hΛ : X ^ 80 ≤ Λ) (boundedDegree_138 : CoeffWeightedHomogeneousComponent ≤ 3 * 10 ^ 9 * X ^ 7) : 8 * S * CoeffWeightedHomogeneousComponent ≤ T * Λ := by
  have hClosedBallMembership : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : 8 * S * CoeffWeightedHomogeneousComponent ≤ 8 * S * (3 * 10 ^ 9 * X ^ 7) := mul_le_mul_of_nonneg_left boundedDegree_138 (by positivity)
  have h2 : 8 * S * (3 * 10 ^ 9 * X ^ 7) = 48 * 10 ^ 11 * X ^ 10 := by rw [hS]; ring
  have h3 : (48 * 10 ^ 11 : ℝ) ≤ X ^ 70 := by
    have : (100 : ℝ) ^ 70 ≤ X ^ 70 := pow_le_pow_left₀ (by norm_num) hX 70
    linarith only [this, show (48 * 10 ^ 11 : ℝ) ≤ 100 ^ 70 by norm_num]
  have h4 : 48 * 10 ^ 11 * X ^ 10 ≤ X ^ 80 := by
    have : X ^ 80 = X ^ 70 * X ^ 10 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hValueNonneg_23 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have h5 : Λ ≤ T * Λ := le_mul_of_one_le_left hValueNonneg_23 coefficientNormInProof
  linarith only [h1, h2, h4, hΛ, h5]

private theorem logLePow_54 {X S B T SizedSubringUnivDescPochhammerClass algebraMapIdentity_8 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hDz : SizedSubringUnivDescPochhammerClass ≤ B) (hDy : algebraMapIdentity_8 ≤ 2000 * (T + 1)) (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) :
    SizedSubringUnivDescPochhammerClass + algebraMapIdentity_8 + 2000 * S * Real.log (2 * S / (1 / m)) ≤ 3 * 10 ^ 9 * X ^ 7 := by
  have hClosedBallMembership : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have differentiableOnEqExp : Real.log (2 * S / (1 / m)) ≤ 2 * S * m := by
    have : 2 * S / (1 / m) = 2 * S * m := by field_simp
    rw [this]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
  have h1 : 2000 * S * Real.log (2 * S / (1 / m)) ≤ 2000 * S * (2 * S * (17 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact differentiableOnEqExp.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 : 2000 * S * (2 * S * (17 * X)) = 2720 * 10 ^ 6 * X ^ 7 := by rw [hS]; ring
  have hX1 : X ≤ X ^ 7 := by
    have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith only [hX])
    calc X = X * 1 := by ring
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_left this hClosedBallMembership
      _ = X ^ 7 := by ring
  have hPowEqPowLtOne_2 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ (by linarith only [hX])
  linarith only [h1, h2, hX1, hPowEqPowLtOne_2, hDz, hDy, hB, hT]

theorem inrLeMatrix (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, MeasurableCondition n (b α))
    (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (he₁ : e₁ ≤ matrixInProof_20)
    (hMatrixLeR : matrixInProof_20 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8)
    (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) (hV : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (hτ : 0 ≤ τ) (hLe_10 : τ ≤ matrixInProof_981) (hCardBound_5 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * matrixInProof_981 ≤ 1 / 2)
    (hc : Function.Injective c) (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    ∀ evalFinrankIdentity : FamElimInrDepNilData, radius (evalFinrankIdentity.top w.A.toGaussianGeometry) ^ 2 ≤ 3 * T → ∀ v,
      -(rangeIoi_3 n (fun b' : σ₁ => b (some (.inr b'))) + (rangeIoi_2 n (b none) +
        rangeIoi_3 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        conePairing (D.z v) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
  intro evalFinrankIdentity htop v
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith only [hT]
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hLe_85 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk3]) hε0.le
      linarith only [h5, hε]
  have hOneLeMatrix : 1 ≤ matrixInProof_20 := by linarith only [hMatrixBound_4]
  have hR1 : 1 ≤ R := by linarith only [hMatrixLeR, show 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 by positivity]
  have hnN : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = radius (evalFinrankIdentity.top w.A.toGaussianGeometry) := topIdentity_51 _ evalFinrankIdentity
  have hValueNonnegIdentity_4 : 0 ≤ radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := valueNonneg _
  have hPowIdentity_142 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have hByIdentity_56 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ≤ T := by
    have realInProof_81 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ hValueNonnegIdentity_4 (by linarith only [hT]) two_ne_zero).1 (hPowIdentity_142.trans realInProof_81)
  have hMatrixEqCoefficientNorm : 1 ≤ matrixInProof_20 * T := by nlinarith only [hOneLeMatrix, coefficientNormInProof]
  have hMatrixEqBy_5 : matrixInProof_20 * T ≤ R := by
    have : matrixInProof_20 * T ≤ (matrixInProof_20 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [hMatrixEqCoefficientNorm]) hMatrixEqCoefficientNorm
    linarith only [this, hMatrixLeR, show (matrixInProof_20 * T) ^ 2 = matrixInProof_20 ^ 2 * T ^ 2 by ring]
  have hLogLeR_2 : radius (D.z v) ≤ 2 * R := by
    obtain ⟨P₀, hConj_17, hP₀⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (hlab v) (lt_of_le_of_lt hLe_85 (by norm_num))
    obtain ⟨E₀, distInProof_12⟩ := submoduleZMod_7 P₀ hConj_17
    have h7 := ω.naturalInProof P₀ hConj_17
    have hd := hP₀ E₀ distInProof_12
    have hU := zModToFunGt distInProof_12.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))
    have hnl := w.sqrtBound_2 P₀ h7 hb (ϱ := matrixInProof_20.toNNReal)
      (fun α μ _ => by simpa using Real.toNNReal_le_toNNReal (hMatrixBound_2 α 0 μ)) hU
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log P₀) ≤ T := by
      have hAlgebraMapNeZero : 0 ≤ (n : ℝ) * Real.log P₀ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P₀.2.one_lt.le))
      have hprodImpl : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log P₀ ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hcard (hn P₀ hConj_17) hAlgebraMapNeZero (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt hprodImpl
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hMatrixIdentity_27 : ((matrixInProof_20.toNNReal : ℝ≥0) : ℝ) = matrixInProof_20 := Real.coe_toNNReal _ (by linarith only [hOneLeMatrix])
    rw [hMatrixIdentity_27] at hnl
    have hInrIdentity_6 : radius (w.lNeCard P₀ n b (submoduleZMod_3 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n)))) ≤ matrixInProof_20 * T :=
      hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hOneLeMatrix]))
    have htriImpl : radius (w.A.reduceFiltration P₀ (D.z v)) ≤ e₁ + matrixInProof_20 * T := by
      generalize w.lNeCard P₀ n b (submoduleZMod_3 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))) = L
        at hd hInrIdentity_6
      have h1 := dist_triangle (w.A.reduceFiltration P₀ (D.z v)) L 0
      have e1 : radius (w.A.reduceFiltration P₀ (D.z v)) = dist (w.A.reduceFiltration P₀ (D.z v)) 0 := rfl
      have e2 : radius L = dist L 0 := rfl
      rw [e1]
      linarith only [h1, hd, hInrIdentity_6, e2]
    rw [ArithmeticGaussianGeometry.resIdentity_3] at htriImpl
    linarith only [htriImpl, he₁, hOneLeMatrix, coefficientNormInProof, hMatrixEqBy_5, show matrixInProof_20 ≤ matrixInProof_20 * T from le_mul_of_one_le_right (by linarith only [hOneLeMatrix]) coefficientNormInProof]
  set X : ℝ := R + B + T + 100 with hAlgebraMapEqEval
  have hB0 : 0 ≤ B := le_trans (w.d.valueNonneg_4 (hfin v)) (hD v)
  have hPowLtPowIffRight : 100 ≤ X := by linarith only [hAlgebraMapEqEval, hR1, hB0, hT]
  have hClosedBallMembership : 0 < X := by linarith only [hPowLtPowIffRight]
  set e' : ℝ := 1 / (16 * X) with castSuccInProof_5
  have he'0 : 0 < e' := by positivity
  have cardInProof_134 : e' ≤ 1 := by
    rw [castSuccInProof_5, div_le_one (by positivity)]; linarith only [hPowLtPowIffRight]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have realInProof_58 : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have hIndexEqMulLeMulLeft : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, hPowLtPowIffRight]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [realInProof_58, hPowLtPowIffRight])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with hAddIdentity_8
  have hValueNonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) realInProof_58
  set S : ℝ := 200 * X ^ 3 with hSdef
  have varsX : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [hPowLtPowIffRight])
    nlinarith only [this, hClosedBallMembership]
  have hLamMembership := algebraMapInProof_14 w evalFinrankIdentity coefficientNormInProof he'0 cardInProof_134 hByIdentity_56
  obtain ⟨y, xEqZero, subringIdentity_57, hDy, hdy, -⟩ := w.heightLeDist hLamMembership hValueNonneg
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [castSuccInProof_5]; field_simp; ring
    have isometryInProof_8 : T ≤ X := by linarith only [hAlgebraMapEqEval, hR1, hB0]
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) isometryInProof_8 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hPowLtPowIffRight])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hPowLtPowIffRight])
    rw [h1, hSdef]
    nlinarith only [h2, h3, h4, hClosedBallMembership]
  have hRes : StepLogCondition y δ S := unfoldTopUnique subringIdentity_57 hyS
  have mulRightInProof : StepLogCondition (D.z v) δ S := by
    rw [hAddIdentity_8]
    refine inlInrCastPos (D.int v) hm1 ?_
    linarith only [hR v, hAlgebraMapEqEval, hB0, hT, varsX, hSdef]
  have hSBound_5 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hPowLtPowIffRight])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hPowLtPowIffRight])
    linarith only [h3, h4, hSdef]
  obtain ⟨-, hMatrixZModDet, -⟩ := w.logBound_41 hValueNonneg hSBound_5 (hfin v) xEqZero mulRightInProof hRes
  set CoeffWeightedHomogeneousComponent : ℝ := w.d.D (D.z v) + w.d.D y + 2000 * S * Real.log (2 * S / δ) with renameInl_11
  have hK0 : 0 < T / (4 * S) := by positivity
  have hmkImpl := ω.mulGt (fun P => w.A.scalarColumnImage P (D.z v) y) (fun P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P _ _) hK0 (hMatrixZModDet ω.S)
  have boundedDegree_138 : CoeffWeightedHomogeneousComponent ≤ 3 * 10 ^ 9 * X ^ 7 := by
    have isometryInProof_8 : T ≤ X := by linarith only [hAlgebraMapEqEval, hR1, hB0]
    have hBX : B ≤ X := by linarith only [hAlgebraMapEqEval, hR1, hT]
    have := logLePow_54 (m := (m : ℝ)) hPowLtPowIffRight hSdef hBX isometryInProof_8 (hD v) hDy (by exact_mod_cast hm1) hIndexEqMulLeMulLeft
    exact this
  have hWithTopIdentity_2 : X ^ 80 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hClosedBallMembership.le ?_ 80) hΛ
    nlinarith only [hClosedBallMembership, hk3]
  have h8Impl := mulBoundInProof_263 hPowLtPowIffRight hSdef coefficientNormInProof hWithTopIdentity_2 boundedDegree_138
  have hSmoothHypersurfacesEqIdx : CoeffWeightedHomogeneousComponent / (T / (4 * S) * ω.Λ) ≤ 1 / 2 := by
    have hValueNonneg_23 : 0 < ω.Λ := ω.hValuePos_5
    have hMulEqLtOfLtOfLe : 0 < T / (4 * S) * ω.Λ := by positivity
    rw [div_le_iff₀ hMulEqLtOfLtOfLe]
    have e : 1 / 2 * (T / (4 * S) * ω.Λ) = T * ω.Λ / (8 * S) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [h8Impl, show CoeffWeightedHomogeneousComponent * (8 * S) = 8 * S * CoeffWeightedHomogeneousComponent by ring]
  obtain ⟨P, errInProof_14, hRes_6, hColIdentity⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (hlab v) hmkImpl) (by linarith only [hSmoothHypersurfacesEqIdx, hLe_85])
  obtain ⟨E, hE⟩ := submoduleZMod_7 P errInProof_14
  have h7 := ω.naturalInProof P errInProof_14
  have hd := hRes_6 E hE
  have hLeTransIdentity_2 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hU := zModToFunGt hE.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P : ℕ) ^ n))
  have hneg := Cone.sumLeMatrix (w.sys P h7) hb hU evalFinrankIdentity
  have hENNRealGt : ∑ α, Cone.eNNRealLeMetric P n (b α) = rangeIoi_3 n b := by
    have := (rangeIoiIdentity w.fueterPolyaConjectureStatement b hb (fun α m μ h =>
      ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (realInProof_4 P errInProof_14)⟩)).2
    exact this
  have hMatrixInr : conePairing (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))))
      (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≥ -rangeIoi_3 n b := by
    rw [w.coreIdentity P h7, ← coreEqRes w P evalFinrankIdentity, ((w.core P).isometryDistEqEq_2 _ _).1, ← hENNRealGt]
    exact hneg
  generalize w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))) = L at hd hMatrixInr
  have hResIdentity_5 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) = radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    rw [← resIdentity_38, ArithmeticGaussianGeometry.resIdentity_3]
  have hnz : radius (w.A.reduceFiltration P (D.z v)) = radius (D.z v) := ArithmeticGaussianGeometry.resIdentity_3 _ _
  have h2 := matrixLeDist_2 (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) (w.A.reduceFiltration P (D.z v)) L
  have h3 := (ArakelovDegree.distLeScalarColumnImage w.d hValueNonneg (hfin v) xEqZero mulRightInProof hRes P).2
  have h4 := matrixLeDist_2 (w.A.reduceFiltration P (D.z v)) (w.A.reduceFiltration P y) (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P))
  have h5 := matrixLeDist_2 (D.z v) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) y
  have hdr : dist (w.A.reduceFiltration P y) (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≤ dist y (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    rw [← resIdentity_38]; exact w.distBound_9 P _ _
  have hdist : dist y (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, castSuccInProof_5]
  have maxNonnegative_9 : radius (D.z v) ≤ 2 * X := by linarith only [hLogLeR_2, hAlgebraMapEqEval, hB0, hT]
  have hA : radius (D.z v) * dist y (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ≤ 3 / 8 := by
    have := mul_le_mul maxNonnegative_9 hdist dist_nonneg (by linarith only [hClosedBallMembership])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hB : e₁ * radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ≤ e₁ * T := mul_le_mul_of_nonneg_left hByIdentity_56 hLeTransIdentity_2
  have hC : 4 * S * w.A.scalarColumnImage P (D.z v) y < T := by
    have hS0 : 0 < 4 * S := by positivity
    have := (lt_div_iff₀ hS0).1 (by simpa [mul_comm] using hColIdentity)
    linarith only [this, show w.A.scalarColumnImage P (D.z v) y * (4 * S) = 4 * S * w.A.scalarColumnImage P (D.z v) y by ring]
  have hD1 : dist (w.A.reduceFiltration P (D.z v)) L ≤ e₁ := hd
  have hB' : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) * dist (w.A.reduceFiltration P (D.z v)) L ≤ e₁ * radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    rw [hResIdentity_5, mul_comm]; exact mul_le_mul_of_nonneg_right hD1 hValueNonnegIdentity_4
  have hA' : radius (w.A.reduceFiltration P (D.z v)) * dist (w.A.reduceFiltration P y) (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≤ 3 / 8 := by
    rw [hnz]; exact (mul_le_mul_of_nonneg_left hdr (valueNonneg _)).trans hA
  have hAEqLeTrans : radius (D.z v) * dist (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  rw [matrixIdentity (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) (w.A.reduceFiltration P (D.z v)), matrixIdentity (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) L] at h2
  rw [← inrIdentity_38]
  have h2' := (abs_le.1 h2).1
  have h4Impl := (abs_le.1 h4).1
  have h5' := (abs_le.1 h5).1
  have hTe : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [hLeTransIdentity_2, coefficientNormInProof]
  linarith only [hMatrixInr, h2', h3, h4Impl, h5', hA', hAEqLeTrans, hB, hB', hC, hTe]

end ZeroFreeHalfPlane.SysCoreTheory_2
