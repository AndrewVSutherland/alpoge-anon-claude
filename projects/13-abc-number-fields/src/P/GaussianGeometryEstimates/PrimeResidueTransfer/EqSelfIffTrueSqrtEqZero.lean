import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.EqSelfIffTrueSqrtEqZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma unfoldIfPosEq (κ : ℝ) (x y : σ × Fin n) : cardEqT σ n κ x y = cardEqT σ n κ y x := by
  unfold cardEqT
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma unfoldSumCommEq (S : PrimesPminLogPminData d n) (a b : σ × Fin n → ℝ) : singleIdentityLeD S a b = singleIdentityLeD S b a := by
  unfold singleIdentityLeD
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [unfoldIfPosEq]; ring

lemma subEqAdd (S : PrimesPminLogPminData d n) (a b : σ × Fin n → ℝ) :
    singleIdentityLeD S (fun x => a x - b x) (fun x => a x - b x) = singleIdentityLeD S a a + singleIdentityLeD S b b - 2 * singleIdentityLeD S a b := by
  have h : singleIdentityLeD S (fun x => a x - b x) (fun x => a x - b x) =
      singleIdentityLeD S a a - singleIdentityLeD S a b - singleIdentityLeD S b a + singleIdentityLeD S b b := by
    simp only [singleIdentityLeD, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]; ring

lemma matrixEqPow {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : RadialMetricAction.conePairing x x = RadialMetricAction.radius x ^ 2 := by
  unfold RadialMetricAction.conePairing; rw [dist_self]; ring

theorem gramInProof_4 : PrimesSubmoduleCondition := by
  intro A d n S σ _ _ P E a b hP hU
  have hZImpl := S.lamInProof_3 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      RadialMetricAction.conePairing (S.ζ P E u) (S.ζ P E v) = singleIdentityLeD S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => hZImpl.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      RadialMetricAction.radius (S.ζ P E u) ^ 2 = singleIdentityLeD S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, matrixEqPow]
  have hs := subEqAdd S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = singleIdentityLeD S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold RadialMetricAction.conePairing; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold valuationLtOne; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold valuationLtOne
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold RadialMetricAction.radius; exact dist_nonneg)]

lemma row (S : PrimesPminLogPminData d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma multiplicativeIff (S : PrimesPminLogPminData d n) (c : σ × Fin n → ℝ) :
    singleIdentityLeD S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : singleIdentityLeD S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold singleIdentityLeD
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold cardEqT
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgleImpl : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleImpl ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleImpl hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem keyUnfold : ArithmeticInlConditionCondition := by
  intro A d n S σ _ _ a b
  have key := multiplicativeIff S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valuationLtOne
  by_cases h0 : 0 ≤ singleIdentityLeD S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem gramKeyUnfold : HeightTransferCondition_31 := fun _ _ => gramInProof_4
theorem keyUnfold_2 : HeightTransferCondition_35 := fun _ _ => keyUnfold

end Arithmetic.E.InlCondition.filterInProof.EqSelfIffTrueSqrtEqZeroTheory
