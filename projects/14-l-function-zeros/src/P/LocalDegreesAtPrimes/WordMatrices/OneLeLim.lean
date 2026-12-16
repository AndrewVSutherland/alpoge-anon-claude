module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
public import P.LocalDegreesAtPrimes.WordMatrices.LimAddPowLe
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem expLog_9 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  have hx' : 0 < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  rw [Rat.cast_zpow, abs_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos hx' i)]

def matrixInProof_626 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem matrixExp_2 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    StepLogCondition_2 (matrixInProof_626 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun k _ => by
  have hx₀ : x ≠ 0 := abs_pos.1 (one_pos.trans_le hx)
  have hL : 0 ≤ Real.log |(x : ℝ)| := Real.log_nonneg (by exact_mod_cast hx)
  simp only [matrixInProof_626, Matrix.of_apply]
  split_ifs with h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Rat.cast_mul, abs_mul, expLog_9 hx₀, abs_of_pos hN',
      show Real.log N - a * Real.log |(x : ℝ)| = Real.log N + -a * Real.log |(x : ℝ)| by ring,
      Real.exp_add, Real.exp_log hN']
    gcongr
    have ha : a ≤ ((((k : ℕ) : ℤ) - r : ℤ) : ℝ) := by
      rw [h]
      exact (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_right ha hL
    push_cast at this ha ⊢
    linarith
  · rw [Rat.cast_zero, abs_zero]
    positivity

theorem nullConditionMatrix_4 {z : A.M.F} {r : ℕ} (hz : BinaryForms.IsIntegerStepWithin z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    NullCondition (matrixInProof_626 x r a N) S (N • 1) (subInProof_37 z r) (matrixInProof_110 x r) := by
  rcases le_or_gt ⌈a⌉ (r : ℤ) with ha | ha
  swap
  ·
    have hbot : S ≤ ⊥ := by
      refine hS.trans (le_of_eq ?_)
      rw [hz.1 a]
      refine le_bot_iff.1 ((z.anti ?_).trans hz.2.2.le)
      exact_mod_cast Int.add_one_le_iff.2 ha
    exact nullConditionIffSub.2 ⟨SubmoduleSystem.Sub.comapSubmoduleIff.2 (hbot.trans bot_le), hbot.trans bot_le⟩
  refine nullConditionIffSub.2 ⟨?_, ?_⟩
  · rw [subInProof_37, BinaryForms.piSubspace]
    refine le_iInf fun j => ?_
    rw [SubmoduleSystem.Sub.comapSubmoduleIff]
    erw [SubmoduleSystem.Sub.comapEqV]
    have e : @HMul.hMul (Matrix Unit (Fin (2 * r + 1)) ℚ) (Matrix (Fin (2 * r + 1)) Unit ℚ) (Matrix Unit Unit ℚ) _
        (fun _ i => @ite ℚ (i = j) (Classical.propDecidable _) 1 0) (matrixInProof_626 x r a N) =
        (if ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) then N * x ^ (-(((j : ℕ) : ℤ) - r)) else 0) • 1 := by
      ext u v
      erw [Matrix.mul_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [matrixInProof_626]
    rw [e]
    split_ifs with hj
    ·
      have hle : z.step a ≤ z.step (((j : ℕ) : ℝ) - r) := by
        have key : ((j : ℕ) : ℝ) - r = ((max ⌈a⌉ (-(r : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hj
        rcases le_total (-(r : ℤ)) ⌈a⌉ with h1 | h1
        · rw [key, max_eq_left h1, ← hz.1 a]
        · rw [key, max_eq_right h1, Int.cast_neg, Int.cast_natCast, hz.2.1]
          exact le_top
      refine SubmoduleSystem.Sub.xMembership_4.2 fun y hy => ?_
      rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, actIdentity, arithmeticActionEqEval]
      exact (z.step _).1.smul_mem _ (SubmoduleSystem.Sub.xMembership_4.1 (hS.trans hle) y hy)
    · rw [zero_smul, SubmoduleSystem.Sub.comapSubmoduleEqTop]
      exact le_top
  · have e : matrixInProof_110 x r * matrixInProof_626 x r a N = N • 1 := by
      ext u v
      have hi : (((max ⌈a⌉ (-(r : ℤ)) + r).toNat : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(max ⌈a⌉ (-(r : ℤ)) + r).toNat, by omega⟩]
      · simp only [matrixInProof_110, matrixInProof_626, Matrix.of_apply, hi, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hx), mul_one]
      · intro i _ hNeInProof
        simp only [matrixInProof_626, Matrix.of_apply]
        rw [ite_eq_right fun h => hNeInProof (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    rw [e, sub_self, SubmoduleSystem.Sub.comapSubmoduleEqTop]
    exact le_top

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem filterConditionGtAdd (hl : σ.FilterCondition_3 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.FilterCondition_3 fun J => 2 * r J + 1 :=
  (((hl.algebraMapInProof_6 c).algebraMapInProof_6 2).add (UltrafilterFilterAtTopExpNonnegData.filterConditionGtOne σ)).mono fun J => by
    have := hr J
    omega

theorem existsFilterExp_2 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (matrixInProof_110 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (|ξ| + 1), ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one ξ)), σ.atTopInProof] with J hJImpl hu _ i
  have hL : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  rw [div_lt_iff₀ hu] at hJImpl
  show |((x J ^ (((i : ℕ) : ℤ) - r J) : ℚ) : ℝ)| ≤ _
  rw [expLog_9 (abs_pos.1 (one_pos.trans_le (h₁ J)))]
  refine Real.exp_le_exp.2 ?_
  have hi : (((i : ℕ) : ℤ) - r J : ℝ) ≤ r J := by
    have : ((i : ℕ) : ℝ) ≤ 2 * r J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    push_cast
    linarith
  have hrc : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  have hξ : ξ + 1 ≤ |ξ| + 1 := by linarith [le_abs_self ξ]
  push_cast
  calc (((i : ℕ) : ℝ) - r J) * Real.log |(x J : ℝ)| ≤ r J * Real.log |(x J : ℝ)| :=
        mul_le_mul_of_nonneg_right hi hL
    _ ≤ c * (lam J * Real.log |(x J : ℝ)|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrc hL
    _ ≤ c * ((|ξ| + 1) * σ.u J) :=
        mul_le_mul_of_nonneg_left (hJImpl.le.trans (mul_le_mul_of_nonneg_right hξ hu.le)) c.cast_nonneg
    _ = c * (|ξ| + 1) * σ.u J := by ring

structure LamFilterConditionFinOneLeData (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  crossProductInProof : σ.FilterCondition_3 lam
  fin : ∀ J, A.IsFiniteStepGenerated (z J)
  int : ∀ J, BinaryForms.IsIntegerStepWithin (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace LamFilterConditionFinOneLeData
variable (h : LamFilterConditionFinOneLeData σ lam c z r x ξ)
def subInProof_69 : SubMatrixWordWordData A σ :=
  ⟨fun J => 2 * r J + 1, fun J => subInProof_37 (z J) (r J), fun J => matrixInProof_110 (x J) (r J),
    fun J => rootSub (h.fin J) _, filterConditionGtAdd h.crossProductInProof h.range, existsFilterExp_2 h.range h.one_le h.lim⟩

theorem mulBoundInProof_81 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.IsStepGenerated (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvPolynomialPolynomial_2 (ξ * b) (intermediateFieldGt S hS) ≤ h.subInProof_69 := by
  rw [belowIff_8]
  refine ⟨fun J => matrixInProof_626 (x J) (r J) (b * lam J) (expInProof_19 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => nullConditionMatrix_4 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim : Tendsto (fun J => Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J))
      σ.𝒰 (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.tendstoGtHyperfilter).add
      (((tendsto_const_nhds (x := ξ)).sub h.lim).const_mul b)
    rwa [sub_self, mul_zero, add_zero] at this
  filter_upwards [lim.eventually (gt_mem_nhds hε), σ.atTopInProof] with J hJImpl hu k i
  refine (matrixExp_2 (h.one_le J) _ _ (valuePos_42 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  have hN := (abs_le.1 (logBound_154 hu.le (ξ * b))).2
  have e : (Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J)) * σ.u J =
      Real.log 2 + b * (ξ * σ.u J - lam J * Real.log |(x J : ℝ)|) := by
    field_simp
  have key := mul_lt_mul_of_pos_right hJImpl hu
  rw [e] at key
  linarith

theorem mulBoundInProof_185 : mvPolynomialPolynomial_2 (ξ * -c) o ≤ h.subInProof_69 :=
  h.mulBoundInProof_81 (-c) (fun _ => subInProof_24) fun J => by
    rw [← (h.int J).2.1]
    refine (z J).anti ?_
    have : (r J : ℝ) ≤ c * lam J := by exact_mod_cast h.range J
    linarith

theorem mulNegMulBound : h.subInProof_69.WordCondition := ⟨ξ * c, by rw [← mul_neg]; exact h.mulBoundInProof_185⟩

theorem integralIdentityLeEvalDistinct {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).firstMoment * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toLatticeSystem.logIndex (R.U h.subInProof_69) ≤ μ := by
  obtain ⟨C, C0, hC⟩ := d.oneLeLog_4
  have bound : ∀ J, |C * (r J : ℝ) ^ 2 * Real.log (2 * r J)| ≤
      C * (((2 * r J + 1 : ℕ) : ℝ) * lamBinEntropy (2 * r J + 1)) := fun J => by
    have l₀ : 0 ≤ Real.log (2 * (r J : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * r J)
    have hm : (r J : ℝ) ≤ ((2 * r J + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(r J).cast_nonneg (α := ℝ)]
    have l₁ : Real.log (2 * (r J : ℝ)) ≤ Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (r J) with e | e
      · rw [e, Nat.cast_zero, mul_zero, Real.log_zero]
        exact Real.log_nonneg (by push_cast; linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg C0 (sq_nonneg _)) l₀), mul_assoc, lamBinEntropy]
    refine mul_le_mul_of_nonneg_left ?_ C0
    calc (r J : ℝ) ^ 2 * Real.log (2 * r J)
        ≤ ((2 * r J + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have lim := hμ.add ((filterConditionGtAdd h.crossProductInProof h.range).tendstoGt_6 (.of_forall bound))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto ((h.mulNegMulBound.U R).2.2) lim ?_
  filter_upwards [σ.atTopInProof] with J hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hC _ _ _ (h.fin J) (h.int J) (h.one_le J)) hu.le
end LamFilterConditionFinOneLeData

end SubMatrixWordWordData
end ArithmeticProofFramework
