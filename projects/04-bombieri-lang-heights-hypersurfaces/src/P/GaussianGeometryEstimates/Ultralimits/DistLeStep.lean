module

public import P.GaussianGeometryEstimates.Ultralimits.FilterLamCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.GaussianGeometryEstimates.Ultralimits.DistBound2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
open RadialMetricAction L2Filtration IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x inlInProof z : S.X} {y : ℕ → S.A.M.F} {T : S.subalgebraInProof_3}

theorem subLeDist_19 (x x' z : S.X) : S.indepCondition x z - S.indepCondition x' z ≤ dist x x' * Ultralimits.idealEqLog z :=
  (S.valuationLePow_3.subLeDist_12 valuationSubringEqOne.1 x x' _).trans_eq (congrArg _ (S.valuationLePow_3.hDistIdentity_3 _ z valuationSubringEqOne.1))

theorem mulIdentity_329 (t : ℝ≥0) (x z : S.X) : S.indepCondition (t • x) z = t * S.indepCondition x z := S.valuationLePow_3.natAbsEqMul _ t x _ valuationSubringEqOne.1

theorem tendstoGtLam_6 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.lamBound_3.mono fun i hi => ?_)
  field_simp
  ring

theorem matrixBound_70 (h : S.IntegralIdentityLogCondition y) {ϱ : ℝ} (hLamBound_3 : 0 < ϱ) (word : ∀ i, S.A.IsStepGenerated (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.matrixInProof_24 T ∧ -(ϱ * S.ringHomEqSupport T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.lamBound_3, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.matrixInProof_24 T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (IntegralIdentityLogCondition.tendstoBound_3 h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ hLamBound_3]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendstoGtDeg.const_mul ϱ).neg (IntegralIdentityLogCondition.tendstoBound_3 h).1
    (quot.mono fun _ => And.right)⟩

theorem distLeStep_3 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.InlCondition (fun i => midNatAbs (a i) (k i) (y i)) inlInProof.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.matrixInProof_24 fun i => (y i).step (j i)) :
    dist inlInProof (ϱ • S.isAlgClosedIsLocalRing fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.idealInclusion fun i => (y i).step (a i)) - val (S.idealInclusion fun i => (y i).step (a i + k i))) := by
  have bound := ((tendstoGtLam_6 hk).mul ((S.hyperfilterNeMul.tendstoGtAtTop_8 fun i => (y i).step (a i)).sub
    (S.hyperfilterNeMul.tendstoGtAtTop_8 fun i => (y i).step (a i + k i))).sqrt).add
    (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_8 hm tm.inlCondition_3 ϱ) bound fun i => ?_
  rw [lamNatAbs, natAbsIdentity_6 (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A), ← eqOrNeFieldSimpEq, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((distLeStep_4 _ _ _ (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
