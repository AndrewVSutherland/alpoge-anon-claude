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
  S.valuationLePow_3.hDistIdentity_3 _ z valuationSubringEqOne.1 ▸ S.valuationLePow_3.subLeDist_12 valuationSubringEqOne.1 x x' (S.valuationLePow_3.ν (P₀ R) z)

theorem mulIdentity_329 (t : ℝ≥0) (x z : S.X) : S.indepCondition (t • x) z = t * S.indepCondition x z :=
  S.valuationLePow_3.natAbsEqMul _ t x _ valuationSubringEqOne.1

theorem tendstoGtLam_6 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  refine (zero_add β ▸ (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (.of_forall h)).add_const β).congr' ?_
  filter_upwards [TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hi
  field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']; ring

theorem matrixBound_70 (h : S.IntegralIdentityLogCondition y) {ϱ : ℝ} (hLamBound_3 : 0 < ϱ) (word : ∀ i, S.A.IsStepGenerated (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) :
    S.matrixInProof_24 T ∧ -(ϱ * S.ringHomEqSupport T) ≤ S.ht y := by
  obtain ⟨C, hC⟩ := h.height.bound
  have ev := (TransIsBigOCeilLtAddOneTheory.lamBound_3 S).and (TransIsBigOCeilLtAddOneTheory.oneBound_6 R)
  have tm : S.matrixInProof_24 T := ⟨word, C / ϱ, by
    filter_upwards [hC, ev] with i hi ⟨hl, hJImpl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (S.lam i : ℝ) ^ 2 * R.J i)
      (by positivity), neg_le, div_mul_eq_mul_div, le_div_iff₀ hLamBound_3] at *
    nlinarith [(le i).trans ((le_abs_self _).trans hi)]⟩
  refine ⟨tm, le_of_tendsto_of_tendsto (tm.tendstoGtDeg.const_mul ϱ).neg h.tendstoBound_3.1 ?_⟩
  filter_upwards [ev] with i ⟨hl, hJImpl⟩
  rw [le_div_iff₀ (by positivity)]
  convert le i using 1; field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']

theorem distLeStep_3 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0}
    (hm : S.InlCondition (fun i => midNatAbs (a i) (k i) (y i)) inlInProof.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.matrixInProof_24 fun i => (y i).step (j i)) :
    dist inlInProof (ϱ • S.isAlgClosedIsLocalRing fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.idealInclusion fun i => (y i).step (a i)) -
        val (S.idealInclusion fun i => (y i).step (a i + k i))) := by
  have hvImpl := ((S.hyperfilterNeMul.tendstoGtAtTop_8 fun i => (y i).step (a i)).sub
    (S.hyperfilterNeMul.tendstoGtAtTop_8 fun i => (y i).step (a i + k i : ℝ))).sqrt
  have lim := ((tendstoGtLam_6 hk).mul hvImpl).add (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (c := 1)
    (.of_forall fun _ => abs_one.le))
  refine le_of_tendsto_of_tendsto (tendstoGtDist_8 hm tm.inlCondition_3 ϱ) (by rwa [add_zero] at lim) ?_
  filter_upwards [TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hl
  have hb := distLeStep_4 (a i) (k i) (y i) (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 _) (j := j i)
    (by exact_mod_cast (hj i).1) (by rw [NNReal.coe_natCast]; exact_mod_cast (hj i).2)
    (ϱ * S.lam i)
  simp only [lamNatAbs, L2Filtration.natAbsIdentity_6 (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 _), L2Filtration.eqOrNeFieldSimpEq, smul_smul] at hb ⊢
  push_cast at hb ⊢; rw [div_mul_eq_mul_div, ← add_div]
  gcongr; linarith [hk i]

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
