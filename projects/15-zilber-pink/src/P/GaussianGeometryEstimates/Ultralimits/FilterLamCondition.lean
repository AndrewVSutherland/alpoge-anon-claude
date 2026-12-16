module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.Shift
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
open RadialMetricAction L2Filtration IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def FilterLamCondition (S : IndepCondition R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.LowStepFtopData (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem filterUpwardsLamBound_2 (h : S.InlCondition y x.1) : FilterLamCondition S y := by
  intro ε hε
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', h', hlab⟩ := Set.mem_iUnion.1 hx'
  have hlim := (IndepCondition.InlCondition.tendstoGtDist h h').eventually (gt_mem_nhds hd)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hlim, hlab, TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hi hl h1
  refine ⟨y' i, hl.existsComputableEffectiveCase.mono ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ a * S.lam i by positivity)
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at hi
    exact hi.le

theorem filterIdentity_2 (h : S.IntegralIdentityLogCondition y) (ht : FilterLamCondition S y) : ∃ x : S.X, S.InlCondition y x.1 := by
  obtain ⟨c, hc⟩ := ht 1 one_pos
  obtain ⟨x, hx⟩ := IndepCondition.IntegralIdentityLogCondition.idealBound_2 h ⟨(c : ℝ) + 1, by
    filter_upwards [hc] with i ⟨v, hvImpl, hd⟩
    have e : RadialMetricAction.radius (y i) ≤ dist (y i) v + RadialMetricAction.radius v := dist_triangle _ _ _
    have := hvImpl.filterLeB (by positivity) (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A).le
    nlinarith⟩
  refine ⟨(⟨x, IndepCondition.InlCondition.powDvdIdeal hx fun ε hε => ?_⟩ : S.lamInProof), hx⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (by positivity)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i ⟨v, hvImpl, hd⟩
  have := distBound_41 (r := c * (S.lam i : ℝ≥0)) (by push_cast; exact hvImpl) (y i)
  linarith

theorem xIdentity_120 (h : S.InlCondition y x.1) (h' : S.InlCondition y x'.1) : x = x' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  exact Subtype.ext (hp.trans hp'.symm)

theorem tendstoGtDist_8 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).shiftByNegFirstMoment (t • (y' i).shiftByNegFirstMoment) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := by
  obtain ⟨z, hz, -, hd, -⟩ := h'.smul t
  have e₀ : Tendsto (fun i => dist (y i) (z i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := h.tendstoGtDist hz
  have e₃ : Tendsto (fun i => (2 : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (c := 2) (Eventually.of_forall fun _ => by norm_num)
  have e : Tendsto (fun i => (dist (y i) (y i).shiftByNegFirstMoment + t * dist (y' i) (y' i).shiftByNegFirstMoment + 2) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    have := (h.tendstoGtLam.2.2.add (h'.tendstoGtLam.2.2.const_mul (t : ℝ))).add e₃
    simp only [mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    ring
  have key : ∀ i, |dist (y i).shiftByNegFirstMoment (t • (y' i).shiftByNegFirstMoment) - dist (y i) (z i)| ≤
      dist (y i) (y i).shiftByNegFirstMoment + t * dist (y' i) (y' i).shiftByNegFirstMoment + 2 := fun i => by
    have h₁ := dist_dist_dist_le (y i).shiftByNegFirstMoment (t • (y' i).shiftByNegFirstMoment) (y i) (z i)
    have h₂ := dist_triangle (t • (y' i).shiftByNegFirstMoment) (t • y' i) (z i)
    rw [RadialMetricAction.dist_smul_eq_mul, dist_comm (y' i).shiftByNegFirstMoment] at h₂
    rw [Real.dist_eq] at h₁
    linarith [hd i, dist_comm (y i).shiftByNegFirstMoment (y i), dist_comm (y' i).shiftByNegFirstMoment (y' i),
      dist_comm (t • y' i) (z i)]
  have d : Tendsto (fun i => (dist (y i).shiftByNegFirstMoment (t • (y' i).shiftByNegFirstMoment) - dist (y i) (z i)) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) e
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key i) (Nat.cast_nonneg _)
  simpa [sub_div] using e₀.add d

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem addEqFilter_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound (c : ℝ) (hk.mono fun i hi => ?_)).trans
    (TransIsBigOCeilLtAddOneTheory.lamEqFilter S)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  exact hi

private theorem filterIdentity_10 (h : S.IntegralIdentityLogCondition y) (fin : ∀ i, S.A.IsFiniteStepGenerated (y' i))
    (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  refine (Asymptotics.isBigO_of_le _ fun i => ?_).trans h.height
  rw [Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i)), Real.norm_of_nonneg (S.d.valueNonneg_4 (h.fin i))]
  exact le i

private theorem filterIdentity_23 (y : ℕ → S.A.M.F) :
    (fun i => (midNatAbs (a i) (k i) (y i)).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine TransIsBigOCeilLtAddOneTheory.fEqFilter S (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (c := 1)
    (Eventually.of_forall fun i => ?_))
  exact oneBound_101 _ _ _ (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A)

theorem inlConditionGtInl (h : S.IntegralIdentityLogCondition y)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlInProof : S.X, S.InlCondition (fun i => midNatAbs (a i) (k i) (y i)) inlInProof.1 := by
  have hm := TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A
  obtain ⟨ρ, hρ, -⟩ := h.range
  have fin := fun i => subBoundNatAbs (S := S) (a i) (k i) (h.fin i)
  refine filterIdentity_2 ⟨fin, ⟨fun i => 2 * k i + 1, fun i => supportMonomial_26 _ _ hm (hρ i),
    addEqFilter_2 hk⟩, filterIdentity_23 y, filterIdentity_10 h fin fun i => ?_⟩ fun ε hε => ?_
  · have := addIdentity_240 (S := S) (a i) (k i) (hρ i)
    have := S.d.valueNonneg_4 (subBoundNatAbs_2 (S := S) (a i) (k i) (h.fin i))
    linarith
  · refine ⟨c, hk.mono fun i hi => ⟨midNatAbs (a i) (k i) (y i),
      (castNegAbsNeg (a i) (k i) (y i) hm).mono ?_, ?_⟩⟩
    · push_cast at hi ⊢
      linarith
    · rw [dist_self]
      exact mul_nonneg hε.le (by positivity)

theorem inlConditionGt_3 (h : S.InlCondition y x.1)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ ofRealMulVec : S.X, S.InlCondition (fun i => natAbsShift (a i) (k i) (y i)) ofRealMulVec.1 := by
  have hm := TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A
  obtain ⟨ρ, hρ, hAbsurdIdentity⟩ := h.1.range
  have fin := fun i => subBoundNatAbs_2 (S := S) (a i) (k i) (h.1.fin i)
  refine filterIdentity_2 ⟨fin, ⟨fun i => ρ i + (2 * k i + 1), fun i => supportMonomial_24 _ _ hm (hρ i),
    (hAbsurdIdentity.add (addEqFilter_2 hk)).congr_left fun i => by push_cast; ring⟩,
    (h.1.mean.sub (filterIdentity_23 (a := a) (k := k) y)).congr_left fun i => ?_,
    filterIdentity_10 h.1 fin fun i => ?_⟩
    fun ε hε => ?_
  · have := addIdentity (natAbsShift (a i) (k i) (y i)) (midNatAbs (a i) (k i) (y i))
    rw [yIdentity_20] at this
    linarith
  · have := addIdentity_240 (S := S) (a i) (k i) (hρ i)
    have := S.d.valueNonneg_4 (subBoundNatAbs (S := S) (a i) (k i) (h.1.fin i))
    linarith
  · obtain ⟨c', hc'⟩ := filterUpwardsLamBound_2 h ε hε
    refine ⟨c' + c, (hc'.and hk).mono fun i ⟨⟨v, hvImpl, hd⟩, hi⟩ => ?_⟩
    obtain ⟨w, hw, hWLeD⟩ := distBound_120 (a i) (k i) (y i) hm hvImpl
    refine ⟨w, hw.mono ?_, hWLeD.trans hd⟩
    push_cast at hi ⊢
    linarith

theorem inlIdentity_29 (h : S.InlCondition y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlInProof : S.X, S.InlCondition (fun i => midNatAbs (a i) (k i) (y i)) inlInProof.1 ∧
      ∀ z, S.valuationLePow_3.Top (P₀ R) z → S.indepCondition x z = S.D x →
      S.ht (fun i => midNatAbs (a i) (k i) (y i)) ≤ S.indepCondition inlInProof z := by
  obtain ⟨inlInProof, hm⟩ := inlConditionGtInl (a := a) h.1 hk
  obtain ⟨ofRealMulVec, hr⟩ := inlConditionGt_3 (a := a) h hk
  have hc : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (natAbsShift (a i) (k i) (y i)) (midNatAbs (a i) (k i) (y i)) :=
    Eventually.of_forall fun i => stepCondition_13 _ _ _
  have prodMulDistribHprod : (fun i => natAbsShift (a i) (k i) (y i) ⊞₂ midNatAbs (a i) (k i) (y i)) = y :=
    funext fun i => yIdentity_20 _ _ _
  have hx : MetricSpaceZeroMulActionCombClass.box ofRealMulVec inlInProof = x := by
    have hs := (hr.box hm).1
    rw [prodMulDistribHprod] at hs
    exact xIdentity_120 hs h
  refine ⟨inlInProof, hm, fun z hz hb => ?_⟩
  have hFinrankIdentity := hr.addIdentity_210 hm hc
  rw [prodMulDistribHprod] at hFinrankIdentity
  have hAddIdentityIdentity := hr.addIdentity_196 hm hc z
  rw [hx] at hAddIdentityIdentity
  have h₁ : S.indepCondition ofRealMulVec z ≤ S.D ofRealMulVec := hz ofRealMulVec
  have h₂ := S.csInfLeInlConditionLe hr
  linarith

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
