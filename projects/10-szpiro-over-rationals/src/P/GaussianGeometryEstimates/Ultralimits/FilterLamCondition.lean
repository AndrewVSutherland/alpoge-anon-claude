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

theorem filterUpwardsLamBound_2 (h : S.InlCondition y x.1) : FilterLamCondition S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.supIdentityIdentity_11.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.lamBound_3] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.hySumMem y i).truncate c, mul_comm (c : ℝ) _ ▸ (lowIteEqLeft _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [RadialMetricAction.distIdentity, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem filterIdentity_2 (h : S.IntegralIdentityLogCondition y) (ht : FilterLamCondition S y) : ∃ x : S.X, S.InlCondition y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.InlCondition y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine IntegralIdentityLogCondition.idealBound_2 h ⟨1 + c, hc.mono fun i ⟨v, hvImpl, isOpenMemTarget⟩ => ?_⟩
    have short := hvImpl.filterLeB (by positivity) (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add isOpenMemTarget short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, hvImpl, isOpenMemTarget⟩ => (distBound_41 hvImpl _).trans (by linarith)⟩

theorem xIdentity_120 (h : S.InlCondition y x.1) (h' : S.InlCondition y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem tendstoGtDist_8 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).shiftByNegFirstMoment (t • (y' i).shiftByNegFirstMoment) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, isOpenMemTarget, -⟩ := h'.smul t
  have err := (h.tendstoGtLam.2.2.add (h'.tendstoGtLam.2.2.const_mul (t : ℝ))).add
    (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendstoGtDist rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).shiftByNegFirstMoment), isOpenMemTarget i, RadialMetricAction.distIdentity t (y' i) (y' i).shiftByNegFirstMoment]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem addEqFilter_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (TransIsBigOCeilLtAddOneTheory.lamEqFilter S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem filterIdentity_10 (h : S.IntegralIdentityLogCondition y) (fin : ∀ i, S.A.IsFiniteStepGenerated (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem filterIdentity_23 (y : ℕ → S.A.M.F) :
    (fun i => (midNatAbs (a i) (k i) (y i)).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  TransIsBigOCeilLtAddOneTheory.fEqFilter S (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (.of_forall fun _ => oneBound_101 _ _ _ (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A)))

theorem inlConditionGtInl (h : S.IntegralIdentityLogCondition y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlInProof : S.X, S.InlCondition (fun i => midNatAbs (a i) (k i) (y i)) inlInProof.1 := by
  obtain ⟨ρ, lab, -⟩ := h.range
  have fin := fun i => subBoundNatAbs (a i) (k i) (h.fin i)
  refine filterIdentity_2 ⟨fin, ⟨_, fun i => supportMonomial_26 _ _ (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A) (lab i), addEqFilter_2 hk⟩,
    filterIdentity_23 y, filterIdentity_10 h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (castNegAbsNeg _ (k i) _ (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [addIdentity_240 (a i) (k i) (lab i), S.d.valueNonneg_4 (subBoundNatAbs_2 (a i) (k i) (h.fin i))]

theorem inlConditionGt_3 (h : S.InlCondition y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ ofRealMulVec : S.X, S.InlCondition (fun i => natAbsShift (a i) (k i) (y i)) ofRealMulVec.1 := by
  obtain ⟨ρ, lab, hρ⟩ := h.1.range
  have fin := fun i => subBoundNatAbs_2 (a i) (k i) (h.1.fin i)
  refine filterIdentity_2 ⟨fin, ⟨_, fun i => supportMonomial_24 _ _ (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A) (lab i), ?_⟩, ?_,
    filterIdentity_10 h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (addEqFilter_2 hk)
  · refine (h.1.mean.sub (filterIdentity_23 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← addIdentity, yIdentity_20]
  · linarith [addIdentity_240 (a i) (k i) (lab i), S.d.valueNonneg_4 (subBoundNatAbs (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := filterUpwardsLamBound_2 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, hvImpl, isOpenMemTarget⟩ hi
    obtain ⟨w, hw, valuationIff_2⟩ := distBound_120 (a i) (k i) (y i) (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A) hvImpl
    exact ⟨w, hw.mono (by push_cast; linarith), valuationIff_2.trans isOpenMemTarget⟩

theorem inlIdentity_29 (h : S.InlCondition y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlInProof : S.X, S.InlCondition (fun i => midNatAbs (a i) (k i) (y i)) inlInProof.1 ∧ ∀ z, S.valuationLePow_3.Top (P₀ R) z → S.indepCondition x z = S.D x →
      S.ht (fun i => midNatAbs (a i) (k i) (y i)) ≤ S.indepCondition inlInProof z := by
  obtain ⟨inlInProof, hm⟩ := inlConditionGtInl (a := a) h.1 hk
  obtain ⟨ofRealMulVec, hr⟩ := inlConditionGt_3 (a := a) h hk
  refine ⟨inlInProof, hm, fun z top valuationPrimesMulVecLin => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (natAbsShift (a i) (k i) (y i)) (midNatAbs (a i) (k i) (y i)) :=
    .of_forall fun i => stepCondition_13 _ _ _
  have rootInProof := hr.addIdentity_210 hm chain
  have sum := (hr.box hm).1
  simp only [yIdentity_20] at rootInProof sum
  obtain rfl : x = ofRealMulVec ⊞ inlInProof := xIdentity_120 h sum
  have sumMemSubmodule_2 : S.indepCondition ofRealMulVec z ≤ S.D ofRealMulVec := top ofRealMulVec
  linarith [hr.addIdentity_196 hm chain z, S.csInfLeInlConditionLe hr, show S.ht (fun i => y i) = S.ht y from rfl]

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
