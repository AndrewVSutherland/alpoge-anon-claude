module

public import P.RationalPointApproximation.StepIntegrals.ExportLift
import P.GaloisPrimeEstimates.ProjectiveLineWindows.IsAdmissibleWindow
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (EvalGtNcardCondition)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

theorem addBound_5 {A B B' : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : eventProbability A ≤ eventProbability B + eventProbability B' := by
  calc eventProbability A ≤ eventProbability fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ eventProbability B + eventProbability B' := measureReal_union_le _ _

theorem eIdentity {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z := by
  funext ω; simp [moveVar, Equiv.Perm.inv_def]

theorem shiftZMod {m : ℕ} [NeZero m] {E₁ E₂ : MixedSampleSpace → ZMod m} (h : IsUniformLocal (pairVariables E₁ E₂)) (c : ℤ) :
    IsUniformLocal (isHomogeneousMemAlgebraMap E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (indepIff.1 (h.comp (uniqueApplySymmApply e) : IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ c) E₂))).1

theorem locInProof_18 {s : Sc} {m : ℕ} [NeZero m] {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} {g : mixedRenamingGroup}
    (h : FilterPrimesPrimesCondition s E (moveVar g V)) (hV : Loc V) : FilterPrimesPrimesCondition s (moveVar g⁻¹ E) V := by
  simpa [eIdentity] using h.locInProof (hV.locInProof g) g⁻¹

theorem locInProof_15 {s : Sc} (hJImpl : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : MixedSampleSpace → ZMod m} {X Y : MixedSampleSpace → ℤ}
    {g : mixedRenamingGroup} {v : ℤ} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (h : eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : eventProbability (fun ω => moveVar g (pairVariables X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    FilterPrimesPrimesCondition s (isHomogeneousMemAlgebraMap E₁ E₂ v) (moveVar g X) ∧ FilterPrimesPrimesCondition s E₂ (moveVar g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hJImpl
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have logHeightBound : ∀ A : MixedSampleSpace → Prop, (∀ ω, A ω → (E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ∨
      moveVar g (pairVariables X Y) ω ≠ (X ω + v * Y ω, Y ω)) → eventProbability A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (addBound_5 hA).trans (by linarith)
  refine ⟨⟨shiftZMod hE v, logHeightBound _ fun ω hω => ?_⟩, ⟨(indepIff.1 hE).2.1, logHeightBound _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [moveVar, pairVariables, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [isHomogeneousMemAlgebraMap, submoduleInProof_2, moveVar, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem powNonneg {C₀ : ℕ} {J ε : ℝ} {Q : submoduleInProof_12 C₀ J → Prop} (h : EvalGtNcardCondition ε Q) (hn : 0 < instProperSpaceMatrix C₀ J) :
    0 ≤ ε := by
  obtain ⟨supportLeLog, hb, -⟩ := h
  have : (0 : ℝ) < instProperSpaceMatrix C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg supportLeLog.card : (0 : ℝ) ≤ _)]

theorem spanLeCard {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  simpa [radius] using distBound x y 0 0

theorem subLeDist_9 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) :
    |radius x - radius y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem distIdentity_7 {L : Type*} [CompleteRankLattice L] (hm : totalRank L = 1) (y : L2Filtration L) :
    dist y.shiftByNegFirstMoment y = |y.firstMoment| := by
  have h := L2Filtration.distIdentity_12 hm y.shiftByNegFirstMoment y
  rw [L2Filtration.midEq hm, dist_self, L2Filtration.valueEqZero_13 hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure AddMonoidAlgebraCondition (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  hLe_7 : η / 2 ≤ windowMass η
  expBound_2 : windowMass η ≤ η
  expBound_4 : Real.exp (windowMass η) ≤ 1 + η
  mulBoundInProof_2 : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : hiEnd η l - lo η l ≤ (1 + η) * lo η l * windowMass η

theorem subInProof {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : AddMonoidAlgebraCondition η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : windowMass η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have totalDegreeIffEval := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at totalDegreeIffEval
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ windowMass η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [hiEnd, lo]
    nlinarith [mul_le_mul_of_nonneg_left totalDegreeIffEval hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem arithmeticSubIff_2 : ∀ᶠ s : Sc in subIff_2, AddMonoidAlgebraCondition s.subringMembership s.lam := by
  filter_upwards [evalEqDep 3, cLeLam 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.subringMembership = s.t⁻¹ ^ 2 := rfl
  exact subInProof (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem arithmeticSubIff_5 : ∀ᶠ s : Sc in subIff_2, s.t⁻¹ / 2 ≤ √(windowMass s.subringMembership) ∧ √(windowMass s.subringMembership) ≤ s.t⁻¹ := by
  filter_upwards [arithmeticSubIff_2, evalEqDep 3] with s w ht
  have ht0Impl : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.subringMembership = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.hLe_7])
  · rw [← Real.sqrt_sq ht0Impl, ← he]; exact Real.sqrt_le_sqrt w.expBound_2

theorem lamNonneg : ∀ᶠ s : Sc in subIff_2, 0 ≤ (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ∧
    (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ≤ s.lam := by
  filter_upwards [arithmeticSubIff_2, evalEqDep 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.subringMembership ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.mulBoundInProof_2, w.lo_le]
  have hAlgebraMapNeZero : 0 ≤ lo s.subringMembership s.lam := by linarith [w.mulBoundInProof_2]
  have hw0 : 0 ≤ windowMass s.subringMembership := by linarith [w.hLe_7, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ≤ 4 * s.lam * s.subringMembership := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.expBound_2
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section ValuationMvPolynomialCondition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n j : ℕ} {lam η α : ℝ}
  (T : TowerConstantsImpl W n lam η)

theorem addIdentity_35 (j : ℕ) : T.ValuationMvPolynomialCondition j 1 = T.G (j + 1) := by
  funext E; simp [TowerConstantsImpl.ValuationMvPolynomialCondition, toNNRealInProof_10]

theorem icc_5 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : IsCenteredEquivariant (T.ValuationMvPolynomialCondition j α) :=
  T.zModGt_2 j hj α hα

theorem loLe (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.ValuationMvPolynomialCondition j α) (entropyFiltration W) :=
  T.zModGt_5 j hj α hα

theorem mulBoundInProof_12 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ windowMass η) {E} (hE : IsUniformLocal E) :
    radius (T.ValuationMvPolynomialCondition j α E) ≤ √(n * windowMass η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.toNNRealEqPow j hj α hα E hE).2.1.trans (by nlinarith))

theorem lamBound_19 (hj : j ≤ n) (hw : 0 ≤ windowMass η) {E} (hE : IsUniformLocal E) :
    radius (T.G j E) ≤ √(n * windowMass η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.hPowEqMul j hj E hE).1])

theorem distEqMul (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : IsUniformLocal E) :
    dist (T.ValuationMvPolynomialCondition j α E) (T.G (j + 1) E) = (1 - α) * √(windowMass η) := by
  rw [← Real.sqrt_sq dist_nonneg, TowerConstantsImpl.ValuationMvPolynomialCondition, (T.toNNRealEqPow j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end ValuationMvPolynomialCondition

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
