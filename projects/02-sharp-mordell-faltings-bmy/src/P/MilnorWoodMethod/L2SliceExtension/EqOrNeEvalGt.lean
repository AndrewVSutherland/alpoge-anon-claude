import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace projectGerm

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space detIdentity endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def spaceInProof_15 (θ : Space n → ℂ) (j k : Fin n) (z : Space n) : Space n :=
  conj (fderivInProof_2 θ z (tendstoGtAtTop_3 j)) • tendstoGtAtTop_3 k - conj (fderivInProof_2 θ z (tendstoGtAtTop_3 k)) • tendstoGtAtTop_3 j

lemma spaceEqFderiv_2 (w : Space n) (θ : Space n → ℂ) (j k : Fin n) (z : Space n) :
    evalEqZero w (spaceInProof_15 θ j k z) = w k * fderivInProof_2 θ z (tendstoGtAtTop_3 j) - w j * fderivInProof_2 θ z (tendstoGtAtTop_3 k) := by
  simp [evalEqZero, spaceInProof_15, tendstoGtAtTop_3, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    apply_ite (starRingEnd ℂ), mul_ite]

def eqOrNeEvalGt (C : MvPolynomialSubmoduleSubgroupData Y n) : Set (Y → Space n) :=
  {t | ∃ (O : Set (Space n)) (σ : Space n → Y) (θ : Space n → ℂ) (j k : Fin n),
    C.IsOpenDifferentiableOnCondition O σ ∧ ContDiffHasCompactSupportCondition O θ ∧ t = C.lift O σ (spaceInProof_15 θ j k)}

lemma liftEqIntegral (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hm : C.FiniteIsCompactBaseSecData) (hg : C.RestrictIsOpenBaseSecData) {O : Set (Space n)}
    {σ : Space n → Y} (hs : C.IsOpenDifferentiableOnCondition O σ) (f : Space n → Space n) (w : Y → Space n) :
    ∫ x, evalEqZero (w x) (C.lift O σ f x) ∂C.μ = ∫ y in O, evalEqZero (w (σ y)) (f y) := by
  have := hG.borel
  have hmeas : MeasurableSet (σ '' O) := (hg.fderivIdentity_2 O σ hs).1.measurableSet
  have hfunImpl : (fun x => evalEqZero (w x) (C.lift O σ f x)) =
      (σ '' O).indicator (fun x => evalEqZero (w x) (f (C.p x))) := by
    funext x
    by_cases hx : x ∈ σ '' O
    · simp [MvPolynomialSubmoduleSubgroupData.lift, Set.indicator_of_mem hx]
    · simp [MvPolynomialSubmoduleSubgroupData.lift, Set.indicator_of_notMem hx, evalEqZero]
  rw [hfunImpl, integral_indicator hmeas, (hm.fderivIdentity_2 ℂ O σ _ hs).1]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  simp [hs.2.2.2 y hy]


lemma liftEqFderiv (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hm : C.FiniteIsCompactBaseSecData) (hg : C.RestrictIsOpenBaseSecData) {O : Set (Space n)}
    {σ : Space n → Y} (hs : C.IsOpenDifferentiableOnCondition O σ) (θ : Space n → ℂ) (j k : Fin n) (w : Y → Space n) :
    ∫ x, evalEqZero (w x) (C.lift O σ (spaceInProof_15 θ j k) x) ∂C.μ =
      ∫ y in O, (w (σ y) k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - w (σ y) j * fderivInProof_2 θ y (tendstoGtAtTop_3 k)) := by
  rw [liftEqIntegral C hG hm hg hs]
  simp only [spaceEqFderiv_2]

lemma integralEqZero_12 (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hm : C.FiniteIsCompactBaseSecData) (hg : C.RestrictIsOpenBaseSecData) {v : Y → Space n}
    (hvImpl : C.ClosedImpl v) : ∀ t ∈ eqOrNeEvalGt C, ∫ x, evalEqZero (v x) (t x) ∂C.μ = 0 := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [liftEqFderiv C hG hm hg hs]
  have h := hvImpl O σ hs θ hθ j k
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

lemma closedInProof_37 (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hm : C.FiniteIsCompactBaseSecData) (hg : C.RestrictIsOpenBaseSecData) {α : Y → Space n}
    (hα : ∀ t ∈ eqOrNeEvalGt C, ∫ x, evalEqZero (α x) (t x) ∂C.μ = 0) : C.ClosedImpl α := by
  intro O σ hs θ hθ j k
  have h := hα _ ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [liftEqFderiv C hG hm hg hs] at h
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero]
  rw [h, neg_zero]

lemma contDiffSubsetO (hsecImpl : SpaceContDiffAtFderivMemLpData) {O : Set (Space n)} (hO : IsOpen O) {θ : Space n → ℂ}
    (hθ : ContDiffHasCompactSupportCondition O θ) (j k : Fin n) :
    ContDiff ℝ ∞ (spaceInProof_15 θ j k) ∧ HasCompactSupport (spaceInProof_15 θ j k) ∧
      tsupport (spaceInProof_15 θ j k) ⊆ O := by
  have hc : ∀ i : Fin n, ContDiffHasCompactSupportCondition O (fun z => conj (fderivInProof_2 θ z (tendstoGtAtTop_3 i))) := fun i =>
    (hsecImpl.parts n O (fun _ => 1) (fun z => fderivInProof_2 θ z (tendstoGtAtTop_3 i)) 0 hO contDiffOn_const
      (hsecImpl.parts n O (fun _ => 1) θ (tendstoGtAtTop_3 i) hO contDiffOn_const hθ).2.2.2.1).2.1
  refine ⟨((hc j).1.smul contDiff_const).sub ((hc k).1.smul contDiff_const),
    ((hc j).2.1.smul_right (f' := fun _ => tendstoGtAtTop_3 k)).sub
      ((hc k).2.1.smul_right (f' := fun _ => tendstoGtAtTop_3 j)), ?_⟩
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · exact (tsupport_smul_subset_left _ _).trans (hc j).2.2
  · exact (tsupport_smul_subset_left _ _).trans (hc k).2.2

lemma memLpInProof_9 (C : MvPolynomialSubmoduleSubgroupData Y n) (hsecImpl : SpaceContDiffAtFderivMemLpData) (hm : C.FiniteIsCompactBaseSecData) (hg : C.RestrictIsOpenBaseSecData) :
    ∀ t ∈ eqOrNeEvalGt C, MemLp t 2 C.μ := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := contDiffSubsetO hsecImpl hs.1 hθ j k
  have hl := hg.lift (Space n) O σ (spaceInProof_15 θ j k) hs h1 h2 h3
  exact (hm.cont (Space n) _ (hg.smooth (Space n) _ hl.1).1).2.1 _ 2 hl.2.1

lemma fderivFderivEqEq_2 {g g' : Space n → ℂ} {y : Space n} (h : g =ᶠ[𝓝 y] g') : evalLeUniv g y = evalLeUniv g' y := by
  funext j
  simp only [evalLeUniv, fderivInProof_2, h.fderiv_eq]

lemma conjGt_2 (hsecImpl : SpaceContDiffAtFderivMemLpData) {O : Set (Space n)} (hO : IsOpen O) {θ : Space n → ℂ}
    (hθ : ContDiffHasCompactSupportCondition O θ) : ContDiffHasCompactSupportCondition O (fun z => conj (θ z)) :=
  (hsecImpl.parts n O (fun _ => 1) θ 0 hO contDiffOn_const hθ).2.1

lemma memLpGtConj (C : MvPolynomialSubmoduleSubgroupData Y n) (hm : C.FiniteIsCompactBaseSecData) (hg : C.RestrictIsOpenBaseSecData) (hform : C.SubgroupCoreConditionCondition) (hsecImpl : SpaceContDiffAtFderivMemLpData)
    {O : Set (Space n)} {σ : Space n → Y} (hs : C.IsOpenDifferentiableOnCondition O σ) {θ : Space n → ℂ} (hθ : ContDiffHasCompactSupportCondition O θ) :
    MemLp (C.matrixMembership (C.lift O σ (fun z => conj (θ z)))) 2 C.μ ∧
      C.ClosedImpl (C.matrixMembership (C.lift O σ (fun z => conj (θ z)))) := by
  have hc := conjGt_2 hsecImpl hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hf := hform.matrixMembership _ hl.1
  have hex := hform.exact _ hf.1
  exact ⟨(hm.cont (Space n) _ (hg.smooth (Space n) _ hex.1).1).2.1 _ 2 (hf.2 _ hl.2.1), hex.2⟩

lemma matrixMembershipEqConj (C : MvPolynomialSubmoduleSubgroupData Y n) (hG : C.ValuationCondition) (hm : C.FiniteIsCompactBaseSecData) (hg : C.RestrictIsOpenBaseSecData) (hsecImpl : SpaceContDiffAtFderivMemLpData)
    (hOneBound_24 : CoordsSpaceFderivMemLpData) {O : Set (Space n)} {σ : Space n → Y} (hs : C.IsOpenDifferentiableOnCondition O σ)
    {θ : Space n → ℂ} (hθ : ContDiffHasCompactSupportCondition O θ) (w : Y → Space n) :
    ∫ x, evalEqZero (C.matrixMembership (C.lift O σ (fun z => conj (θ z))) x) (w x) ∂C.μ =
      conj (∫ y in O, ∑ j, w (σ y) j * endInProof_2 θ y (tendstoGtAtTop_3 j)) := by
  have := hG.borel
  have hc := conjGt_2 hsecImpl hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hmeas : MeasurableSet (σ '' O) := (hg.fderivIdentity_2 O σ hs).1.measurableSet
  have hae : (fun x => evalEqZero (C.matrixMembership (C.lift O σ (fun z => conj (θ z))) x) (w x)) =ᵐ[C.μ]
      (σ '' O).indicator (fun x => evalEqZero (evalLeUniv (fun z => conj (θ z)) (C.p x)) (w x)) := by
    filter_upwards [hm.hXMembership] with x hx
    by_cases hxO : x ∈ σ '' O
    · rw [Set.indicator_of_mem hxO, MvPolynomialSubmoduleSubgroupData.matrixMembership, fderivFderivEqEq_2 ((hl.2.2 x hx).1 hxO)]
    · rw [Set.indicator_of_notMem hxO, MvPolynomialSubmoduleSubgroupData.matrixMembership, fderivFderivEqEq_2 ((hl.2.2 x hx).2 hxO)]
      simp [evalLeUniv, fderivInProof_2, evalEqZero]
  rw [integral_congr_ae hae, integral_indicator hmeas, (hm.fderivIdentity_2 ℂ O σ _ hs).1, ← integral_conj]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  have hst : ∀ v, fderivInProof_2 (fun z => conj (θ z)) y v = conj (endInProof_2 θ y v) :=
    fun v => (hOneBound_24.star n θ y v).2
  simp only [hs.2.2.2 y hy, evalEqZero, evalLeUniv, hst, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end projectGerm

theorem projectGerm : ArithmeticCondition_144 := by
  intro evalEqPow project n Y _ _ C ψ c a v b hG hψ finsuppSingle_55 ha hdivImpl hvImpl hvc
  have hg : C.RestrictIsOpenBaseSecData := evalEqPow.germ n Y C hG
  have hm : C.FiniteIsCompactBaseSecData := evalEqPow.mass n Y C hG
  have hform : C.SubgroupCoreConditionCondition := evalEqPow.form n Y C hG
  obtain ⟨α, eNNRealOfReal_10, hIntermediateFieldIdentity_13, hPowBound_88, updateComm⟩ := project n Y C.μ ψ c (projectGerm.eqOrNeEvalGt C)
    a (hm.cont ℝ ψ hψ).1 (hm.hXMembership.mono fun x hx => finsuppSingle_55 x hx)
    (projectGerm.memLpInProof_9 C evalEqPow.second hm hg) ha
  refine ⟨α, eNNRealOfReal_10, projectGerm.closedInProof_37 C hG hm hg hIntermediateFieldIdentity_13, ?_, hPowBound_88,
    updateComm v hvImpl (projectGerm.integralEqZero_12 C hG hm hg hvc)⟩
  intro O σ hs θ hθ
  obtain ⟨hL, hclImpl⟩ := projectGerm.memLpGtConj C hm hg hform evalEqPow.second hs hθ
  have key := updateComm _ hL (projectGerm.integralEqZero_12 C hG hm hg hclImpl)
  rw [projectGerm.matrixMembershipEqConj C hG hm hg evalEqPow.second evalEqPow.first hs hθ,
    projectGerm.matrixMembershipEqConj C hG hm hg evalEqPow.second evalEqPow.first hs hθ] at key
  have keyImpl := (starRingEnd ℂ).injective key
  rw [hdivImpl O σ hs θ hθ]
  simp only [Function.comp_apply] at keyImpl ⊢
  rw [keyImpl]

end Arithmetic.MilnorWood.L2Extension
