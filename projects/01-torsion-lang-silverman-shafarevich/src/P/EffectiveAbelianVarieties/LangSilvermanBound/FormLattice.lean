import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.ComputableUniformBounds.PeriodEven
import P.EffectiveAbelianVarieties.CoordinateChartHeights.IffLinearIndependentSubmodule

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace FwdFourNeZeroTheory

variable {G : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem valuationIdentityEqPeriodPair {Ω : Matrix (Fin G) (Fin G) ℂ} (h : subringMvPolynomial Ω) (a : V (Fin G)) :
    valuationIdentity_24 Ω a = ex ((4 : ℕ) ^ 2 * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) • periodPair 4 Ω (mapsToIdentity Ω a) := by
  rw [← h.inlIdentityEqPow]
  funext i
  exact valuationIdentityEqIntermediate h _ i

theorem subMemAddSubgroup_2 (W : SubgroupRingAutMatrixActionData G 1 Γ) {a a' : V (Fin G)} {κ : ℂ}
    (e : valuationIdentity_24 W.Ω a = κ • valuationIdentity_24 W.Ω a') : a - a' ∈ W.addSubgroupInProof_3 := by
  have E := addSubgroupInProof_9 W.pNeEval (by decide : Even 4) four_ne_zero
  rw [valuationIdentityEqPeriodPair W.pNeEval, valuationIdentityEqPeriodPair W.pNeEval, smul_smul] at e
  obtain ⟨l, hl⟩ := addSubgroupIff_8.1 ((E.fibre (mapsToIdentity W.Ω a) (mapsToIdentity W.Ω a')).1
    ⟨_, by rw [mul_smul, ← e, inv_smul_smul₀ (SpanBoundArithmeticActionCondition.valueNeZero _)]⟩)
  obtain ⟨P, hP⟩ := W.pNeEval.algebraMapEqAeval
  rw [← hP, ← map_sub, P.injective.eq_iff] at hl
  refine SubgroupRingAutMatrixActionData.latticeIff.2 ⟨zmultiplesCarrier l, ?_, by rw [zmultiplesCarrierIdentity, hl]⟩
  simpa using W.exponent _ (submoduleMembership_12 l)

end FwdFourNeZeroTheory

open FwdFourNeZeroTheory in
theorem formLattice : ArithmeticAbelianHeightsCondition_206 := by
  intro G Γ W σ b b' hk
  obtain ⟨d, -, hd⟩ := hk
  have form (i) : ActionCondition W.Ω W.lattice (4 ^ 2) (valuationIdentity_18 4 W.Ω i) :=
    EvenValuationIdentityCondition.latticeInProof_11 four_ne_zero (by decide) i
  have fwd (c) (hs : W.ArithmeticAbelianHeightsCondition_4 σ b c) : Arithmetic.AbelianHeights.RelativeForm.ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 W.Ω) σ.1 b c := by
    obtain ⟨κ, -, hκ⟩ := hs 4 four_ne_zero (by decide)
    refine ⟨κ * d, funext fun i => ?_⟩
    have sumIdentity_21 : ActionCondition W.Ω W.lattice (4 ^ 2) (d • valuationIdentity_18 4 W.Ω i) :=
      (submoduleInProof_79 W.Ω W.lattice (4 ^ 2)).smul_mem d (form i)
    have k := hκ _ _ (form i) sumIdentity_21 (hd i)
    simp only [Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [k]
    ring
  refine ⟨fwd b', fun ⟨infinitePlaceInProof, h₀⟩ => ?_⟩
  obtain ⟨c, hc⟩ := spanMemMap valuationIdentityEquivFin G 1 Γ W σ b
  obtain ⟨κ₁, h₁⟩ := fwd c hc
  obtain ⟨i, hi⟩ := (subfieldInProof_32 G 1 Γ W 4 four_ne_zero (by decide)).2.1 b
  have hInfinitePlaceDistinct_2 : infinitePlaceInProof ≠ 0 := by
    rintro rfl
    have k := congrFun h₀ i
    simp only [zero_smul, Pi.zero_apply, map_eq_zero] at k
    exact hi k
  have e : valuationIdentity_24 W.Ω b' = (infinitePlaceInProof⁻¹ * κ₁) • valuationIdentity_24 W.Ω c := by
    rw [mul_smul, ← h₁, h₀, inv_smul_smul₀ hInfinitePlaceDistinct_2]
  refine ((zeroMemAddSubCancelMap valuationIdentityEquivFin G 1 Γ W σ).1 b c b b' hc (by rw [sub_self]; exact zero_mem _)).2 ?_
  exact subMemAddSubgroup_2 W e

end ExplicitAbelianVarieties.RelativeFormImpl
