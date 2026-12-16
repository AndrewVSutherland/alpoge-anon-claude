import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace matrixPart

open MeasureTheory Set Filter Topology
open Hyperbolic (Space)
open scoped ContDiff

theorem iteratedPreimage (matrixInProof_23 : GermMassFormDensityData) (tendstoGtCoeff : SpaceIsOpenCondition_10) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (φ : Y → ℝ) (t : Space n → ℝ) (α : Y → Space n)
    (b : Y → ℂ) (O : Set (Space n)) (hC : C.ValuationCondition) (hφ : C.SmoothImpl φ) (hO : IsOpen O)
    (hAlgebraMapIffValuation_2 : Convex ℝ O) (hOB : O ⊆ C.base) (ht : GenColCondition O t) (hα : MemLp α 2 C.μ)
    (hb : MemLp b 2 C.μ) (hclImpl : C.ClosedImpl α)
    (hdivImpl : C.SecCondition (fun x => Real.exp (-φ x) • α x) b) :
    Integrable (fun x => polynomialMvPolynomial_2 t (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, polynomialMvPolynomial_2 t (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0 := by
  have := hC.borel
  have hG := matrixInProof_23.germ n Y C hC
  have hM := matrixInProof_23.mass n Y C hC
  set G : Y → ℝ := fun x => polynomialMvPolynomial_2 t (φ ∘ C.sec x) (C.p x) (α x) (b x) with hGdef
  obtain ⟨d, σ, hsplit⟩ := hC.split O hO hAlgebraMapIffValuation_2 hOB
  have circleMapInProof_4 : ∀ j, Integrable G (C.μ.restrict (σ j '' O)) ∧
      ∫ x in σ j '' O, G x ∂C.μ ≤ 0 := by
    intro j
    have hS : C.IsOpenDifferentiableOnCondition O (σ j) := hsplit.1 j
    have heq : EqOn (fun ξ => polynomialMvPolynomial_2 t (φ ∘ σ j) ξ (α (σ j ξ)) (b (σ j ξ)))
        (fun ξ => G (σ j ξ)) O := by
      intro ξ hξ
      simp only [hGdef]
      rw [hS.2.2.2 ξ hξ]
      exact ((matrixInProof_23.second.spaceInProof_5 n t t _ _ ξ _ _).1 EventuallyEq.rfl
        (((hG.fderivIdentity_2 O (σ j) hS).2 ξ hξ).fun_comp φ)).symm
    have hAbcAndLogarithmicRadicalBound : ContDiffOn ℝ ∞ (φ ∘ σ j) O := (hG.smooth ℝ φ hφ).2 O (σ j) hS
    have hMemLpIdentity : MemLp (α ∘ σ j) 2 (volume.restrict O) :=
      ((hM.fderivIdentity_2 (Space n) O (σ j) α hS).2 2).1 (hα.restrict _)
    have hbSImpl : MemLp (b ∘ σ j) 2 (volume.restrict O) :=
      ((hM.fderivIdentity_2 ℂ O (σ j) b hS).2 2).1 (hb.restrict _)
    obtain ⟨hint, hle⟩ := tendstoGtCoeff n O (φ ∘ σ j) t (α ∘ σ j) (b ∘ σ j) hO hAbcAndLogarithmicRadicalBound ht hMemLpIdentity hbSImpl
      (hclImpl O (σ j) hS) (hdivImpl O (σ j) hS)
    have hint' : IntegrableOn (fun ξ => G (σ j ξ)) O := hint.congr_fun heq hO.measurableSet
    refine ⟨?_, ?_⟩
    · rw [← memLp_one_iff_integrable, (hM.fderivIdentity_2 ℝ O (σ j) G hS).2 1, memLp_one_iff_integrable]
      exact hint'
    · rw [(hM.fderivIdentity_2 ℝ O (σ j) G hS).1, ← setIntegral_congr_fun hO.measurableSet heq]
      exact hle
  have hzeroImpl : ∀ x, x ∉ C.p ⁻¹' O → G x = 0 := fun x hx =>
    (matrixInProof_23.second.spaceInProof_5 n t t _ (φ ∘ C.sec x) (C.p x) (α x) (b x)).2
      (fun h => hx (ht.2.2.1 h))
  have hHsplitIdentity := hM.split O d σ hO hsplit
  have hIntegrableOnEqBy_5 : IntegrableOn G (C.p ⁻¹' O) C.μ := by
    rw [IntegrableOn, hHsplitIdentity, integrable_finsetSum_measure]
    exact fun j _ => (circleMapInProof_4 j).1
  have hsupp : Function.support G ⊆ C.p ⁻¹' O := fun x hx => by
    by_contra h
    exact hx (hzeroImpl x h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 hIntegrableOnEqBy_5, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroImpl, hHsplitIdentity,
    integral_finsetSum_measure fun j _ => (circleMapInProof_4 j).1]
  exact Finset.sum_nonpos fun j _ => (circleMapInProof_4 j).2

end matrixPart

theorem matrixPart : ArithmeticCondition_452 := by
  intro matrixInProof_23 part tendstoGtCoeff n Y _ _ C φ τ α b hC hφ hτ hα hb hclImpl hdivImpl
  obtain ⟨k, O, t, hO, rfl⟩ := part n C.base τ hC.isOpen hτ
  have hp := fun i => Arithmetic.MilnorWood.L2Extension.matrixPart.iteratedPreimage matrixInProof_23 tendstoGtCoeff C φ (t i) α b (O i) hC
    hφ (hO i).1 (hO i).2.1 (hO i).2.2.1 (hO i).2.2.2 hα hb hclImpl hdivImpl
  have hsum : (fun x => polynomialMvPolynomial_2 (∑ i, t i) (φ ∘ C.sec x) (C.p x) (α x) (b x)) =
      fun x => ∑ i, polynomialMvPolynomial_2 (t i) (φ ∘ C.sec x) (C.p x) (α x) (b x) := by
    funext x
    exact matrixInProof_23.second.sumIdentity_221 n k t _ _ _ _ fun i =>
      ((hO i).2.2.2.1.contDiffAt).of_le (by simp)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => (hp i).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hp i).1]
  exact Finset.sum_nonpos fun i _ => (hp i).2

end Arithmetic.MilnorWood.L2Extension
