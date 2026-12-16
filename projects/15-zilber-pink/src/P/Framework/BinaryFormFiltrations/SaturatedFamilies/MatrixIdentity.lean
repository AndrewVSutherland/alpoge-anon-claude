module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ContinuousGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd
variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F)
theorem matrixIdentity_50 : isIntegralToSubring s z (coeffEqSupport Λ z') = conePairing z z' := by
  rw [isIntegralToSubring, coeffEqSupport, L2Filtration.ioiDegIdentity, matrixIdentity, L2Filtration.degIdentityTopIdentityGt]
  exact congrArg (L2Filtration.integratedDegree · z') (funext fun S => submonoidEnd_2.matrixIdentity_50 s z S)
theorem valueEqZero_29 : isIntegralToSubring s (0 : M.F) ξ = 0 := OfLeAddMulLipschitzWithTheory.valueEqZero_29 ξ s
theorem valueEqZero_801 : isIntegralToSubring s z (0 : submonoidEnd Λ M) = 0 := L2Filtration.ioiDegEqZero (OfLeAddMulLipschitzWithTheory.submonoidEndEqZero s z)
theorem mulIdentity_37 (a : ℝ≥0) : isIntegralToSubring s z (a • ξ) = a * isIntegralToSubring s z ξ := OfLeAddMulLipschitzWithTheory.mulIdentity_37 s z a ξ
theorem matrixIdentity_64 (a : ℝ≥0) : matrixInProof_16 (a • ξ) = a * ξ.matrixInProof_16 :=
  L2Filtration.stepIdentity_48 (by rw [← submonoidEnd_2.subEqBot_7]; exact submonoidEnd_2.valueEqZero_43 _)
    (by rw [← submonoidEnd_2.subEqTop_4]; exact submonoidEnd_2.valueEqZero_43 _) a ξ
theorem subLeDist_5 : isIntegralToSubring s z ξ - isIntegralToSubring s z η ≤ radius z * dist ξ η := OfLeAddMulLipschitzWithTheory.subLeDist_5 ξ η s z
theorem addBound_8 : isIntegralToSubring s z ξ + conePairing (coeffEqSupport Λ z') ξ ≤ isIntegralToSubring s (z ⊞₂ z') ξ :=
  OfLeAddMulLipschitzWithTheory.continuousFstLe (F := fun ξ => isIntegralToSubring s z ξ + conePairing (coeffEqSupport Λ z') ξ) (G := isIntegralToSubring s (z ⊞₂ z'))
    (by unfold conePairing radius; fun_prop) (by fun_prop) (fun f c => OfLeAddMulLipschitzWithTheory.piFiniteIccLe c f s z z') ξ
theorem matrixBound_3 : isIntegralToSubring s z ξ ≤ conePairing z (ξ.ringHomBound s) :=
  OfLeAddMulLipschitzWithTheory.continuousFstLe (F := isIntegralToSubring s z) (G := fun ξ => conePairing z (ξ.ringHomBound s)) (by fun_prop)
    (continuousGtMatrix.comp (continuous_const.prodMk (OfLeAddMulLipschitzWithTheory.continuousGt_7 s)))
    (fun f c => OfLeAddMulLipschitzWithTheory.matrixBound_46 c f s z) ξ
theorem subLeDist_7 : (isIntegralToSubring s z ξ - isIntegralToSubring s z' ξ) - (isIntegralToSubring s z η - isIntegralToSubring s z' η) ≤ dist z z' * dist ξ η :=
  OfLeAddMulLipschitzWithTheory.isClosedLeClosureSubsetLe_2 (F := fun ξ η => (isIntegralToSubring s z ξ - isIntegralToSubring s z' ξ) - (isIntegralToSubring s z η - isIntegralToSubring s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' => OfLeAddMulLipschitzWithTheory.subLeDist_14 c c' f s z z') ξ η
theorem subLeDist : isIntegralToSubring s z ξ - isIntegralToSubring s z' ξ ≤ dist z z' * radius ξ :=
  OfLeAddMulLipschitzWithTheory.continuousFstLe (F := fun ξ => isIntegralToSubring s z ξ - isIntegralToSubring s z' ξ) (G := fun ξ => dist z z' * radius ξ)
    (by fun_prop) (by unfold radius; fun_prop) (fun f c => OfLeAddMulLipschitzWithTheory.subLeDist_17 c f s z z') ξ
theorem leOfTendstoOfTendstoConstMul : IsGeodesicallyConcave fun z => isIntegralToSubring s z ξ := by
  intro x y t ht
  exact OfLeAddMulLipschitzWithTheory.continuousFstLe (F := fun ξ => (1 - t) * isIntegralToSubring s x ξ + t * isIntegralToSubring s y ξ) (G := isIntegralToSubring s (geodesicPoint x y t))
    (by fun_prop) (by fun_prop) (fun f c => OfLeAddMulLipschitzWithTheory.subIdentityMulLeftCommGt c f s x y t ht) ξ
theorem matrixLeSub : conePairing ξ η - √(dist z z' ^ 2 + radius ξ ^ 2 - 2 * (isIntegralToSubring s z' ξ - isIntegralToSubring s z ξ)) * radius η ≤
    isIntegralToSubring s z' η - isIntegralToSubring s z η :=
  OfLeAddMulLipschitzWithTheory.isClosedLeClosureSubsetLe_2
    (F := fun ξ η => conePairing ξ η - √(dist z z' ^ 2 + radius ξ ^ 2 - 2 * (isIntegralToSubring s z' ξ - isIntegralToSubring s z ξ)) * radius η)
    (G := fun _ η => isIntegralToSubring s z' η - isIntegralToSubring s z η) (by unfold conePairing radius; fun_prop) (by fun_prop)
    (fun f c c' => OfLeAddMulLipschitzWithTheory.matrixLeSub_3 c c' f s z z') ξ η
theorem matrixLeGam (h : dist z z' * radius ξ ≤ isIntegralToSubring s z' ξ - isIntegralToSubring s z ξ) :
    dist z z' * conePairing ξ η ≤ radius ξ * (isIntegralToSubring s z' η - isIntegralToSubring s z η) := by
  rcases (valueNonneg ξ).eq_or_lt with h0 | h0
  · obtain rfl := iffDistEqZeroDistIdentity.1 h0.symm; simp
  have e := matrixLeSub ((dist z z' / radius ξ).toNNReal • ξ) η s z z'
  have hΔ : isIntegralToSubring s z' ξ - isIntegralToSubring s z ξ = dist z z' * radius ξ := le_antisymm (by simpa [dist_comm] using subLeDist ξ s z' z) h
  rw [matrixIdentity_4, valuationIdentity_3, mulIdentity_37, mulIdentity_37, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / radius ξ * (dist z z' * radius ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
theorem appIdentity_5 : (ξ.hom φ hφ).ringHomBound s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (ξ.ringHomBound s) := rfl
theorem monotoneZeroLeOneEq : isIntegralToSubring s (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) (ξ.hom φ hφ) = isIntegralToSubring s z ξ := by
  rw [isIntegralToSubring, isIntegralToSubring, hom, L2Filtration.ioiDegIdentity]; exact congrArg (L2Filtration.integratedDegree · ξ) (funext (submonoidEnd_2.monotoneZeroLeOneEq φ hφ s z))
end
theorem algebraMapEqAdd [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.algebraMapInProof_7 γ).ringHomBound s = ξ.ringHomBound (γ • s) := rfl
theorem matrixIdentity_137 [DecidableEq K] (γ : GL (Fin 2) K) : conePairing (ξ.algebraMapInProof_7 γ) (η.algebraMapInProof_7 γ) = conePairing ξ η ∧ (ξ.algebraMapInProof_7 γ).matrixInProof_16 = ξ.matrixInProof_16 ∧
    isIntegralToSubring s z (ξ.algebraMapInProof_7 γ) = isIntegralToSubring (γ • s) z ξ := by
  refine ⟨L2Filtration.matrixIdentity_92 _ _ _ (fun a b => (submonoidEnd_2.algebraMapInProof_7 γ).map_inf a b) ξ η,
    lintegral_congr fun a => submonoidEnd_2.algebraMapIdentity_103 γ _, ?_⟩
  exact (L2Filtration.ioiDegIdentity _ _ _ _ ξ).trans (congrArg (L2Filtration.integratedDegree · ξ) (funext (submonoidEnd_2.algebraMapIdentity_34 γ s z)))
theorem valuationBoundIdentity_15 : ξ.valuationBound_3.ringHomBound s = ξ.ringHomBound (Λ.up 1 s) := L2Filtration.ext (funext fun _ => submonoidEnd_2.valuationBoundIdentity_33 _ s)
theorem matrixIdentity_252 : conePairing ξ.valuationBound_3 η.valuationBound_3 = conePairing ξ η ∧ ξ.valuationBound_3.matrixInProof_16 = Λ.q * ξ.matrixInProof_16 ∧
    isIntegralToSubring s ((Λ.q : ℝ≥0) • z) ξ.valuationBound_3 = Λ.q * isIntegralToSubring (Λ.up 1 s) z ξ := by
  refine ⟨L2Filtration.matrixIdentity_92 _ _ _ (fun a b => submonoidEnd_2.valuationBound_3.map_inf a b) ξ η, ?_, ?_⟩
  · rw [matrixInProof_16, matrixInProof_16, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a => submonoidEnd_2.valuationBoundEqMul_2 _
  · exact (L2Filtration.ioiDegIdentity _ _ _ _ ξ).trans
      ((congrArg (L2Filtration.integratedDegree · ξ) (funext (submonoidEnd_2.valuationBoundEqMul s z))).trans (L2Filtration.mulIdentity_135 _ _ ξ))
theorem matrixIdentity_322 {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) :
    conePairing ξ η ≤ conePairing (ξ.valueNonnegPolynomialLe d) (η.valueNonnegPolynomialLe d) ∧ radius (ξ.valueNonnegPolynomialLe d) = radius ξ :=
  L2Filtration.matrixIdentity_18 (submonoidEnd_2.valueNonnegPolynomialLe d) (submonoidEnd_2.clsIdentitySubmonoidEndEq d) (submonoidEnd_2.submonoidEndEqTop_3 d) ξ η
end submonoidEnd
end BinaryForms
end ArithmeticProofFramework
