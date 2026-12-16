module
public import P.AbcPolynomialMethod.AbcNullCertificates.FactorialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_15

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem addMembership_28 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (h : P ∈ submoduleInProof_85 p K m θ e g) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    D p K I P ∈ submoduleInProof_85 p K m θ e (g - (e + m + 1) * asIdealEqP p 1 I) := by
  simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, mulEqDepIdentity, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdegImpl : asIdealEqP p 1 L = asIdealEqP p 1 J + asIdealEqP p 1 I := by
    have htwImpl : mapDomainEqDegree p L = mapDomainEqDegree p J + mapDomainEqDegree p I := by simpa using hL
    simp only [depIdentity, htwImpl, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [submoduleInProof_101, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hdegImpl]; ring

end PrimeWittVectorCondition_15

open PrimeWittVectorCondition_15 in
theorem degreeNonnegZeroLeOne : PrimeWittVectorCondition_15 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [submoduleInProof_78, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hvImpl⟩ := hP
  refine ⟨?_, fun v e he torsionPoints_2 => ?_⟩
  · have h := depMembership I hd
    rw [depIffSupport] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := addMembership_28 (hvImpl v e he torsionPoints_2) I
    simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hJImpl := h J
    rw [submoduleInProof_101, mem_restrictSupport_iff] at hJImpl ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hJImpl ha)
    have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ 2 * (m + 1) * e * asIdealEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * asIdealEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end Arithmetic.BinaryForms.MonicCondition
