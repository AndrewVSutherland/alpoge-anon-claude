module
public import P.BinaryFormInterpolation.RationalMapPullbacks.GenFam
public import P.BinaryFormInterpolation.RationalMapPullbacks.VAddIdentity

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition.FibreIsCoprimeTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArtinLSeries.NatDegreeCMulLeOfMulRightRightTheory

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem vAddLeGenFam_2
    (H : ∀ (F G : K[X]) (𝔟 : SaturatedFamily M), IsCoprime F G → 1 ≤ maxNatDegree F G → 𝔟.HasFiniteDegree →
      onePoint_4 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) → ∀ z : M.F,
        (vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.isIntegralToSubring (toZeroMatrix (onePoint_4 F G ((0 : K) : OnePoint K))) z ≤
          (genFam F G (maxNatDegree F G) 𝔟).isIntegralToSubring (toZeroMatrix ((0 : K) : OnePoint K)) ((vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z))
    (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    (vAdd s (maxNatDegree F G) (elimVAdd (onePoint_4 F G s) F G) : ℝ) * 𝔟.isIntegralToSubring (toZeroMatrix (onePoint_4 F G s)) z ≤
      (genFam F G (maxNatDegree F G) 𝔟).isIntegralToSubring (toZeroMatrix s) ((vAdd s (maxNatDegree F G) (elimVAdd (onePoint_4 F G s) F G) : ℝ≥0) • z) := by
  classical
  have hF : F.natDegree ≤ maxNatDegree F G := le_max_left _ _
  have hG : G.natDegree ≤ maxNatDegree F G := le_max_right _ _
  obtain ⟨β, hβ⟩ := onePointEqT s
  obtain ⟨α, hα⟩ := onePointEqT (onePoint_4 F G s)
  have base := fun (N : Finset Unit) (A : ℕ) => isCoprimeEqRangeCoeff β (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => onePoint_4 F G s) hFG
  have hCoprimeIdentity := (base ∅ 0).1
  have fibre := fun (N : Finset Unit) (A : ℕ) => isCoprimeEqAdd α⁻¹ (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => onePoint_4 F G s) hCoprimeIdentity
  set hcoordEach := rangeCoeff_9 β (maxNatDegree F G) F with hF1Impl
  set submonoidInProof := rangeCoeff_9 β (maxNatDegree F G) G with hG1Impl
  set NumberFieldLamCondition := C ((α⁻¹ : GL (Fin 2) K) 1 0) * submonoidInProof + C ((α⁻¹ : GL (Fin 2) K) 1 1) * hcoordEach with hMap_2
  set G2 := C ((α⁻¹ : GL (Fin 2) K) 0 0) * submonoidInProof + C ((α⁻¹ : GL (Fin 2) K) 0 1) * hcoordEach with hG2Impl
  have hcop2 : IsCoprime NumberFieldLamCondition G2 := (fibre ∅ 0).1
  have hzeroImpl : (α⁻¹ : GL (Fin 2) K) • onePoint_4 F G s = ((0 : K) : OnePoint K) := by
    rw [← hα, inv_smul_smul]
  have hvalImpl : onePoint_4 NumberFieldLamCondition G2 ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    rw [(fibre ∅ 0).2.2, (base ∅ 0).2.2, hβ, hzeroImpl]
  have hMinpolyIdentity_2 : maxNatDegree hcoordEach submonoidInProof = maxNatDegree F G := by
    have := (base ∅ 0).2.1
    rw [emptyEqMul, emptyEqMul] at this
    omega
  have hNatDegreeEqComputeDegree : maxNatDegree NumberFieldLamCondition G2 = maxNatDegree F G := by
    have := (fibre ∅ 0).2.1
    rw [emptyEqMul, emptyEqMul] at this
    omega
  have hδ2 : 1 ≤ maxNatDegree NumberFieldLamCondition G2 := hNatDegreeEqComputeDegree ▸ hδ
  have hordImpl : vAdd s (maxNatDegree F G) (elimVAdd (onePoint_4 F G s) F G) =
      vAdd ((0 : K) : OnePoint K) (maxNatDegree NumberFieldLamCondition G2) (elimVAdd ((0 : K) : OnePoint K) NumberFieldLamCondition G2) := by
    apply vAddIdentity_29 (elimVAddNeZero hFG hδ _) (elimVAddNeZero hcop2 hδ2 _)
    have h1 := (base Finset.univ (vAdd s (maxNatDegree F G) (elimVAdd (onePoint_4 F G s) F G) +
      vAdd ((0 : K) : OnePoint K) (maxNatDegree NumberFieldLamCondition G2) (elimVAdd ((0 : K) : OnePoint K) NumberFieldLamCondition G2))).2.1
    have h2 := (fibre Finset.univ (vAdd s (maxNatDegree F G) (elimVAdd (onePoint_4 F G s) F G) +
      vAdd ((0 : K) : OnePoint K) (maxNatDegree NumberFieldLamCondition G2) (elimVAdd ((0 : K) : OnePoint K) NumberFieldLamCondition G2))).2.1
    rw [univEqStepBound, univEqStepBound] at h1 h2
    simp only [hβ, hzeroImpl] at h1 h2
    omega
  have hB : genFam NumberFieldLamCondition G2 (maxNatDegree F G) (𝔟.algebraMapInProof_7 α) = (genFam F G (maxNatDegree F G) 𝔟).algebraMapInProof_7 β := by
    apply SaturatedFamily.ext
    funext e
    show GradedFamily.famInProof_9 (famInProof_20 NumberFieldLamCondition G2 (maxNatDegree F G) (𝔟.algebraMapInProof_7 α).b) e =
      ((famInProof_20 F G (maxNatDegree F G) 𝔟.b).famInProof_9 e).map (symPowMatrix (β : Matrix (Fin 2) (Fin 2) K) e)
    rw [famIdentity_13]
    congr 1
    funext e'
    exact (famIdentity_17 α β hF hG rfl rfl 𝔟.b e').symm
  have hfin : (𝔟.algebraMapInProof_7 α).HasFiniteDegree := (SaturatedFamily.algebraMapIdentity_32 𝔟 α).2.1.2 hConstBound
  have hH := H NumberFieldLamCondition G2 (𝔟.algebraMapInProof_7 α) hcop2 hδ2 hfin hvalImpl z
  rw [hvalImpl, ← hordImpl, hNatDegreeEqComputeDegree, hB, MulIInfOfNeTendstoCofiniteTheory.algebraMapIdentity_152, MulIInfOfNeTendstoCofiniteTheory.algebraMapIdentity_152, hβ, hα] at hH
  exact hH

end ArtinLSeries.SubalgebraAbsoluteValueCondition.FibreIsCoprimeTheory
