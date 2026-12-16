module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Continuous

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OfLeAddMulLipschitzWithTheory

theorem isClosedLeClosureSubsetLe_2 {F G : submonoidEnd Λ M → submonoidEnd Λ M → ℝ} (hF : Continuous fun p : submonoidEnd Λ M × submonoidEnd Λ M => F p.1 p.2)
    (hG : Continuous fun p : submonoidEnd Λ M × submonoidEnd Λ M => G p.1 p.2)
    (h : ∀ f (c c' : SaturatedFiltration M), F (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) ≤ G (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f)) (ξ η : submonoidEnd Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := submonoidEnd.isAdmissibleEqRange ξ η (half_pos hε) 0
  exact ⟨(c.submonoidEnd_3 Λ f, c'.submonoidEnd_3 Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

theorem continuousFstLe {F G : submonoidEnd Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : SaturatedFiltration M), F (c.submonoidEnd_3 Λ f) ≤ G (c.submonoidEnd_3 Λ f)) (ξ : submonoidEnd Λ M) : F ξ ≤ G ξ :=
  isClosedLeClosureSubsetLe_2 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F)

theorem valueEqZero_29 : submonoidEnd.isIntegralToSubring s (0 : M.F) ξ = 0 := by
  have hc : submonoidEnd.coeffEqSupport Λ (0 : M.F) = 0 := iffDistEqZeroDistIdentity.1 (by rw [← submonoidEnd.matrixIdentityMatrixEq _ s, submonoidEnd.zIdentity_3, valueEqZero_8])
  have h0 (x : submonoidEnd_2 Λ M) : submonoidEnd_2.isIntegralToSubring s (0 : M.F) x = 0 := le_antisymm
    (by simpa [matrixEqZero] using submonoidEndLeMatrix_4 s 0 x)
    (by simpa [hc, matrixEqZero] using matrixLeSubmonoidEnd_3 s 0 x)
  simp [submonoidEnd.isIntegralToSubring, L2Filtration.integratedDegree, h0]

theorem subLeDist_5 : submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z η ≤ radius z * dist ξ η := by
  have clip (A : ℝ≥0) : submonoidEnd.isIntegralToSubring s (z.truncate A) ξ - submonoidEnd.isIntegralToSubring s (z.truncate A) η ≤ radius (z.truncate A) * dist ξ η := by
    refine isClosedLeClosureSubsetLe_2 (F := fun ξ η => submonoidEnd.isIntegralToSubring s (z.truncate A) ξ - submonoidEnd.isIntegralToSubring s (z.truncate A) η)
      (G := fun ξ η => radius (z.truncate A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' => ?_) ξ η
    · exact ((continuousInProof_16 s z A).comp continuous_fst).sub
        ((continuousInProof_16 s z A).comp continuous_snd)
    · have q := subLeDist_14 (Λ := Λ) c c' f s (z.truncate A) 0
      rwa [valueEqZero_29, valueEqZero_29, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((tendstoGtAtTop_13 ξ s z).sub (tendstoGtAtTop_13 η s z))
    (((L2Filtration.tendstoGeAtTop z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuousInProof_8 : Continuous (submonoidEnd.isIntegralToSubring s z : submonoidEnd Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (radius z).toNNReal) fun ξ η => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (valueNonneg z)]
  exact ⟨subLeDist_5 ξ η s z, dist_comm ξ η ▸ subLeDist_5 η ξ s z⟩

theorem continuousGt_7 : Continuous fun ξ : submonoidEnd Λ M => ξ.ringHomBound s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => by simpa using submonoidEnd.distBound_21 ξ η s).continuous

end OfLeAddMulLipschitzWithTheory
end BinaryForms
end ArithmeticProofFramework
