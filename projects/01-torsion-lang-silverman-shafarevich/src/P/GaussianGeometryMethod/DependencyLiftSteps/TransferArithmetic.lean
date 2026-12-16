import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.ResidueGeometry
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)

namespace SubmoduleSubgroupEquivCondition_2

private theorem inlInrEqMul {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    valuationLtOne S (inlInr_5 a a) 0 = √2 * valuationLtOne S a 0 := by
  unfold valuationLtOne singleIdentityLeD
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, inlInr_5, cardEqT]
  ring

end SubmoduleSubgroupEquivCondition_2

theorem transferArithmetic : HeightTransferDepConditionCondition_6 := by
  intro finishInProof transfer finishInProof_3 finishInProof_5 arithmeticCondition A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c hZImpl hy hc
  obtain ⟨hSubmoduleConditionIdentity, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, uXYInProof, hArithmetic_4, -, -, -, hArithmetic_3, -⟩ := Arithmetic.E.arithmeticElimInr
  choose I hI using hZImpl.1
  obtain ⟨V, I', hdisj, hV⟩ := uXYInProof (Finset.univ.biUnion I) z
  have elimInProof_171 : LocMeasureCondition (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := hArithmetic_4 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      hZImpl (fun _ => le_rfl) (by simp [eventProbability])
    simpa using h
  have hLocEqInr : ∀ β, Loc (V β) := fun β => elimInProof_171.1 (.inr β)
  obtain ⟨g, hoff⟩ := hArithmetic_3 Z V 0 hZImpl.1 hLocEqInr (by rw [hV.2]; exact hZImpl.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have relIndexInProof_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    omega
  have bGt := arithmeticCondition K hK
  have hSubmoduleConditionEqBGt : K.SubmoduleCondition_8 c (g • y) := (bGt.mv g y hSubmoduleConditionIdentity.1).2.2.1 c hSubmoduleConditionIdentity
  have ht := transfer K.S y (g • y) (bGt.low c y hSubmoduleConditionIdentity hQ) (bGt.low c (g • y) hSubmoduleConditionEqBGt hQ)
  refine ⟨g, V, elimInProof_171, ⟨?_, ?_⟩, SubmoduleSubgroupEquivCondition_2.inlInrEqMul K.S a⟩
  · have h := bGt.box c c y (g • y) hSubmoduleConditionIdentity hSubmoduleConditionEqBGt (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (finishInProof K.S).mono ((finishInProof K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.leMulOfOneLeLeftMulLeMulOfNonnegLe, hK.valueNonneg_10]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.MatrixConditionZModCondition P V w a (g • y) e (i * K.π) := by
        simpa using (finishInProof_3 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 hZImpl.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := finishInProof_5 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.algebraicIndependentEqZero hP hZImpl.1 hLocEqInr hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.oneBound_26])⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
