module
public import P.DiophantineApplications.CrossRatioHeights.PrimrecRangeCondition
public import P.DiophantineApplications.CrossRatioHeights.VarArithmeticHouse

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

open Arithmetic.PreperiodicPoints Arithmetic.PreperiodicPoints.DepConditionLiouvilleCondition Module

namespace ArithmeticConditionCondition_97

theorem addLeRange_7 (B : ℕ → ℕ → ℕ) (δ d : ℕ) :
    2 * δ + 2 ≤ rangeInProof_13 B δ d := by
  unfold rangeInProof_13
  omega

theorem rangeBound_90 (B : ℕ → ℕ → ℕ) {δ d d' : ℕ} (hd : d' ≤ d) :
    B δ d' ≤ rangeInProof_13 B δ d := by
  unfold rangeInProof_13
  have : B δ d' ≤ ∑ d'' ∈ Finset.range (d + 1), B δ d'' :=
    Finset.single_le_sum (f := fun d'' => B δ d'') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

end ArithmeticConditionCondition_97

open ArithmeticConditionCondition_97 in
theorem leTransInProof_9 : ArithmeticConditionCondition_97 := by
  intro naturalInProof_50 hMin dInProof_2 toSInProof boundsInProof interInProof_3 B H δ hδ d F _ _ hF f
  classical
  by_cases hf : f.ProjectivizationLiftCondition (2 * δ + 2)
  · exact leTransInProof_2 hf (addLeRange_7 B δ d)
  have hf2 : ¬ f.ProjectivizationLiftCondition 2 := fun h => hf (leTransInProof_2 h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← naturalInProof_50 F δ f g M _ hfg]
  have hg2 : ¬ g.ProjectivizationLiftCondition (2 * δ + 2) := fun h => hf ((naturalInProof_50 F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.LiftCondition_2 ![t, 1]}
  have hsub : ∀ t : F, g.LiftCondition_2 ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, hMulLeJ⟩ := dInProof_2 F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := toSInProof F E δ g c hc hMulLeJ
  have hnorm : h.SubMatrixLowRelEqCases := interInProof_3 F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have hSubmoduleIdentity_3 : finrank ℚ E ≤ d := hF ▸ finrankBound_65 E
  have hcountImpl : h.ProjectivizationLiftCondition (B δ (finrank ℚ E)) := H δ hδ (finrank ℚ E) E rfl h hnorm
  exact leTransInProof_2 (boundsInProof F E δ g h c hc hh hsub _ hcountImpl) (rangeBound_90 B hSubmoduleIdentity_3)

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
