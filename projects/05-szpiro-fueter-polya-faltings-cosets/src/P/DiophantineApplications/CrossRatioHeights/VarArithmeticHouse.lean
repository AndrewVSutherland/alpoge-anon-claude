module
public import P.DiophantineApplications.CrossRatioHeights.DepConditionLiouvilleCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open Module

namespace DepConditionLiouvilleCondition

theorem leTransInProof_2 {F : Type} [Field F] {δ : ℕ} {f : MvPolynomialIsHomogeneousAlgebraic_2 F δ} {B B' : ℕ} (h : f.ProjectivizationLiftCondition B)
    (hB : B ≤ B') : f.ProjectivizationLiftCondition B' :=
  le_trans h (by exact_mod_cast hB)

theorem finrankBound_65 {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) :
    finrank ℚ E ≤ finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E F]
  exact Nat.le_mul_of_pos_right _ Module.finrank_pos

end DepConditionLiouvilleCondition

open DepConditionLiouvilleCondition in
theorem varArithmeticHouse : DepConditionLiouvilleCondition := by
  intro naturalInProof_50 hMin dInProof_2 toSInProof boundsInProof interInProof_3 H δ hδ d
  classical
  let Bd : ℕ → ℕ := fun d' => Classical.choose (H δ hδ d')
  refine ⟨max (2 * δ + 2) ((Finset.range (d + 1)).sup Bd), ?_⟩
  intro F _ _ hF f
  by_cases hf : f.ProjectivizationLiftCondition (2 * δ + 2)
  · exact leTransInProof_2 hf (le_max_left _ _)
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
  have hcountImpl : h.ProjectivizationLiftCondition (Bd (finrank ℚ E)) :=
    Classical.choose_spec (H δ hδ (finrank ℚ E)) E rfl h hnorm
  refine leTransInProof_2 (boundsInProof F E δ g h c hc hh hsub _ hcountImpl) ?_
  exact le_trans (Finset.le_sup (f := Bd) (Finset.mem_range.2 (by omega))) (le_max_right _ _)

end Arithmetic.PreperiodicPoints
