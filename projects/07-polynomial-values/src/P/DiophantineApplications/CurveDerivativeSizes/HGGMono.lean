module
public import P.DiophantineApplications.FunctionSizeBounds.PointsLePow2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement TranscendentalCardAntidiagonalTheory

theorem hGGMono : LiftLiftConditionCondition_4 := by
  intro hV G G' hL F K _ _ _ _ P t y D g H hM hD hP coeffInProof_61
  obtain ⟨hG, hGG'⟩ := hL
  have mono : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    ((iterateSuccPos G hG).2.2.2.1 i 99 g g hi le_rfl).trans (hGG' g)
  have mvPowerSeries_16 : ∀ i, i ≤ 99 → (G^[i] g : ℝ) ≤ G' g := fun i hi => by exact_mod_cast mono i hi
  have hH : 0 ≤ H := (heightNonneg_3 P 0 0).1.trans coeffInProof_61
  refine ⟨(pointsLePow_3 hV hG hM hP hD).trans (by exact_mod_cast mono 6 (by norm_num)), ?_⟩
  intro a b ha hb
  refine ⟨fun f hf => ?_, fun ha0 => ?_, fun hDa => ?_⟩
  · rcases hf with rfl | rfl | rfl | rfl
    · exact inlCondition (repIdentity_2 hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact inlCondition (repIdentity hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact inlCondition (repIdentity_6 hG hM hP coeffInProof_61 ha) (mono 4 (by norm_num))
        (by gcongr; simpa using mono 4 (by norm_num))
    · exact inlCondition (inlCondition_13 hG hM hP coeffInProof_61 hD ha) (mono 12 (by norm_num))
        (by gcongr; simpa using mono 12 (by norm_num))
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((pointsLePow hV hG hM hP coeffInProof_61 ha ha0).trans (by exact_mod_cast mono 6 (by norm_num)))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      have : 0 ≤ 1 + H + ht (valueImpl O t) + ht (valueImpl O y) := by
        have := valueNonneg_18 (valueImpl O t); have := valueNonneg_18 (valueImpl O y); linarith
      exact mul_le_mul_of_nonneg_right (mvPowerSeries_16 6 (by norm_num)) this
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((pointsLePow_2 hV hG hM hP coeffInProof_61 ha hb hDa).trans (by exact_mod_cast mono 20 (by norm_num)))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    have : 0 ≤ 1 + H + ht (valueImpl O a) := by have := valueNonneg_18 (valueImpl O a); linarith
    exact mul_le_mul_of_nonneg_right (mvPowerSeries_16 20 (by norm_num)) this

end Corollaries.Curves
