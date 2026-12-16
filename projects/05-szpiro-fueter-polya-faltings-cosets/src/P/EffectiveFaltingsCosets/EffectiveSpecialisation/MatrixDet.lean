module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Closed
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OMembership
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.IsIntegralPos2
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.IsIntegralPos
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ONotMem

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem matrixDet_24 : CharZeroBasisCondition := by
  classical
  intro K _ _ n g D A hA hK w s f hw _ _ _ hdetImpl hMatrixGt_2
  refine isIntegralPos_3 A _ hdetImpl s fun I => ?_
  set y := (Matrix.of fun i => w (I i)).det / f
  by_cases hy0 : y = 0
  · exact ⟨1, one_pos, by rw [hy0, zero_pow one_ne_zero, zero_div]; exact isIntegral_zero⟩
  refine isIntegralPos_6 A (hdetImpl I) s (by_contra fun hs => ?_)
  have hAB : A ≤ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) :=
    fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
  have hSubalgebraEqBy_10 : (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))).FG := by
    obtain ⟨S, hS⟩ := hA
    refine ⟨insert y⁻¹ S, ?_⟩
    rw [Finset.coe_insert, ← Algebra.adjoin_insert_adjoin, hS]
  obtain ⟨O, δ, hO, hδ, hSMemO⟩ := oNotMem _ hSubalgebraEqBy_10
    (fun x => by obtain ⟨p, hp, q, hq, rfl⟩ := hK x; exact ⟨p, hAB hp, q, hAB hq, rfl⟩) hs
  exact hSMemO (oMembership_14 D A w s f hw hMatrixGt_2 O (fun a ha => hO a (hAB ha)) δ
    (fun a ha => hδ a (hAB ha)) I hy0 (hO _ (Algebra.subset_adjoin (Set.mem_insert _ _))))

end Corollaries.GeneratedCotangent
