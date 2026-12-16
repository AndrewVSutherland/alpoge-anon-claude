import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.Row
set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_9 : ProjectiveVarieties.MatrixMvPolynomialCondition_2 := by
  intro N c A _ G κ j
  have r := fun f => (ProjectiveVarieties.LieVanishingIdealCondition.row G (Fin.cons j κ) f :)
  refine ⟨fun f => ((r f).trans (ProjectiveVarieties.LieVanishingIdealCondition.natDegreeNeEval _ f _)).trans (Finset.sum_congr rfl fun i _ => congrArg _ (r _).symm), ProjectiveVarieties.LieVanishingIdealCondition.detEqZero G _, ProjectiveVarieties.LieVanishingIdealCondition.existsMvPolynomialAeval G κ j, fun d h i => ?_,
    fun B _ ψ f => ProjectiveVarieties.LieVanishingIdealCondition.aevalEquivEqMinpoly G _ ψ f⟩
  have q := ProjectiveVarieties.LieVanishingIdealCondition.expIdentity_32 (Fin.cons j κ) (fun l : Fin (c + 1) => (ProjectiveVarieties.LieVanishingIdealCondition.hom G h fun a => (Fin.cons j κ : Fin (c + 1) → Fin N) (l.succAbove a)).C_mul ((-1) ^ l.1)) i
  rw [← r] at q
  exact q
