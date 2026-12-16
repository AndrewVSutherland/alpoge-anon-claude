module
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem canonicalHeightsIdentity_4 {D : Dv k F} (hD : 2 * (genusImpl k F : ℤ) + 1 ≤ D.degree) (P Q : valuationSubringInProof k F) :
    (canonicalHeights_2 (D - mvPolynomialEqAeval P - mvPolynomialEqAeval Q) : ℤ) = canonicalHeights_2 D - 2 := by
  obtain ⟨ω, W, hW⟩ := valuationSubringIdentity_2 (k := k) (F := F)
  have hC := hW.canonInProof
  have hNatDegreeIdentity := hC.asIdealEqP.1
  have key : ∀ E : Dv k F, 2 * (genusImpl k F : ℤ) - 2 < E.degree →
      (canonicalHeights_2 E : ℤ) + genusImpl k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : canonicalHeights_2 (W - E) = 0 := by
      rw [canonicalHeights_2, botIdentity_4 (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (mvPolynomialEqAeval P : Dv k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (mvPolynomialEqAeval Q : Dv k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - mvPolynomialEqAeval P - mvPolynomialEqAeval Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end FunctionFieldDifferentials
