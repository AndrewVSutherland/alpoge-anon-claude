import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.SmoothVarietyCounts.TensorProductZeroLocus

set_option autoImplicit false

theorem ProjectiveVarieties.F.projectiveVarieties_17 : ProjectiveVarieties.F.BGtProperSummandNaturalData → ProjectiveVarieties.F.IsAlgClosedIdealCondition_3 := by
  intro o N k k₀ k₁ _ _ _ _ φ₀ φ₁ I h
  obtain ⟨L, _, matrixInProof_953, ψ₁, e⟩ := SubmoduleSubmonoidMatrixCondition_4.finrankEqWithTop φ₀ φ₁
  have p := SubmoduleSubmonoidMatrixCondition_4.up matrixInProof_953 h
  rw [SubmoduleSubmonoidMatrixCondition_4.ofRealIdentity_4, e, ← SubmoduleSubmonoidMatrixCondition_4.ofRealIdentity_4] at p
  let _ := ψ₁.toAlgebra
  rw [← (o.field N k₁ L (I.map (MvPolynomial.map φ₁))).1]
  exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ p
