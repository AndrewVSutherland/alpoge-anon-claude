import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory Arithmetic.AllDegreesForm MvPolynomial

theorem goal_of (h1 : PrimeDepCondition_25) (h2 : PrimeDepCondition_19) (h3 : PrimeDepCondition_18) : PrimeDepCondition_27 := by
  intro p _ ι _ _ dep c hc
  choose π₀ hmapImpl htrImpl using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) c hc N hN
  have hgeImpl : ∀ N hN τ γ, (submoduleDep_9 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) τ γ).map (π₀ N hN) =
      natDegreeEqPolynomial p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) N (submoduleDep_6 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) τ γ) := fun N hN τ γ => by
    simpa only [submoduleDep_9, submoduleDep_6, depIdentity_30, depIdentity_19, not_le] using hmapImpl N hN fun w => γ ≤ depInProof_15 p dep τ w
  have hle : ∀ N hN τ γ, (submoduleDep_10 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) τ γ).map (π₀ N hN) =
      natDegreeEqPolynomial p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) N (submoduleDep_7 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) τ γ) := fun N hN τ γ => by
    simpa only [submoduleDep_10, submoduleDep_7, depIdentity_30, depIdentity_19, not_le] using hmapImpl N hN fun w => depInProof_15 p dep τ w ≤ γ
  have hlt : ∀ N hN, (submoduleDep_13 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← depEqTop]
    simpa only [submoduleDep_13, submoduleDep_3, depIdentity_30, depIdentity_19, not_lt] using hmapImpl N hN fun w => depInProof_15 p dep 1 w < N
  have hENNRealEqBy : ∀ (y : Pt p ι (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) N hN (T : Finset ι) (θ : ℝ),
      ((submoduleDep_10 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 T) θ).map
          (LinearMap.mulLeft (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof_26 dep c (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) y))).map (π₀ N hN) =
        natDegreeEqPolynomial p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) N (submoduleDep_4 dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) y (valuationLtOne_2 T) θ) :=
    fun y N hN T θ => htrImpl N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact linearMapEqDep _ (hlt N hN) ((hgeImpl N hN 1 N).trans depEqBot)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact hENNRealEqBy _ N hN T θ
  · simp only [dite_eq_left hN]
    exact hgeImpl N hN τ γ
  · simp only [dite_eq_left hN]
    exact hENNRealEqBy y N hN T θ

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
