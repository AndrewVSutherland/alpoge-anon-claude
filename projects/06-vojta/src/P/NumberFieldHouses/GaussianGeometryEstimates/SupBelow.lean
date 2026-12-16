import P.NumberFieldHouses.GaussianGeometryEstimates.SubBelowCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubBelowCondition_2

theorem matrixIdentity_150 (K : Type) [CommRing K] :
    intMatrixCast K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem matrixDistinct (A : SubmoduleMaskElimMaskData) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.SubGenBotBotMemCases U) (h' : A.SubGenBotBotMemCases U') :
    A.B.relGrpOver P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') (SubmoduleSystem.GeneratedBy.directSumSubmodules h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem matrixEqRel_4 (A : SubmoduleMaskElimMaskData) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.relGrpOver P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') =
      (A.B.pl P).T.rel (A.B.grpOver P (U ⊔ U')) (A.B.grpOver P U ⊔ A.B.grpOver P U') := by
  rw [NumberFieldPrimesPlaceDegData.relGrpOver, matrixIdentity_150, SubmoduleSystem.Sub.directSumSubmodulesIdentity, A.B.subInProof_17, SubmoduleSystem.Sub.directSumSubmodulesIdentity]
  simp only [SubmoduleSystem.Sub.matrixEqS]

theorem polynomialIdentityEqFinrankBound_2 (A : SubmoduleMaskElimMaskData) (P : A.PrImpl) (U U' : A.M.Sub Unit) :
    RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊔ U')) (A.polynomialIdentity P U ⊔ A.polynomialIdentity P U') =
      ((A.finrankBound P).M.rel (A.polynomialIdentity P (U ⊔ U')) (A.polynomialIdentity P U ⊔ A.polynomialIdentity P U')).toReal := by
  have le : A.polynomialIdentity P U ⊔ A.polynomialIdentity P U' ≤ A.polynomialIdentity P (U ⊔ U') := (A.polynomialIdentity P).mono.le_map_sup U U'
  rw [FiniteMassSubmoduleSystem.subIdentity_3 le, FiniteMassSubmoduleSystem.relEqSub le]

theorem polynomialIdentityIdentity_30 (A : SubmoduleMaskElimMaskData) (P : A.PrImpl) (U U' : A.M.Sub Unit) :
    RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊓ U')) (A.polynomialIdentity P U ⊓ A.polynomialIdentity P U') =
      RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊔ U')) (A.polynomialIdentity P U ⊔ A.polynomialIdentity P U') := by
  have le₁ : A.polynomialIdentity P U ⊔ A.polynomialIdentity P U' ≤ A.polynomialIdentity P (U ⊔ U') := (A.polynomialIdentity P).mono.le_map_sup U U'
  have le₂ : A.polynomialIdentity P (U ⊓ U') ≤ A.polynomialIdentity P U ⊓ A.polynomialIdentity P U' := (A.polynomialIdentity P).mono.map_inf_le U U'
  rw [RealValuedLattice.supCommInfCommEq, FiniteMassSubmoduleSystem.subIdentity_3 le₁, FiniteMassSubmoduleSystem.subIdentity_3 le₂]
  have above := RealValuedLattice.val_sup_add_val_inf U U'
  have below := RealValuedLattice.val_sup_add_val_inf (A.polynomialIdentity P U) (A.polynomialIdentity P U')
  simp only [FiniteMassSubmoduleSystem.subCardEq, A.finrankBoundPolynomialIdentity] at above below ⊢
  linarith

theorem infinitePlaceLeLogHeight (A : SubmoduleMaskElimMaskData) {U U' : A.M.Sub Unit} (h : A.SubGenBotBotMemCases U) (h' : A.SubGenBotBotMemCases U') (P : Nat.Primes)
    (s : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P)) :
    ∑ τ ∈ s, RealValuedLattice.rankDistance (A.polynomialIdentity ⟨P, τ⟩ (U ⊔ U')) (A.polynomialIdentity ⟨P, τ⟩ U ⊔ A.polynomialIdentity ⟨P, τ⟩ U') ≤ A.dim * A.B.relGrpOver_2 P U U' := by
  have bound := A.B.polynomialIdentityBound P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U')
  have fin := matrixDistinct A P h h'
  rw [← NumberFieldPrimesPlaceDegData.relGrpOver] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FiniteMassSubmoduleSystem.relDistinct _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    matrixEqRel_4] at real
  simp only [matrixIdentity_150, SubmoduleSystem.Sub.directSumSubmodulesIdentity, A.B.polynomialIdentityIdentity_3, SubmoduleSystem.Sub.matrixEqS] at real
  rw [Finset.sum_congr rfl fun τ _ => polynomialIdentityEqFinrankBound_2 A ⟨P, τ⟩ U U']
  exact real

end SubBelowCondition_2

open SubBelowCondition_2 in
theorem supBelow : SubBelowCondition_2 := by
  intro A U U' h h'
  have sup : A.BelowInProof (fun P => RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊔ U')) (A.polynomialIdentity P U ⊔ A.polynomialIdentity P U')) (fun ℓ => A.B.relGrpOver_2 ℓ U U') :=
    ⟨fun P => by simp only [polynomialIdentityEqFinrankBound_2]; exact ENNReal.toReal_nonneg, infinitePlaceLeLogHeight A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [polynomialIdentityIdentity_30] using sup

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
