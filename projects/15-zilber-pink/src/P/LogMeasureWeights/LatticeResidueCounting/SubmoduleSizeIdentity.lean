module
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.AddRightCancelHUTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}

theorem subMembership_23 (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : MixedSampleSpace) :
    T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
  ((T.exists_etale_mvPolynomialHom_castAdd_coord β N').choose_spec (coordVar Y 0 o) (coordVar Y 0 o) (coordVar (w.cardInProof_5 Y N') 2 o)
    (coordVar (w.cardInProof_5 Y N') 1 o)).mpr rfl

theorem mulIdentity_340 (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : MixedSampleSpace) :
    T.H * T.Yv β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hd := T.dvd _ (subMembership_23 T β (N' := N') o)
  rw [show T.Yv β N' o = hd.choose from dif_pos hd]
  exact hd.choose_spec.symm

theorem submoduleSizeIdentity_10 (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : MixedSampleSpace}
    (h₁ : T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o = T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o')
    (h₂ : T.IntermediateFieldFiniteDimensional_2 β N' (true, u + T.u P) o = T.IntermediateFieldFiniteDimensional_2 β N' (true, u + T.u P) o') :
    submoduleSize (w.cardInProof_6 Y N') o = submoduleSize (w.cardInProof_6 Y N') o' := by
  change T.U β N' o + u * T.Yv β N' o = T.U β N' o' + u * T.Yv β N' o' at h₁
  change T.U' β N' o + (u + T.u P) * T.Yv β N' o = T.U' β N' o' + (u + T.u P) * T.Yv β N' o' at h₂
  have hH : T.H ≠ 0 := fun h => T.unit P hP (by rw [h, map_zero])
  have hπ : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 := fun h => T.uIdentity_5 P hP (by rw [h, map_zero])
  have e₁ := mulIdentity_340 T β (N' := N') o
  have e₂ := mulIdentity_340 T β (N' := N') o'
  have key : (T.H + (T.m₀ : 𝓞 L) * T.u P) *
      ((T.U' β N' o - T.U β N' o) - (T.U' β N' o' - T.U β N' o')) = 0 := by
    linear_combination T.H * (h₂ - h₁) - T.u P * e₁ + T.u P * e₂
  have hD : T.U' β N' o - T.U β N' o = T.U' β N' o' - T.U β N' o' :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)
  have hy : T.Yv β N' o = T.Yv β N' o' := mul_left_cancel₀ hH (by rw [e₁, e₂, hD])
  have ha : T.U β N' o = T.U β N' o' := by
    rw [hy] at h₁
    exact add_right_cancel h₁
  have hb : T.U' β N' o = T.U' β N' o' := by linear_combination hD + ha
  have hU : T.submoduleExpIdentity_9 β N' o = T.submoduleExpIdentity_9 β N' o' := w.injectiveGt_3 β ha
  have hU' : T.submoduleExpIdentity_8 β N' o = T.submoduleExpIdentity_8 β N' o' := w.injectiveGt_3 β hb
  exact T.submoduleSize_2 β hY hN o o' (by rw [pairVariables, hU, hU'])

end ZeroFreeHalfPlane.Field.QuantitativeImpl.AddRightCancelHUTheory
