import P.PadicFrobeniusMethod.FrobeniusEigenvalues.UVal
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SelAddBound
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces.A
open IntermediateField Matrix
variable {p : ℕ} [Fact p.Prime]

theorem monicEqAlgebraMap (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ F : Subfield ℂ, ζ ∈ F → ∀ a ∈ K, a ∈ F := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun F h a ha => ?_⟩
  have le : ℚ⟮z⟯ ≤ (F.comap K.val.toRingHom).toIntermediateField fun q => by
      show ((algebraMap ℚ K q : K) : ℂ) ∈ F
      simp := adjoin_simple_le_iff.2 h
  exact le (hz ▸ mem_top : (⟨a, ha⟩ : K) ∈ ℚ⟮z⟯)
theorem subEqZeroEqZeroEq (u u' : mvPolynomialInProof_6 p) (s : ℂ →+* ℂ) (h : ∀ a, u'.v.ν (s a) = u.v.ν a) (b : ℚ_[p]) : s (u.j b) = u'.j b := by
  rw [← sub_eq_zero, ← u'.v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (u'.v.ν.nonneg _)
  obtain ⟨q, hq⟩ := Padic.rat_dense p b (half_pos e)
  have : s (u.j b) - u'.j b = s (u.j (b - q)) - u'.j (b - q) := by simp
  have t := u'.v.ν.sub_le_add (s (u.j (b - q))) (u'.j (b - q))
  rw [h, (u.hj _).2, (u'.hj _).2] at t
  rw [this]; linarith
theorem valuationStrictBound_2 {u : mvPolynomialInProof_6 p} {w : matrixInProof_3.valuationSubringInProof p} (e : submoduleInProof_12 u w) {x : ℂ} : w.V.valuation x < 1 ↔ u.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (u.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e]
theorem tendstoGtCompletion (adjoinEqIntermediateField : MatrixRangeCondition) {u : mvPolynomialInProof_6 p} {w : matrixInProof_3.valuationSubringInProof p} (e : submoduleInProof_12 u w) : IsAdicComplete (Ideal.span {(p : w.V)}) w.V := by
  obtain ⟨w', e', c⟩ := (adjoinEqIntermediateField.2.1 p u).2
  have : w'.V = w.V := ValuationSubring.ext _ _ fun x => (e' x).trans (e x).symm
  exact this ▸ c
theorem trdegEqAdd {D : Dt} (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_3.algebraicIndependentEqZero (D := D) (D' := D) 1 y = y := by
  rw [matrixInProof_3.algebraicIndependentEqZero, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem hk1Impl (D : Dt) : matrixInProof_3.DenEqvCondition D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y hy => by show matrixInProof_3.algebraicIndependentEqZero 1 y ∈ _; rwa [trdegEqAdd]⟩
  refine ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp

end PureShimura.PadicPlaces.A
