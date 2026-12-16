module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothModels.HlowerEqFunctionField

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal

private def pointsInProof_10 : PointsImpl AlgebraicClosureCarrier where
  P _ _ _ := .of PUnit
  map _ := 0
  pt _ := 0
  injective a b _ := AlgHom.ext fun c => (a.commutes c).trans (b.commutes c).symm
  map_pt _ _ := rfl
  add a _ h := ⟨a, rfl, h⟩
  neg := ⟨AlgHom.id _ _, rfl⟩

public theorem eqZeroOrPosDim : TagConditionCondition_3 := by
  intro K₀ hB hS hP hI ⟨R, C, hZImpl⟩ K _ A m hm
  obtain h₀ | hg := Nat.eq_zero_or_pos A.dim
  · obtain ⟨ψ, hψ, evalEqFderiv⟩ := IntermediateFieldAlgebraicClosure_14.existsRingEquivOfBijective (algebraMap K AlgebraicClosureCarrier) ((K₀.small K A).1 h₀).2 h₀
      (m.coeff : A.functionField) (fun j => m.coord j) (by simpa using m.coeff_ne_zero)
    have r := IntermediateFieldAlgebraicClosure_14.coeffGtCoord K₀.dualInProof_8 K₀.dualInProof_15 hψ m hm
    exact ⟨AlgebraicClosureCarrier, _, _, ψ, pointsInProof_10, hψ, evalEqFderiv, ⟨r.1, r.2.1, fun _ _ _ a b c _ _ =>
      .inl (by rw [pointsInProof_10.injective c a rfl])⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨_, τ, k, u, W, T, k₀, hτ, -, hu, -⟩ := hZImpl 0 K A
  obtain ⟨M₀, hDual_33, hω⟩ := K₀.dualInProof
  have hM : 0 < 2 * k * M₀ A.dim := by have := hDual_33 A.dim; positivity
  have mulBoundInProof_3 : Even (2 * k * M₀ A.dim) := (even_two.mul_right k).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.dualInProof_24 _ _ hM τ mulBoundInProof_3 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ mulBoundInProof_3 hτ E x hx hg (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := hB _ _ hM τ mulBoundInProof_3 hτ E x hx K A _ k u hu ((dvd_mul_left k 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dualInProof_21 E F a j _ φ₀ x₀ sp
  have r := IntermediateFieldAlgebraicClosure_14.coeffGtCoord K₀.dualInProof_8 K₀.dualInProof_15 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  have sum := hS _ _ hM τ mulBoundInProof_3 hτ E x hx K F A _ u ψ j hg b
  obtain ⟨G, hG⟩ := hP K F A _ ψ _ b.closure sum
  obtain ⟨⟨Φ, _, _, i₁, i₂, -, -, -, φ', x', p, -, -, -, -, hEqInProof_40⟩, -⟩ := sum
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨t, -⟩ := (K₀.dualInProof_11 K (algebraMap K AlgebraicClosureCarrier)).1 w
  exact ⟨F, _, _, ψ, G, b.closure, K₀.dualInProof_16.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, hI F G t _ _ _ Φ i₁ i₂ φ' x' r p hEqInProof_40, hG⟩

end Arithmetic.AbelianHeights.SmoothPlaces
