import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.TrdegIntermediateFields.ScalarColumnImage

set_option autoImplicit false
namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory
open UniformBounds ValuationHeightToolkit UniformBoundedness.ReductionModP.J Set

theorem pts_3 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) : UniformPoints.SubringCharZeroCondition_5 := by
  rintro k K _ _ _ _ fg σ _ _ z D f ι _ x O b J π m c e g w ⟨a, x1⟩ ⟨b0Impl, submoduleInProof_8, u, i, d, hu⟩ efImpl un valuationLtOne le
  obtain ⟨o, -, -, up, -⟩ := uniformBounds k K fg σ O u i d
  obtain ⟨finsuppStrictBound, polynomialInProof, -⟩ := uniformPoints_11 k K fg σ z D f O _ o.2 efImpl
  obtain ⟨g1, g2⟩ := addGtCard vEqZero valuationIff aevalEqPolynomial uniformBounds_2 f b0Impl (y := fun a => x (J a) / x b) (fun j => ⟨J j, rfl⟩) hu finsuppStrictBound valuationLtOne
  have vb : 0 < O.valuation (x b) := (Valuation.pos_iff _).2 b0Impl
  have l : ∀ j, O.valuation (x j) ≤ O.valuation (x b) := fun j => by
    have := (O.valuation_le_one_iff _).2 (submoduleInProof_8 j)
    rwa [map_div₀, div_le_one₀ vb] at this
  have n0 : x b ^ c * w ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ b0Impl) (pow_ne_zero _ finsuppStrictBound)
  have valuationLeOne : 0 < O.valuation (x b ^ c * w ^ m) := (Valuation.pos_iff _).2 n0
  rcases lt_or_ge (O.valuation (g / (x b ^ c * w ^ m))) 1 with q | q
  · refine ⟨_, g2, ?_⟩
    have p : IooCarrierCondition O (Function.update u i π i) := by rwa [Function.update_self]
    obtain ⟨-, D', f', ch, mvPolynomialIff⟩ := evalEqPow vEqZero aevalEqPolynomial f (up π un) p
    have comapInProof := drop o.2 (mvPolynomialIff i) un (by simpa using f'.dual i i) (N := e) (by
      rw [map_div₀, le_div_iff₀ valuationLeOne, ← map_pow, ← map_mul, ← mul_assoc]
      exact le) q
    have wl : O.valuation w ≤ O.valuation (evalInProof D (Function.update u i π)) := by
      simpa using ((uniformBounds_2 k K fg σ z D f O o).2.1 _ i 1 w 1 (up π un) p).1 ⟨_, efImpl.1, by simp [w]⟩
    rw [← Function.update_idem (a := i) π _ u, ch (Function.update _ _ _), valuationEqOne_6 f'.dual,
      show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 1) * (w * π ^ e) by ring, map_mul, map_mul _ (_ * _), map_mul _ w, map_mul _ (evalInProof D _), map_pow _ π]
    exact mul_le_mul' le_rfl (mul_le_mul' wl comapInProof)
  · refine ⟨_, g1, ?_⟩
    rw [map_div₀, one_le_div₀ valuationLeOne] at q
    rw [show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = π ^ e * (x b ^ c * w ^ m) * (x b ^ (2 * Fintype.card σ) * w) ^ 2 by ring, map_mul, map_mul _ g, map_mul, map_pow]
    exact mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one' un.2.1.le e)).trans q) le_rfl
end UniformPoints.ValuationLeOneIffPowLePowLeftTheory
