module
public import P.ThetaIntegralModels.JacobianMinorPatches.BasisDerivationCondition

public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial UniformCechExactness

private lemma arithmeticAbelianHeightsEq_7 {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M]
    [Module B M] (y : C → Module.End B M) (a : C) : endInProof_7 y {a} = y a := by
  simp [endInProof_7]

theorem idealQuotient_11 : LinearOrderIdealCondition_7 := by
  intro R K C _ _ _ _ _ 𝔞 x m hx hvImpl G hG hG0Impl
  obtain ⟨N', b, -, hb⟩ := hvImpl 0 (fun _ => Ideal.Quotient.mk 𝔞 G)
    (fun _ _ => ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩) (by
      intro J hJImpl
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hJImpl
      obtain ⟨n, hn⟩ := hx.castRingHomMemIdeal m G hG hG0Impl a
      refine ⟨n, ?_⟩
      simp only [filterCard, arithmeticAbelianHeightsEq_7, Finset.sum_singleton, Finset.filter_singleton,
        lt_self_iff_false, ite_false, Finset.card_empty, pow_zero, one_smul,
        LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
      simpa [← map_pow, ← map_mul] using (Ideal.Quotient.eq_zero_iff_mem.2 hn))
  have h := hb ∅ rfl
  simp only [endInProof_7, filterCard, Finset.sum_empty] at h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

end Arithmetic.AbelianHeights.PDerivationLifts
