module
public import P.DiophantineApplications.BinaryPolynomialValues.HdiagHswap
public import P.DiophantineApplications.BinaryPolynomialValues.PNeTotalDegree
public import P.DiophantineApplications.BinaryPolynomialValues.RangeEqAlgebraMap

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial CSubSumFintypeTheory

theorem hprodAlgebraMap : BinaryPolynomialMinpolyCondition := by
  intro f k a htop ha hk hm
  obtain ⟨c, R, hc, hR, hfR⟩ := cNeTotalDegree f k a (by omega) htop ha hm
  obtain ⟨K, τ, α, α', hαa, hαα', hEqInProof_51, hdiagInProof, hfix, hsum, hprodImpl⟩ := rangeEqAlgebraMap a ha
  have hq : map (algebraMap ℚ K) (reprIff a) = (X 0 - C α * X 1) * (X 0 - C α' * X 1) := by
    have h1 : algebraMap ℚ K ((minpoly ℚ a).coeff 1) = -(α + α') := by rw [hsum, neg_neg]
    simp only [reprIff, map_add, map_mul, map_pow, map_X, map_C, h1, ← hprodImpl]
    simp only [C_neg, C_add]
    ring
  have hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k +
        map (algebraMap ℚ K) R := by
    rw [hfR, map_add, map_mul, map_pow, map_C, hq]
  have hRK : (map (algebraMap ℚ K) R).totalDegree < 2 * k := by
    rwa [totalDegree, support_map_of_injective _ (algebraMap ℚ K).injective]
  rcases sMemEval τ α α' hαα' hEqInProof_51 hdiagInProof hfix f k hk c hc _ hRK hf with h | ⟨F, b, hFf, hsupp, hkkImpl, hlt⟩
  · exact Or.inl h
  · right
    set j : K →+* ℝ := (IntermediateField.val K).toRingHom with hJInvEqPow
    have hj : Function.Injective j := j.injective
    have hjaImpl : j α = a := hαa
    refine ⟨j b, map j F, j α', j (τ b), fun h => hαα' (hj (h.trans hjaImpl.symm).symm), ?_, ?_, ?_, ?_⟩
    · have h1 : map (algebraMap ℚ ℝ) f = map j (map (algebraMap ℚ K) f) := by
        have : j.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
        rw [map_map, this]
      rw [h1, hFf, mvPolynomialIdentity_136, hjaImpl]
      rfl
    · intro m hm'
      rw [support_map_of_injective _ hj] at hm'
      exact hsupp m hm'
    · rw [support_map_of_injective _ hj]; exact hkkImpl
    · rw [support_map_of_injective _ hj]; exact hlt

end Arithmetic.Deduction.BinaryValues
