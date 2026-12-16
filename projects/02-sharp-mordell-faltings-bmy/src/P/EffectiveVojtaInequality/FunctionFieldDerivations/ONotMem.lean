module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.MulIdentity
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.AevalEqOne
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.MulEqOne
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.OneStrictBound

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

theorem oNotMem {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {s : K}
    (h : ¬ IsIntegral A s⁻¹) :
    ∃ (O : ValuationSubring K) (δ : Derivation ℚ K K),
      (∀ a ∈ A, a ∈ O) ∧ (∀ a ∈ A, δ a ∈ O) ∧ δ s / s ∉ O := by
  obtain ⟨n, T, q, v, R, B, e, hT, hq, hvs, polynomialAeval_26, hR, hB, hBe, integralClosureAdjoin, hunit, hAB⟩ :=
    mulIdentity_749 A hA hK h
  have hAlgebraMapMemO : R ≤ B := fun r hr =>
    (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  obtain ⟨d, hdR, hDLeN, hDLtQ⟩ :=
    aevalEqOne_3 _ T hT q hq v R B e hR hAlgebraMapMemO hBe integralClosureAdjoin
  obtain ⟨h1, h2⟩ :=
    mulEqOne_66 v R B hAlgebraMapMemO integralClosureAdjoin (fun b hb => (hB b).mp hb) hunit d hdR hDLeN
      polynomialAeval_26 hDLtQ
  obtain ⟨δ, hAlgebraMapEqAeval_3, hdmemInProof⟩ := oneStrictBound_21 v (B : Set K) d _ h1 h2
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hvs
  have hvs' : v s < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ ((Valuation.pos_iff v).mpr hs0)).mp hvs
  refine ⟨v.valuationSubring, δ,
    fun a ha => (v.mem_valuationSubring_iff a).mpr (integralClosureAdjoin a (hAB a ha)),
    fun a ha => (v.mem_valuationSubring_iff _).mpr (hAlgebraMapEqAeval_3 a (hAB a ha)), ?_⟩
  rw [v.mem_valuationSubring_iff]
  exact not_le.mpr (hdmemInProof s hs0 hvs')

end Corollaries.GeneratedCotangent
