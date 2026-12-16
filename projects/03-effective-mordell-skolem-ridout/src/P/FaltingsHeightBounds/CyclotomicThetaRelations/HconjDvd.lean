module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem eqZeroOrPosOnePos_3 (hfacts : SubfieldCondition_3)
    (hdesc : ∀ g M : ℕ, SubmoduleSpanCondition_29 g M)
    (htwist : ∀ (g M : ℕ) (hM : 0 < M), CoprimeMvPolynomialCondition_3 g M hM)
    (hreflInProof : SubfieldConditionCondition) (hreflInProof_3 : ArithmeticAbelianHeightsCondition_163)
    (hB : ZeroLocusEvalCondition) (hχ : MatrixSiegelCondition_2) (hT : CoprimeToEmbeddingCondition)
    (hvImpl : MatrixSiegelCondition_12) (hValuationIff : MatrixSiegelCondition_39) (hscImpl : ExpModLtCondition)
    (algebraMapAdjoinRoot : ArithmeticAbelianHeightsCondition_101) (hhom : MatrixSiegelCondition_140)
    (hprime : MatrixSiegelCondition_19) (hdescInProof_5 : MatrixSiegelCondition_24) (hpeq : IdealMvPolynomialCondition_29)
    (hreflInProof_2 : IdealMvPolynomialCondition_51) (hzeroImpl : ArithmeticAbelianHeightsCondition_100) : ArithmeticAbelianHeightsCondition_38 := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => hzeroImpl M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := hreflInProof_3 hB hχ hT hvImpl hValuationIff hscImpl g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have h2InProof_3 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h2InProof_3
  exact algebraMapAdjoinRoot hhom hprime hdescInProof_5 hpeq hreflInProof_2 g M hM hg h2 h2InProof_3
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (hreflInProof hfacts g M hM (hdesc g M) (htwist g M hM)))

theorem hconjDvd (isIntegralInProof_181 : ArithmeticAbelianHeightsCondition_135)
    (hcyc : IsPrimitiveRootExpCondition) (hbij : CoprimeModLtCondition) (hscImpl : ExpModLtCondition)
    (hrefl : MatrixEquivCondition_3) (evenIffTwoDvd : ArithmeticAbelianHeightsCondition_139) (fIdentity : NumberFieldCondition_17)
    (hconj : ArithmeticAbelianHeightsCondition_38)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ MatrixSiegelCondition_61 g M hM N₁) : ArithmeticAbelianHeightsCondition_21 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, hComputable, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, isIntegralInProof_181 hcyc hbij hscImpl hrefl g M hM N₁ (evenIffTwoDvd hcyc fIdentity g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end Arithmetic.AbelianHeights
