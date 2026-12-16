module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition2

@[expose] public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

universe u

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma valueEqZero_827 (vertex : (ι → ℤ) → ι) :
    addMonoidAlgebraOfCoeff vertex (0 : Finset ι → κ → addMonoidAlgebra_2 ι B) = 0 := by
  funext K l
  ext a
  simp [addMonoidAlgebraOfCoeff]

private lemma valueNonneg_336 {n : ℕ} {μ : κ → ℤ}
    {c : Finset ι → κ → addMonoidAlgebra_2 ι B} (hc : CardEqCardRenamingZIdentityVertex n c) (hμ : VertexCondition μ c)
    (htop : n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) (J : Finset ι) (l : κ)
    (a : ι → ℤ) (ha : a ∈ (c J l).coeff.support) : ∃ i, 0 ≤ a i := by
  by_cases hJImpl : ∃ i, i ∉ J
  · obtain ⟨i, hi⟩ := hJImpl
    exact ⟨i, hc.renamingZIdentity J l a ha i hi⟩
  push Not at hJImpl
  have hNeInProof : c J ≠ 0 := fun h => by simp [h] at ha
  have hn : n = Fintype.card ι := by
    rw [← hc.card_eq J hNeInProof, Finset.eq_univ_iff_forall.2 hJImpl, Finset.card_univ]
  by_contra hneg
  push Not at hneg
  have hle : ∑ i, a i ≤ ∑ _i : ι, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by linarith [hneg i]
  have := htop hn l
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hle
  linarith [hμ J l a ha]

theorem hconeArbitrary : ArithmeticAbelianHeightsCondition_385.{u} := by
  intro hcone hcc ι B κ _ _ _ _ n μ c hc hμ hδ htop
  obtain ⟨hb, hUseIdentity⟩ := hcc ι B κ (Classical.arbitrary ι) n μ c hc hμ
    (valueNonneg_336 hc hμ htop)
  refine ⟨_, hb, hUseIdentity, ?_⟩
  have h := hcone ι B κ (vertexInProof (Classical.arbitrary ι)) c
  rwa [hδ, valueEqZero_827, add_zero] at h

end Arithmetic.AbelianHeights.UniformCechExactness
