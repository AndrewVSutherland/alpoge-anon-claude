import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.ArtinReciprocity.FinrankLocalIndex
import P.ClassFieldTheory.ArtinReciprocity.IsMaximalEqIdeal

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem idealDistinct_6 [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ ArtinReciprocity.IdealIsMaximalCondition K L p)
    (S : Finset (Ideal (𝓞 K)))
    (isIntegralInProof_184 : ∀ p ∈ S, ArtinReciprocity.valuationBound_3 K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hIsMaximalEqIdeal : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p hIsMaximalEqIdeal Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := ArtinReciprocity.isMaximalEqIdeal hab hIsMaximalEqIdeal (isDedekindDomainHeightOneSpectrum_8 p hIsMaximalEqIdeal)
      (isIntegralInProof_184 p hpS)
    obtain ⟨MatrixFrameConeData, hHsuppLeTrans, hOneLePow⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * MatrixFrameConeData, mul_ne_zero hP0 hHsuppLeTrans, ?_⟩
    rw [map_mul, hP, hOneLePow]

theorem finrankEqOne [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ ArtinReciprocity.IdealIsMaximalCondition K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hclImpl : ArtinReciprocity.NormIndex.IdealSpanCondition_4 K (· ∈ S)) (isIntegralInProof_184 : ∀ p ∈ S, ArtinReciprocity.valuationBound_3 K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, hdivImpl, hle⟩ := ArtinReciprocity.finrankLocalIndex K L hcyc
  have hTopIdentity_51 : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact isDedekindDomainHeightOneSpectrum_8 p hp ((hdivImpl p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq hTopIdentity_51.symm)
  have logInProof_154 : ∀ a : 𝓞 K, a ≠ 0 → ArtinReciprocity.EmbeddingOfIsRealCondition K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : ArtinReciprocity.cardQuotInProof K L ⊤ ≤ 1 := by
    unfold ArtinReciprocity.cardQuotInProof
    have key : ∀ I : ArtinReciprocity.IsCommMonObjPointConditionCondition K ⊤, ArtinReciprocity.IdealIsCoprimeCondition K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, hJImpl, heq, hsupp⟩ := hclImpl I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := idealDistinct_6 hcyc isDedekindDomainHeightOneSpectrum_8 S isIntegralInProof_184 J hJImpl hsupp
      refine ⟨a, b, ⊤, B, logInProof_154 a ha, logInProof_154 b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : ArtinReciprocity.IsCommMonObjPointConditionCondition K ⊤ => ArtinReciprocity.IdealIsCoprimeCondition K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : ArtinReciprocity.IsCommMonObjPointConditionCondition K ⊤ => ArtinReciprocity.IdealIsCoprimeCondition K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : ArtinReciprocity.IsCommMonObjPointConditionCondition K ⊤ => ArtinReciprocity.IdealIsCoprimeCondition K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : ArtinReciprocity.IsCommMonObjPointConditionCondition K ⊤ => ArtinReciprocity.IdealIsCoprimeCondition K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
