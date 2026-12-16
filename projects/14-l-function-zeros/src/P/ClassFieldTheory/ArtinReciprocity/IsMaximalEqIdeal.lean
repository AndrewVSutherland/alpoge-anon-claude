import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem oneNeZeroInProof_10 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K)) : EmbeddingOfIsRealCondition K F m 1 :=
  ⟨one_ne_zero, by simp, fun v _ => by simp⟩

private theorem aNeIsCoprime {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p)
    (I : Ideal (𝓞 K)) : I ≠ ⊥ → IsCoprime I m → ∃ A : Ideal (𝓞 F), A ≠ ⊥ ∧
      IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) A = I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd Ideal.zero_eq_bot h0
  | h₂ x hx =>
    intro _ _
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨⊤, top_ne_bot, ?_, Ideal.relNorm_top (𝓞 K)⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  | h₃ a p ha hp ih =>
    intro hNeInProof hcop
    have hp0 : p ≠ ⊥ := fun e => hNeInProof (by rw [e, Ideal.bot_mul])
    have ha0 : a ≠ ⊥ := fun e => hNeInProof (by rw [e, Ideal.mul_bot])
    have hpmImpl : IsCoprime p m := hcop.of_mul_left_left
    have ham : IsCoprime a m := hcop.of_mul_left_right
    have hIsMaximalEqIdeal : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
    obtain ⟨P, hP0, hPc, hSumMemRange⟩ := h p hIsMaximalEqIdeal hpmImpl
    obtain ⟨A, hA0Impl, hasCompactSupportInProof_5, hAn⟩ := ih ha0 ham
    refine ⟨P * A, fun e => (Ideal.mul_eq_bot.mp e).elim hP0 hA0Impl, hPc.mul_left hasCompactSupportInProof_5, ?_⟩
    rw [map_mul, hSumMemRange, hAn]

theorem oneBound_194 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (m : Ideal (𝓞 K))
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ∃ P : Ideal (𝓞 F), P ≠ ⊥ ∧
      IsCoprime P (m.map (algebraMap (𝓞 K) (𝓞 F))) ∧ Ideal.relNorm (𝓞 K) P = p) :
    cardQuotInProof K F m ≤ 1 := by
  have htop : IsCoprime (⊤ : Ideal (𝓞 F)) (m.map (algebraMap (𝓞 K) (𝓞 F))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hIsCoprimeEqBy : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  let T : IsCommMonObjPointConditionCondition K m := ⟨⊤, top_ne_bot, hIsCoprimeEqBy⟩
  have key : ∀ I : IsCommMonObjPointConditionCondition K m,
      Quot.mk (fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K F m I.1 J.1) I = Quot.mk _ T := by
    intro I
    apply Quot.sound
    obtain ⟨A, hA0Impl, hasCompactSupportInProof_5, hAn⟩ := aNeIsCoprime m h I.1 I.2.1 I.2.2
    refine ⟨1, 1, ⊤, A, oneNeZeroInProof_10 K F m, oneNeZeroInProof_10 K F m, top_ne_bot, hA0Impl, htop,
      hasCompactSupportInProof_5, ?_⟩
    simp [Ideal.relNorm_top (𝓞 K), hAn, T]
  have hsub : Subsingleton (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K F m I.1 J.1) := by
    refine ⟨fun x y => ?_⟩
    induction x using Quot.ind with
    | mk a =>
      induction y using Quot.ind with
      | mk b => exact (key a).trans (key b).symm
  have : Finite (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K F m I.1 J.1) := Finite.of_subsingleton
  exact Finite.card_le_one_iff_subsingleton.2 hsub

theorem isMaximalEqIdeal {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] [IsGalois K F] (hab : ∀ a b : Gal(F/K), a * b = b * a)
    {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (isDedekindDomainHeightOneSpectrum_8 : ¬ IdealIsMaximalCondition K F p) (h1 : valuationBound_3 K F p = 1) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ P.under (𝓞 K) = p ∧ Ideal.relNorm (𝓞 K) P = p := by
  obtain ⟨Q, isMaximalInProof_12, hIsOpenEqErase⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p
  have hAevalEqZero_3 : Q.under (𝓞 K) = p := hIsOpenEqErase.1.symm
  have := isMaximalInProof_12
  have := hIsOpenEqErase
  have := hp
  have hfr := isArithFrobAtValuationBound hab hp isDedekindDomainHeightOneSpectrum_8 Q hAevalEqZero_3
  rw [h1] at hfr
  have hfin : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := AlgHom.IsArithFrobAt.finite_quotient hfr
  have hx : ∀ x : 𝓞 F ⧸ Q, x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = x := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := hfr y
    simp only [MulSemiringAction.toAlgHom_apply, one_smul] at hy
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    exact hy
  rw [hAevalEqZero_3] at hx hfin
  set q := Nat.card (𝓞 K ⧸ p) with hq
  have hptImpl : p ≠ ⊤ := hp.ne_top
  have hq1Impl : 1 < q := Finite.one_lt_card
  let : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 F ⧸ Q) := Module.finite_of_finite (𝓞 K ⧸ p)
  let : Fintype (𝓞 F ⧸ Q) := Fintype.ofFinite _
  have hcard : Nat.card (𝓞 F ⧸ Q) ≤ q := by
    have hNeInProof := FiniteField.X_pow_card_sub_X_ne_zero (K' := 𝓞 F ⧸ Q) hq1Impl
    have hsub : (Finset.univ : Finset (𝓞 F ⧸ Q)).val ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ Q)).roots := by
      intro a _
      rw [Polynomial.mem_roots hNeInProof]
      simp [hx a]
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hq1Impl, Finset.card_univ] at this
    rw [Nat.card_eq_fintype_card]
    exact this
  have hpowImpl : q ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 F ⧸ Q) := by
    have := Ideal.cardQuot_pow_inertiaDeg p Q (R := 𝓞 K)
    simpa [Submodule.cardQuot_apply, hq] using this
  have hf : Q.inertiaDeg (𝓞 K) = 1 := by
    have hpos := Ideal.inertiaDeg_pos Q (𝓞 K)
    by_contra hNeInProof
    have h2 : 2 ≤ Q.inertiaDeg (𝓞 K) := by omega
    have : q ^ 2 ≤ q ^ Q.inertiaDeg (𝓞 K) := Nat.pow_le_pow_right (by omega) h2
    have : q < q ^ 2 := by nlinarith
    omega
  refine ⟨Q, isMaximalInProof_12, hAevalEqZero_3, ?_⟩
  rw [Ideal.relNorm_eq_pow_of_isMaximal Q p, hf, pow_one]

end

end ArtinReciprocity

end DeductionImpl
