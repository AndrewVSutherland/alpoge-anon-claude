import P.EffectiveVojtaInequality.TangentFormHeights.DualConditionOrderOneCenters

noncomputable section
namespace Arithmetic.TangentFormHeights.PrimeCharPCondition
open NumberField Height MvPolynomial Module IsWeightedHomogeneousLogHeightTheory

namespace DualConditionOrderOneCenters_2

theorem logNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem coeffHeightNonneg {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ coeffHeightImpl ρ :=
  logHeight_nonneg _

theorem iffApplySymmApplySubsingleton {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
    P t ↔ t ≠ (s 0).1 := by
  constructor
  · intro h he
    exact (s 0).2 (he ▸ h)
  · intro h
    by_contra hP
    apply h
    have he := s.apply_symm_apply ⟨t, hP⟩
    rw [Subsingleton.elim (s.symm ⟨t, hP⟩) 0] at he
    exact (congrArg Subtype.val he).symm

theorem addLeAlgebraMap_3 {k U q a b hc hz P L bN bL cN algebraMapInProof : ℝ} (hc0 : 0 ≤ hc) (hz0Impl : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (ha1Impl : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ algebraMapInProof) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + algebraMapInProof := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 ha1Impl
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab hz0Impl
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end DualConditionOrderOneCenters_2

open DualConditionOrderOneCenters_2 in
theorem hzeroIsLeft : DualConditionOrderOneCenters_2 := by
  intro hDE hDV hBallMembership_3 hFLeM_2 hIso hUS hMulEqE hCoeffBound flatAlgebraMap modMonomialInProof submoduleFrame_2 hLogLePow_14 rangeMemNonunits 𝒟 e B C branchInProof_26 n ι τ F _ _ _ _ Λ ρ z hdegImpl detIdentity_104 hι hτ hhom hΛ hzeroImpl
  classical
  obtain ⟨hCardEqCardLeUniv_4, finsuppSingle_53⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, hMvPolynomialIdentity_18, hmax⟩ := submoduleFrame_2 _ F Sum.isLeft (Sum.elim (supportInProof ρ) z) e (factorialMvPolynomial_2 n)
  obtain ⟨v, hvImpl⟩ := hDE _ F _ _ _ S
  have hjU : j ≤ factorialMvPolynomial_2 n := hMvPolynomialIdentity_18 ▸ S.D.card_le_univ.trans hCardEqCardLeUniv_4
  have downInProof : factorialMvPolynomial_2 n ≤ mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j := modMonomialInProof.1 _ _ _
  have hAevalIdentity_224 : ∀ i, aeval (Sum.elim (supportInProof ρ) z) (existsMvPolynomialAeval_3 ρ i) = 0 := fun i =>
    (hMulEqE ι τ F ρ z 0 i).1.trans (hzeroImpl i)
  obtain ⟨htan, hIsLeft_3⟩ := hLogLePow_14 _ F Sum.isLeft _ e (factorialMvPolynomial_2 n) j S v ι (existsMvPolynomialAeval_3 ρ) hvImpl hMvPolynomialIdentity_18 hmax finsuppSingle_53 hAevalIdentity_224
  have mvPolynomialInProof_1021 := (hBallMembership_3 rangeMemNonunits 𝒟 e B C branchInProof_26 _ F Sum.isLeft (Sum.elim (supportInProof ρ) z) _ S v (Sum.inr '' Λ) hvImpl
    (detIdentity_104.imp_right fun h => by rw [h, Set.image_empty]) (hCardEqCardLeUniv_4.trans downInProof) hdegImpl
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left hIsLeft_3
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (coeffHeightNonneg ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, hspanImpl⟩ := hFLeM_2 hDV _ τ F (supportInProof ρ) z _ S v Λ hvImpl hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := hIso _ τ F (supportInProof ρ) z _ S (s 0) (hCardEqCardLeUniv_4.trans downInProof) hs0 (fun t => iffApplySymmApplySubsingleton s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (coeffHeightNonneg ρ) (Nat.cast_nonneg _)))
    exact_mod_cast modMonomialInProof.2.2.1 _ _ (modMonomialInProof.2.1 e _ j _ hjU)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have transcendentalAlgebraMap_9 : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have isLeftInProof_7 := (hDV _ F Sum.isLeft _ _ S v hvImpl).1 _ transcendentalAlgebraMap_9 rfl
      have h := (hMulEqE ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => isLeftInProof_7 _ rfl)
      rw [htan _ transcendentalAlgebraMap_9 rfl i] at h
      exact h.symm
    · have hfsImpl := flatAlgebraMap _ τ F (supportInProof ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := hCoeffBound _ τ F (supportInProof ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at mvPolynomialInProof_1021
      refine hspanImpl.trans (mvPolynomialInProof_1021.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ factorialMvPolynomial_2 n := by
        rw [Fintype.card_sum] at hCardEqCardLeUniv_4
        exact_mod_cast (Nat.le_add_right _ _).trans hCardEqCardLeUniv_4
      have hnN : (n : ℝ) ≤ mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((modMonomialInProof.2.2.2.2 n).trans downInProof)
      have hab : (1 / (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have ha1Impl : (1 / (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast modMonomialInProof.2.2.2.1 e B n _ j hjU
      have hC : (C (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast modMonomialInProof.2.2.2.1 e C n _ j hjU
      have key := addLeAlgebraMap_3 (q := q) (P := finitePlaceLog (fun _ => ()) Λ z) (logHeight_nonneg (supportInProof ρ))
        (logHeight_nonneg z) (logNonneg F) hκ ha1Impl hab hB hC
      have hc : logHeight (supportInProof ρ) = coeffHeightImpl ρ := rfl
      rw [hc] at key hfsImpl ⊢
      linarith

end Arithmetic.TangentFormHeights.PrimeCharPCondition
