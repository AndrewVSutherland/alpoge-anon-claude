import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

namespace differentIdealDifferentIdealNeBot_3

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def ex (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : ℕ :=
  multiplicity l.maximalIdeal.asIdeal (Ideal.span {((P.p l : ℕ) : 𝓞 F)})

lemma idealStrictBound_4 (l : FinitePlace F) : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal

lemma idealEqOne_5 (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) :
    l (P.p l : F) * (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l = 1 := by
  have hx : ((P.p l : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (P.prime l).ne_zero
  have := FinitePlace.apply_mul_absNorm_pow_eq_one l hx
  simpa [ex] using this

lemma valuePos_29 (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : 1 ≤ ex P l := by
  by_contra h
  have h0 : ex P l = 0 := by omega
  have := idealEqOne_5 P l
  rw [h0, pow_zero, mul_one] at this
  have := P.lt l
  linarith

lemma logIdentity_24 (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) :
    P.hasDerivAtEqEta l = ((ex P l - 1 : ℕ) : ℝ) * dNotMemAdjoin l := by
  have hN : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := idealStrictBound_4 l
  have inlInr : (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by linarith
  have hp := idealEqOne_5 P l
  have hm := valuePos_29 P l
  have hpvImpl : l (P.p l : F) = ((Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l)⁻¹ :=
    eq_inv_of_mul_eq_one_left hp
  have hexpImpl : Real.exp (-dNotMemAdjoin l) = (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [dNotMemAdjoin, Real.exp_neg, Real.exp_log inlInr]
  obtain ⟨k, hk⟩ : ∃ k, ex P l = k + 1 := ⟨ex P l - 1, by omega⟩
  unfold FinitePlacePrimePrimeData.hasDerivAtEqEta
  rw [map_div₀, P.size l, hexpImpl, hpvImpl, hk, Nat.add_sub_cancel, dNotMemAdjoin, ← Real.log_pow]
  congr 1
  rw [pow_succ]
  field_simp

lemma maximalIdealDvdDifferentIdeal (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) :
    l.maximalIdeal.asIdeal ^ (ex P l - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : Fact (P.p l).Prime := ⟨P.prime l⟩
  refine pow_sub_one_dvd_differentIdeal (A := ℤ) (p := Ideal.span {((P.p l : ℕ) : ℤ)})
    _ _ ?_ ?_
  · simp [(P.prime l).ne_zero]
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact pow_multiplicity_dvd _ _

end differentIdealDifferentIdealNeBot_3

theorem differentIdealDifferentIdealNeBot_3 : ArithmeticCondition_336 := by
  intro F _ _ P
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hS : (Function.support P.hasDerivAtEqEta).Finite := by
    have hfin := Ideal.finite_factors (R := 𝓞 F) (I := differentIdeal ℤ (𝓞 F)) hD
    refine (hfin.preimage FinitePlace.maximalIdeal_injective.injOn).subset ?_
    intro l hl
    simp only [Function.mem_support, Set.mem_preimage, Set.mem_ofPred_eq] at hl ⊢
    rw [differentIdealDifferentIdealNeBot_3.logIdentity_24] at hl
    have h1 : differentIdealDifferentIdealNeBot_3.ex P l - 1 ≠ 0 := by
      intro h; apply hl; simp [h]
    exact (dvd_pow_self _ h1).trans (differentIdealDifferentIdealNeBot_3.maximalIdealDvdDifferentIdeal P l)
  refine ⟨hS, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hS.coe_toFinset.symm.subset]
  set s := hS.toFinset
  have hprodImpl : (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (differentIdealDifferentIdealNeBot_3.ex P l - 1)) ∣
      differentIdeal ℤ (𝓞 F) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun l _ => differentIdealDifferentIdealNeBot_3.maximalIdealDvdDifferentIdeal P l)
    intro a _ b _ hab
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne a.maximalIdeal.isMaximal b.maximalIdeal.isMaximal
      (fun h => hab (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
  have hn : Ideal.absNorm (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (differentIdealDifferentIdealNeBot_3.ex P l - 1)) ∣
      (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hprodImpl)
  rw [map_prod] at hn
  simp only [map_pow] at hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hn
  have hpos : ∀ l : FinitePlace F, (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal :=
    fun l => by linarith [differentIdealDifferentIdealNeBot_3.idealStrictBound_4 l]
  have hsum : ∑ l ∈ s, P.hasDerivAtEqEta l = Real.log (((∏ l ∈ s,
      Ideal.absNorm l.maximalIdeal.asIdeal ^ (differentIdealDifferentIdealNeBot_3.ex P l - 1) : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [differentIdealDifferentIdealNeBot_3.logIdentity_24, Real.log_pow, dNotMemAdjoin]
    · intro l _
      exact pow_ne_zero _ (hpos l).ne'
  rw [hsum, valuationLtOne_5]
  have hd : (((discr F).natAbs : ℕ) : ℝ) = |(discr F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hd]
  apply Real.log_le_log
  · push_cast
    exact Finset.prod_pos fun l _ => pow_pos (hpos l) _
  · exact_mod_cast hle

end Arithmetic.Parshin.PluricanonicalDegree
