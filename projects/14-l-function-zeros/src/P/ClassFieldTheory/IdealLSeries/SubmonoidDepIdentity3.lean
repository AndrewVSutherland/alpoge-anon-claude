import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LogBound
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepEqAsIdeal
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

open IsDedekindDomain

private lemma oneLtIdeal {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

private lemma toFunIdentity_4 {F : Type} [Field F] [NumberField F] (c : NumberFieldToFunIdealModulusData F) (I : Ideal (𝓞 F))
    (k : ℕ) : c.toFun (I ^ k) = c.toFun I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, c.map_top]
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private lemma asIdealPos_4 (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 K') :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K'/K))

private lemma idealIdentity_42 (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K), Ideal.absNorm_pow_inertiaDeg]

private lemma idealEqUnder_2 (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.relNorm (𝓞 K) w.asIdeal = (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  have : (w.under (𝓞 K)).asIdeal.IsMaximal :=
    (w.under (𝓞 K)).isPrime.isMaximal (w.under (𝓞 K)).ne_bot
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K), 
    Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal]

private lemma iccIdentity_15 (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x j else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x (f * k) else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => f * k) ?_ ?_ ?_ ?_
  · intro k hk hNeInProof
    have h1 : a ^ (f * k) = n := by
      by_contra h
      simp [h] at hNeInProof
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf.ne' (by omega))
    · rw [← h1]
      exact (Nat.lt_pow_self ha).le
  · intro k1Impl _ _ k2Impl _ _ h
    exact Nat.eq_of_mul_eq_mul_left hf h
  · intro j hj hNeInProof
    have h1 : a ^ j = n ∧ f ∣ j := by
      by_contra h
      simp [h] at hNeInProof
    obtain ⟨k, rfl⟩ := h1.2
    simp only [Finset.mem_Icc] at hj
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hj
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [Finset.mem_Icc]
      constructor
      · exact hk
      · calc k ≤ f * k := Nat.le_mul_of_pos_left k hf
          _ ≤ n := hj.2
    · simpa [h1.1] using hNeInProof
  · intro k _ _
    simp [Nat.dvd_mul_right]

private lemma supportSubsetToFinset_3 {F : Type} [Field F] [NumberField F] (n : ℕ)
    (h : {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ n}.Finite)
    (t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then t v k else 0) ⊆ ↑h.toFinset := by
  intro v hvImpl
  rw [Function.mem_support] at hvImpl
  obtain ⟨k, hk, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl
  have h1 : Ideal.absNorm v.asIdeal ^ k = n := by
    by_contra h'
    simp [h'] at hNeInProof
  simp only [Finset.mem_Icc] at hk
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  rw [← h1]
  exact Nat.le_self_pow (by omega) _

theorem submonoidDepIdentity (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (c : NumberFieldToFunIdealModulusData K) (c' : NumberFieldToFunIdealModulusData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → NumberFieldToFunIdealModulusData K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (IicPrimeCardCondition.galInProof hr χ).toFun I)
    (T : Finset ℕ) (hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → ArtinReciprocity.IdealIsMaximalCondition K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p)
    (n : ℕ) (hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n) :
    c'.heightOneSpectrumIcc n = ∑ χ ∈ IicPrimeCardCondition.submonoidDep K K', (d χ).heightOneSpectrumIcc n := by
  classical
  have hK := InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n
  have hL := InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K') n
  have hR : ∀ χ : Gal(K'/K) →* ℂˣ, (d χ).heightOneSpectrumIcc n = ∑ v ∈ hK.toFinset,
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
    intro χ
    unfold NumberFieldToFunIdealModulusData.heightOneSpectrumIcc
    exact finsum_eq_sum_of_support_subset _ (supportSubsetToFinset_3 n hK
      (fun v k => (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  have hValueEqZero_16 : ∀ v : HeightOneSpectrum (𝓞 K), (∑ χ ∈ IicPrimeCardCondition.submonoidDep K K', ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧
          v.asIdeal.inertiaDegIn (𝓞 K') ∣ k then
        c.toFun v.asIdeal ^ k *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    intro v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · simp only [h, true_and, ite_true]
      simp_rw [hd, mul_pow]
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        IicPrimeCardCondition.submonoidDepEqAsIdeal hr hab v (Finset.mem_Icc.1 hk).1]
      split_ifs <;> ring
    · simp [h]
  have hA : c'.heightOneSpectrumIcc n = ∑ v ∈ hK.toFinset, ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
        c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    unfold NumberFieldToFunIdealModulusData.heightOneSpectrumIcc
    rw [finsum_eq_sum_of_support_subset _ (supportSubsetToFinset_3 n hL
      (fun w k => c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ)))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
    case maps =>
      intro w hw
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
      rw [idealIdentity_42 (K := K) w] at hw
      exact le_trans (Nat.le_self_pow (asIdealPos_4 (K' := K') _).ne' _) hw
    refine Finset.sum_congr rfl fun v _ => ?_
    have hSLeUniv : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
        (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
          c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ) else 0) =
        ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [hc', idealEqUnder_2 (K := K) w, idealIdentity_42 (K := K) w, hw.2, toFunIdentity_4]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_mul]
      split_ifs
      · push_cast [Real.log_pow]
        ring
      · rfl
    rw [Finset.sum_congr rfl hSLeUniv, Finset.sum_const, nsmul_eq_mul]
    have hG : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
              (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0) =
        ((v.asIdeal.primesOver (𝓞 K')).ncard : ℂ) * ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · push_cast
        ring
      · simp
    rw [hG]
    by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
        else 0) = 0
    · rw [hc0, mul_zero, mul_zero]
    congr 1
    obtain ⟨k, hk, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
    have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n := by
      by_contra h
      simp [h] at hNeInProof
    simp only [Finset.mem_Icc] at hk
    have hle : ∀ w : HeightOneSpectrum (𝓞 K'), w.under (𝓞 K) = v →
        Ideal.absNorm w.asIdeal ≤ n := by
      intro w hw
      rw [idealIdentity_42 (K := K) w, hw, ← h1]
      exact Nat.pow_le_pow_right (oneLtIdeal v).le (Nat.le_mul_of_pos_right _ (by omega))
    have hsetImpl : v.asIdeal.primesOver (𝓞 K') = (fun w : HeightOneSpectrum (𝓞 K') => w.asIdeal) ''
        ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
      ext Q
      constructor
      · rintro ⟨hQ, hlo⟩
        have hNeInProof : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
        let w : HeightOneSpectrum (𝓞 K') := ⟨Q, hQ, hNeInProof⟩
        have hw : w.under (𝓞 K) = v :=
          HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
          rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have hw2Impl : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hw2Impl).symm⟩⟩
    rw [hsetImpl, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
      Set.ncard_coe_finset]
  rw [hA, Finset.sum_congr rfl fun χ _ => hR χ]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hValueEqZero_16 v]
  have hreImpl := iccIdentity_15 (Ideal.absNorm v.asIdeal) (v.asIdeal.inertiaDegIn (𝓞 K')) n
    (oneLtIdeal v) (asIdealPos_4 v) (fun j => c.toFun v.asIdeal ^ j *
      ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  beta_reduce at hreImpl
  exact hreImpl.symm

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
