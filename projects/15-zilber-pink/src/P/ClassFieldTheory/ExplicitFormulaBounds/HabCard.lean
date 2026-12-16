import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.ExplicitFormulaBounds.DiscrAbsDiscrGtTwo
import P.ClassFieldTheory.IdealLSeries.IicIdentity
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepEqFinrank
import P.ClassFieldTheory.ExplicitFormulaBounds.HeightOneSpectrum
import P.ClassFieldTheory.ExplicitFormulaBounds.VonMangoldtArithmeticFunction
import P.ClassFieldTheory.ExplicitFormulaBounds.IicLog2
import P.ClassFieldTheory.ExplicitFormulaBounds.IicLog3

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open NumberField IsDedekindDomain

theorem habCard (hFE : NumberFieldDifferentiableCondition_2) (hopenInProof : NumberFieldDifferentiableCondition_3) (hhk : NumberFieldDifferentiableCondition)
    (hordImpl : NumberFieldDifferentiableCondition_4) (hr : NumberFieldIsGaloisCondition) : NumberFieldIsGaloisCondition_27 (3 / 2) := by
  classical
  intro K L _ _ _ _ _ _ hab σ x hx
  obtain ⟨F, a, b, hF, hab', hsym⟩ := IicPrimeCardCondition.submonoidDepEqFinrank hFE hopenInProof hhk hordImpl hr hab
  have hg : (0 : ℝ) < (Nat.card Gal(L/K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hl : 0 ≤ cfInProof_3 L := valueNonneg_94 L
  have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ IicPrimeCardCondition.submonoidDep K L := by simp [IicPrimeCardCondition.submonoidDep]
  have hm : ∑ ψ ∈ IicPrimeCardCondition.submonoidDep K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) *
      (((if ψ = 1 then 1 else 0 : ℕ)) : ℂ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have hQ : ∑ ψ ∈ IicPrimeCardCondition.submonoidDep K L, Real.log (if ψ = 1 then |(discr L : ℝ)| else 1) =
      cfInProof_3 L := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp [cfInProof_3]
  have hcard : (IicPrimeCardCondition.submonoidDep K L).card = Nat.card Gal(L/K) := by
    have e1 : (IicPrimeCardCondition.submonoidDep K L).card = Nat.card (Gal(L/K) →* ℂˣ) := by
      unfold IicPrimeCardCondition.submonoidDep
      rw [← Nat.card_eq_card_finite_toFinset, Nat.card_univ]
    rw [e1]
    let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab }
    have _ : NeZero ((Monoid.exponent Gal(L/K) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
  have hdegImpl : (Nat.card Gal(L/K) : ℝ) * Module.finrank ℚ K = Module.finrank ℚ L := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank ℚ K L]
    push_cast
    ring
  have hA : ∑ ψ ∈ IicPrimeCardCondition.submonoidDep K L, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ L : ℝ) := by
    have e : ∀ ψ, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      intro ψ
      rw [hab' ψ]
    rw [Finset.sum_congr rfl (fun ψ _ => e ψ), Finset.sum_const, nsmul_eq_mul, hcard, hdegImpl]
  have hM : ∑ ψ ∈ IicPrimeCardCondition.submonoidDep K L, (((if ψ = 1 then 1 else 0 : ℕ)) : ℝ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have key : ∀ t : ℝ, 16 ≤ t →
      |∑ n ∈ Finset.Iic ⌊t⌋₊, (IicPrimeCardCondition.zModIdentity_42 hr σ n).re - t| ≤
        logInProof_50 (cfInProof_3 L) (Module.finrank ℚ L) 1 t := by
    intro t ht
    have h0 := iicLog_4 (IicPrimeCardCondition.submonoidDep K L) F (fun ψ => (IicPrimeCardCondition.galInProof hr ψ).heightOneSpectrumIcc)
      (fun ψ => if ψ = 1 then 1 else 0) a b (fun ψ => if ψ = 1 then |(discr L : ℝ)| else 1)
      hF hsym (fun ψ => (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ)) 1
      (fun ψ _ => le_of_eq (by rw [Complex.norm_conj, IicPrimeCardCondition.normEqOne_24]))
      (fun n => ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (IicPrimeCardCondition.valueNonneg_270 σ n))
        (IicPrimeCardCondition.cardBound_207 hr hab σ n), IicPrimeCardCondition.valueEqZero_745 hr hab σ n⟩)
      (by rw [hm]; simp) t ht
    beta_reduce at h0
    rw [hm, hQ, hA, hM, one_mul] at h0
    simp only [Complex.one_re, one_mul] at h0
    exact h0
  have hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * IicPrimeCardCondition.heightOneSpectrumIcc_4 σ k - t| ≤
        logInProof_50 (cfInProof_3 L) (Module.finrank ℚ L) 1 t + 2 * cfInProof_3 L * Real.log t := by
    intro t ht
    have ht2Impl : (2 : ℝ) ≤ t := by linarith
    have hR0Impl : 0 ≤ ∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((IicPrimeCardCondition.zModIdentity_42 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * IicPrimeCardCondition.heightOneSpectrumIcc_4 σ n) :=
      Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (IicPrimeCardCondition.cardBound_207 hr hab σ n))
    have hR1 := IicPrimeCardCondition.iicLeLog_6 hr hab σ t ht2Impl
    have hsplit : ∑ n ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * IicPrimeCardCondition.heightOneSpectrumIcc_4 σ n =
        ∑ n ∈ Finset.Iic ⌊t⌋₊, (IicPrimeCardCondition.zModIdentity_42 hr σ n).re - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((IicPrimeCardCondition.zModIdentity_42 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * IicPrimeCardCondition.heightOneSpectrumIcc_4 σ n) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hk := key t ht
    rw [hsplit]
    have := abs_sub (∑ n ∈ Finset.Iic ⌊t⌋₊, (IicPrimeCardCondition.zModIdentity_42 hr σ n).re - t)
      (∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((IicPrimeCardCondition.zModIdentity_42 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * IicPrimeCardCondition.heightOneSpectrumIcc_4 σ n))
    rw [abs_of_nonneg hR0Impl] at this
    calc _ = |∑ n ∈ Finset.Iic ⌊t⌋₊, (IicPrimeCardCondition.zModIdentity_42 hr σ n).re - t - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((IicPrimeCardCondition.zModIdentity_42 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * IicPrimeCardCondition.heightOneSpectrumIcc_4 σ n)| := by
          congr 1; ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  have h0 : IicPrimeCardCondition.idealAbsNorm_5 σ 0 = 0 := by
    unfold IicPrimeCardCondition.idealAbsNorm_5
    have he : {v ∈ heightOneSpectrum_4 σ | Ideal.absNorm v.asIdeal = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v hvImpl
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp hvImpl.2)
    rw [he, Set.ncard_empty]
  have h1Impl : IicPrimeCardCondition.idealAbsNorm_5 σ 1 = 0 := by
    unfold IicPrimeCardCondition.idealAbsNorm_5
    have he : {v ∈ heightOneSpectrum_4 σ | Ideal.absNorm v.asIdeal = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v hvImpl
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hvImpl.2)
    rw [he, Set.ncard_empty]
  have hmainImpl := iicLog
    (fun n => (Nat.card Gal(L/K) : ℝ) * (IicPrimeCardCondition.idealAbsNorm_5 σ n : ℝ))
    (fun n => (Nat.card Gal(L/K) : ℝ) * IicPrimeCardCondition.heightOneSpectrumIcc_4 σ n)
    (cfInProof_3 L) (Module.finrank ℚ L : ℝ) hl hN1
    (fun n => mul_nonneg hg.le (Nat.cast_nonneg _))
    (by simp only [h0, Nat.cast_zero, mul_zero])
    (by simp only [h1Impl, Nat.cast_zero, mul_zero])
    (by
      intro n
      have ha := IicPrimeCardCondition.logBound_209 σ n
      have hb := IicPrimeCardCondition.cardLeFinrank_9 σ n
      have hc : 0 ≤ (Nat.card Gal(L/K) : ℝ) * (IicPrimeCardCondition.idealAbsNorm_5 σ n : ℝ) * Real.log n :=
        mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Real.log_natCast_nonneg n)
      have he : 0 ≤ (Nat.card Gal(L/K) : ℝ) *
          (IicPrimeCardCondition.heightOneSpectrumIcc_4 σ n - (IicPrimeCardCondition.idealAbsNorm_5 σ n : ℝ) * Real.log n) :=
        mul_nonneg hg.le (sub_nonneg.mpr ha)
      constructor
      · linarith
      · linarith)
    (by
      intro p hp
      rw [IicPrimeCardCondition.logIdentity_114 σ hp]
      ring)
    (fun n => IicPrimeCardCondition.cardLeFinrank_9 σ n)
    hψ x hx
  rw [← Finset.mul_sum] at hmainImpl
  rw [IicPrimeCardCondition.iicIdentity, IicPrimeCardCondition.cardIdentity_43 hab σ]
  set S := ∑ n ∈ Finset.Iic ⌊x⌋₊, (IicPrimeCardCondition.idealAbsNorm_5 σ n : ℝ) with hS
  set g := (Nat.card Gal(L/K) : ℝ) with hgd
  set N := (Module.finrank ℚ L : ℝ) with hNdImpl
  have e1 : S - 1 / g * StarIdentityConstantCoeffCondition x = (g * S - StarIdentityConstantCoeffCondition x) / g := by field_simp
  have e2 : 3 / 2 * (1 / g) * √x * (cfInProof_3 L + N * Real.log x) * g =
      3 / 2 * √x * (cfInProof_3 L + N * Real.log x) := by field_simp
  rw [e1, abs_div, abs_of_pos hg, div_le_iff₀ hg, e2]
  exact hmainImpl

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
