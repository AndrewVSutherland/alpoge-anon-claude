import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainHeightOneSpectrum
import P.ClassFieldTheory.ArtinReciprocity.HasSumGtIdeal
import P.ClassFieldTheory.ArtinReciprocity.PrimeIdealZetaSumBound
import P.ClassFieldTheory.ArtinReciprocity.DedekindZetaIdentity
import P.ClassFieldTheory.IdealLSeries.DedekindZetaEqLog
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainStrictBound
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainStrictBound2
import P.ClassFieldTheory.ArtinReciprocity.OneLeCardIdeal
import P.ClassFieldTheory.ArtinReciprocity.InertiaIffRamificationIdx
import P.ClassFieldTheory.ArtinReciprocity.UnivStrictBound

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma isDedekindDomainEqFinrank {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hspImpl : ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal)
    (valueNeZero_14 : ¬ IdealIsMaximalCondition K F p.asIdeal) :
    (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card = Module.finrank K F ∧
      ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F), Ideal.absNorm P = Ideal.absNorm p.asIdeal := by
  obtain ⟨Q, hQ, hN⟩ := hspImpl
  have hpmImpl : p.asIdeal.IsMaximal := p.isMaximal
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have hqm : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have h1 := Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))
  rw [hN] at h1
  have hqp : Q.under (𝓞 K) = p.asIdeal := by
    have hle : Q.under (𝓞 K) ≤ p.asIdeal := by
      have : (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) ≤ p.asIdeal := h1.ge
      have hpp : p.asIdeal.IsPrime := hpmImpl.isPrime
      exact Ideal.IsPrime.le_of_pow_le this
    exact hqm.eq_of_le hpmImpl.ne_top hle
  have hlo : Q.LiesOver p.asIdeal := ⟨hqp.symm⟩
  have hf1 : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [hqp] at h1
    have h2 : Ideal.absNorm p.asIdeal ^ Q.inertiaDeg (𝓞 K) = Ideal.absNorm p.asIdeal ^ 1 := by
      rw [pow_one, ← map_pow, ← h1]
    have h3 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have a1 : Ideal.absNorm p.asIdeal ≠ 0 := by
        rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have a2 : Ideal.absNorm p.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]; exact hpmImpl.ne_top
      omega
    exact Nat.pow_right_injective h3 h2
  have hInertiaEqBot : Q.inertia Gal(F/K) = ⊥ := by
    by_contra h
    exact valueNeZero_14 ⟨Q, hQ, hqp, h⟩
  have he1 : Q.ramificationIdx (𝓞 K) = 1 := (IicPrimeCardCondition.inertiaIffRamificationIdx).mp hInertiaEqBot
  have hIdealIdentity_16 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F) Gal(F/K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(F/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(F/K), he1, hf1, mul_one, mul_one,
    IsGalois.card_aut_eq_finrank] at hIdealIdentity_16
  refine ⟨?_, ?_⟩
  · rw [← hIdealIdentity_16, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
  · intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    have hSubringGtMvPolynomial : P.IsMaximal := hPp.isMaximal hP0
    have e1 := Ideal.relNorm_eq_pow_of_isMaximal P p.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal P Q Gal(F/K), hf1, pow_one] at e1
    rw [← Ideal.absNorm_relNorm (R := 𝓞 K) (S := 𝓞 F) (I := P), e1]

private lemma injectiveGtAsIdeal (R : Type) [CommRing R] [IsDedekindDomain R] :
    Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum R => v.asIdeal) :=
  fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

private lemma isDedekindDomainIdentity {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℝ)
    (hnorm : ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F),
      Ideal.absNorm P = Ideal.absNorm p.asIdeal) :
    ∑ P ∈ (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).preimage
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
        ((injectiveGtAsIdeal (𝓞 F)).injOn),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
      ((IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card : ℝ) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  rw [Finset.sum_preimage (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) _ _
    (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))]
  · rw [Finset.sum_congr rfl (fun P hP => by rw [hnorm P hP]), Finset.sum_const, nsmul_eq_mul]
  · intro I hI hr
    exfalso
    apply hr
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hI
    obtain ⟨hIp, hLeadEqInl⟩ := hI
    exact ⟨⟨I, hIp, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 I⟩, rfl⟩

private lemma finrankLeUniv {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (A : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hA : ∀ p ∈ A, (∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal) ∧
      ¬ IdealIsMaximalCondition K F p.asIdeal) (s : ℝ) (hs : 1 < s) :
    (Module.finrank K F : ℝ) * A.primeIdealZetaSum s ≤
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).primeIdealZetaSum s := by
  classical
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← tsum_mul_left,
    tsum_univ fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)]
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) (fun u => ?_)
  let fib : A → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun p =>
    (IsDedekindDomain.primesOverFinset p.1.asIdeal (𝓞 F)).preimage
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
      ((injectiveGtAsIdeal (𝓞 F)).injOn)
  have htermImpl : ∀ p : A, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s) =
      ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    intro p
    obtain ⟨hc, hn⟩ := isDedekindDomainEqFinrank p.1 (hA p.1 p.2).1 (hA p.1 p.2).2
    rw [isDedekindDomainIdentity p.1 s hn, hc]
  have hdisj : (u : Set A).PairwiseDisjoint fib := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun P hP hQ => hpq ?_
    simp only [fib, Finset.mem_preimage] at hP hQ
    rw [IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot] at hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff q.1.ne_bot] at hQ
    obtain ⟨_, hPl⟩ := hP
    obtain ⟨_, hQl⟩ := hQ
    have e1 := Ideal.over_def P.asIdeal p.1.asIdeal
    have e2 := Ideal.over_def P.asIdeal q.1.asIdeal
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (e1.trans e2.symm))
  calc ∑ p ∈ u, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s)
        = ∑ p ∈ u, ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          Finset.sum_congr rfl fun p _ => htermImpl p
    _ = ∑ P ∈ u.biUnion fib, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (AlgebraMapCondition_5.summableGtIdeal F hs).sum_le_tsum _ (fun _ _ => by positivity)


theorem existsNhdsWithinIoi {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Module.finrank K F : ℝ) * (AlgebraMapCondition_5.isDedekindDomainHeightOneSpectrum_2 K F m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  classical
  obtain ⟨C1, h1⟩ := AlgebraMapCondition_5.dedekindZetaIdentity F
  obtain ⟨C2Impl, h2⟩ := AlgebraMapCondition_5.dedekindZetaEqLog F
  obtain ⟨fEqFinrank, h3⟩ := AlgebraMapCondition_5.isDedekindDomainStrictBound_2 F
  obtain ⟨logHeightDistinct, h4⟩ := AlgebraMapCondition_5.isDedekindDomainStrictBound (K := K) (M := F) hm
  obtain ⟨matrixLeSubmodule, h5⟩ := SepUnivSummableNatRpowInvTheory.univStrictBound_3 F
  obtain ⟨R, hR⟩ := NormIndex.finitePlaceIsUnramifiedIn (K := K) (M := F)
  set B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := {v | IdealIsMaximalCondition K F v.asIdeal}
    with hB
  have hBf : B.Finite := by
    refine (R.finite_toSet.preimage (injectiveGtAsIdeal (𝓞 K)).injOn).subset ?_
    intro v hvImpl
    exact (hR v.asIdeal).mpr ⟨v.isMaximal, hvImpl⟩
  set n : ℝ := (Module.finrank K F : ℝ) with hn
  have hn0Impl : 0 ≤ n := by positivity
  refine ⟨|C1| + |C2Impl| + |fEqFinrank| + |logHeightDistinct| + |matrixLeSubmodule| + n * B.ncard, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with s hsC hs
  obtain ⟨_, _, habs⟩ := hsC
  have hs : 1 < s := hs
  set S := AlgebraMapCondition_5.isDedekindDomainHeightOneSpectrum_2 K F m
  set L := Real.log (1 / (s - 1))
  set U := (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
  set PrImpl := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (Ideal.absNorm P.asIdeal).Prime}
  set IsPrimeMvPolynomialCondition := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | ¬ (Ideal.absNorm P.asIdeal).Prime}
  have hU : U.primeIdealZetaSum s ≤ PrImpl.primeIdealZetaSum s + IsPrimeMvPolynomialCondition.primeIdealZetaSum s := by
    calc U.primeIdealZetaSum s ≤ (PrImpl ∪ IsPrimeMvPolynomialCondition).primeIdealZetaSum s :=
          AlgebraMapCondition_5.primeIdealZetaSumBound_2 (fun P _ => by
            by_cases h : (Ideal.absNorm P.asIdeal).Prime
            · exact Or.inl h
            · exact Or.inr h) hs
      _ ≤ _ := AlgebraMapCondition_5.primeIdealZetaSumBound _ _ hs
  have hlowImpl : L - n * S.primeIdealZetaSum s ≤ |C1| + |C2Impl| + |fEqFinrank| + |logHeightDistinct| := by
    have a := (h2 s hs).2.2
    have b := h3 s hs
    have c := h4 s hs
    have d := (abs_sub_le_iff.mp habs).2
    linarith [le_abs_self C1, le_abs_self C2Impl, le_abs_self fEqFinrank, le_abs_self logHeightDistinct]
  have hupImpl : n * S.primeIdealZetaSum s - L ≤ |C1| + |matrixLeSubmodule| + n * B.ncard := by
    have hsub : S ⊆ (S \ B) ∪ B := fun v hvImpl => by
      by_cases h : v ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hvImpl, h⟩
    have e1 : S.primeIdealZetaSum s ≤ (S \ B).primeIdealZetaSum s + B.primeIdealZetaSum s :=
      (AlgebraMapCondition_5.primeIdealZetaSumBound_2 hsub hs).trans (AlgebraMapCondition_5.primeIdealZetaSumBound _ _ hs)
    have e2 : B.primeIdealZetaSum s ≤ B.ncard :=
      NumberField.Set.primeIdealZetaSum_le_card_of_finite hBf (by linarith)
    have e3Impl : n * (S \ B).primeIdealZetaSum s ≤ U.primeIdealZetaSum s :=
      finrankLeUniv (S \ B) (fun p hp => ⟨hp.1.2, hp.2⟩) s hs
    have e4 := h5 s hs
    have d := (abs_sub_le_iff.mp habs).1
    have e5 : n * S.primeIdealZetaSum s ≤ n * (S \ B).primeIdealZetaSum s + n * B.ncard := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hn0Impl
    linarith [le_abs_self C1, le_abs_self matrixLeSubmodule]
  have hB0 : 0 ≤ n * (B.ncard : ℝ) := mul_nonneg hn0Impl (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · linarith [abs_nonneg C2Impl, abs_nonneg fEqFinrank, abs_nonneg logHeightDistinct]
  · linarith [abs_nonneg matrixLeSubmodule, hB0]

end

end ArtinReciprocity

end DeductionImpl
