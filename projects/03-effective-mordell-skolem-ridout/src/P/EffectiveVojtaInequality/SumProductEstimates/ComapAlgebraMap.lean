module
public import P.EffectiveVojtaInequality.SumProductEstimates.AffineHeight

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CharZeroTrdegCondition_2.UnderDefUnderNeBotTheory
open Finset NumberField IsDedekindDomain Module
open scoped Classical

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

def comapAlgebraMap (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot

omit [NumberField K] [NumberField K'] in
theorem asIdealLiesOver (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (comapAlgebraMap K' K q).asIdeal := ⟨rfl⟩

attribute [local instance] asIdealLiesOver

theorem valuationIdentityEqAsIdeal_2 (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    valuationIdentity q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * valuationIdentity (comapAlgebraMap K' K q) x := by
  rw [valuationIdentity, valuationIdentity, ← HeightOneSpectrum.valuation_liesOver K (comapAlgebraMap K' K q) q x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx (comapAlgebraMap K' K q).asIdeal q.asIdeal (comapAlgebraMap K' K q).ne_bot,
    nsmul_eq_mul]
  ring

theorem arithmeticEqLog_2 (q : HeightOneSpectrum (𝓞 K)) :
    normFinrank q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * normFinrank (comapAlgebraMap K' K q) := by
  rw [normFinrank, normFinrank, ← Ideal.absNorm_pow_inertiaDeg (comapAlgebraMap K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]

omit [NumberField K] in
theorem pIdentity_69 (p : HeightOneSpectrum (𝓞 K')) : ∃ q, comapAlgebraMap K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have hNeInProof : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, hNeInProof⟩, HeightOneSpectrum.ext hQp.over.symm⟩

theorem asIdealLeFinrank_3 (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, comapAlgebraMap K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have coeffInProof_52 : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := coeffInProof_52

theorem valuationIdentityLeFinrank_3 : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), valuationIdentity q (algebraMap K' K x) = e q * valuationIdentity (u q) x) ∧
    (∀ q, normFinrank q = f q * normFinrank (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨comapAlgebraMap K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => Ideal.ramificationIdx_pos q.asIdeal (𝓞 K'), fun q => Ideal.inertiaDeg_pos q.asIdeal (𝓞 K'),
    valuationIdentityEqAsIdeal_2 K' K, arithmeticEqLog_2 K' K, pIdentity_69 K' K, asIdealLeFinrank_3 K' K⟩

end Corollaries.SumProduct.CharZeroTrdegCondition_2.UnderDefUnderNeBotTheory
