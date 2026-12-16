import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace isDomainAdicCompletion

open IsLocalRing

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev FilterPrimesPrimesCondition : Type := AdicCompletion (maximalIdeal O) O

lemma maximalIdealIdentity_3 : maximalIdeal (FilterPrimesPrimesCondition O) = (maximalIdeal O).map (algebraMap O (FilterPrimesPrimesCondition O)) :=
  AdicCompletion.maximalIdeal_eq_map

lemma inj : Function.Injective (algebraMap O (FilterPrimesPrimesCondition O)) := by
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective (maximalIdeal O) O h

lemma algebraMapNeZero_3 {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) : algebraMap O (FilterPrimesPrimesCondition O) ϖ ^ k ≠ 0 := by
  rw [← map_pow, ← map_zero (algebraMap O (FilterPrimesPrimesCondition O))]
  exact (inj O).ne (pow_ne_zero _ hϖ.ne_zero)

lemma maximalIdealEqIdeal_4 {ϖ : O} (hϖ : Irreducible ϖ) :
    maximalIdeal (FilterPrimesPrimesCondition O) = Ideal.span {algebraMap O (FilterPrimesPrimesCondition O) ϖ} := by
  have e : (Ideal.span {ϖ}).map (algebraMap O (FilterPrimesPrimesCondition O)) =
      Ideal.span {algebraMap O (FilterPrimesPrimesCondition O) ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← e, ← hϖ.maximalIdeal_eq, maximalIdealIdentity_3]

lemma valuationEqAlgebraMap {ϖ : O} (hϖ : Irreducible ϖ) (x : FilterPrimesPrimesCondition O) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : FilterPrimesPrimesCondition O), IsUnit u ∧ x = u * algebraMap O (FilterPrimesPrimesCondition O) ϖ ^ k := by
  have hpowImpl : ∀ k, maximalIdeal (FilterPrimesPrimesCondition O) ^ k = Ideal.span {algebraMap O (FilterPrimesPrimesCondition O) ϖ ^ k} := by
    intro k; rw [maximalIdealEqIdeal_4 O hϖ, Ideal.span_singleton_pow]
  have hex : ∃ n, x ∉ maximalIdeal (FilterPrimesPrimesCondition O) ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hx
    apply IsHausdorff.haus (I := maximalIdeal (FilterPrimesPrimesCondition O)) inferInstance x
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h n
  classical
  obtain ⟨n, hn, hminImpl⟩ : ∃ n, x ∉ maximalIdeal (FilterPrimesPrimesCondition O) ^ n ∧
      ∀ m < n, x ∈ maximalIdeal (FilterPrimesPrimesCondition O) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have hn0Impl : n ≠ 0 := by
    rintro rfl; apply hn; rw [pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0Impl
  have hxk := hminImpl k (Nat.lt_succ_self k)
  rw [hpowImpl, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, rfl⟩ := hxk
  refine ⟨k, u, ?_, rfl⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  apply hn
  rw [hpowImpl, pow_succ, Ideal.mem_span_singleton]
  rw [maximalIdealEqIdeal_4 O hϖ, Ideal.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by ring⟩

lemma isDomainImpl : IsDomain (FilterPrimesPrimesCondition O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : NoZeroDivisors (FilterPrimesPrimesCondition O) := ⟨fun {a b} hab => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    obtain ⟨i, u, hu, rfl⟩ := valuationEqAlgebraMap O hϖ a ha
    obtain ⟨j, w, hw, rfl⟩ := valuationEqAlgebraMap O hϖ b hb
    have : (u * w) * (algebraMap O (FilterPrimesPrimesCondition O) ϖ ^ (i + j)) = 0 := by rw [← hab]; ring
    exact algebraMapNeZero_3 O hϖ (i + j) ((hu.mul hw).mul_right_eq_zero.mp this)⟩
  exact NoZeroDivisors.to_isDomain _

lemma isDiscreteValuationRingInProof [IsDomain (FilterPrimesPrimesCondition O)] : IsDiscreteValuationRing (FilterPrimesPrimesCondition O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap O (FilterPrimesPrimesCondition O) ϖ, ?_, fun {x} hx => ?_⟩
  · have h0 : algebraMap O (FilterPrimesPrimesCondition O) ϖ ≠ 0 := by simpa using algebraMapNeZero_3 O hϖ 1
    have hp : Prime (algebraMap O (FilterPrimesPrimesCondition O) ϖ) := by
      rw [← Ideal.span_singleton_prime h0, ← maximalIdealEqIdeal_4 O hϖ]
      exact (maximalIdeal.isMaximal _).isPrime
    exact hp.irreducible
  · obtain ⟨k, u, hu, rfl⟩ := valuationEqAlgebraMap O hϖ x hx
    exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

lemma approx (n : ℕ) (y : FilterPrimesPrimesCondition O) :
    ∃ x, y - algebraMap O (FilterPrimesPrimesCondition O) x ∈ maximalIdeal (FilterPrimesPrimesCondition O) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal O) O n y)
  refine ⟨x, ?_⟩
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have h : y - algebraMap O (FilterPrimesPrimesCondition O) x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O (FilterPrimesPrimesCondition O)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, ← hx,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, ← maximalIdealIdentity_3] at h
  exact h

end isDomainAdicCompletion

theorem isDomainAdicCompletion : IsDomainIsDiscreteValuationRing_4 := by
  intro O _ _ _
  have := isDomainAdicCompletion.isDomainImpl O
  have := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal O)
  refine ⟨isDomainAdicCompletion.FilterPrimesPrimesCondition O, inferInstance, inferInstance, isDomainAdicCompletion.isDiscreteValuationRingInProof O,
    inferInstance, inferInstance, (isDomainAdicCompletion.maximalIdealIdentity_3 O).symm,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, isDomainAdicCompletion.approx O⟩

end Arithmetic.SmoothCurve
