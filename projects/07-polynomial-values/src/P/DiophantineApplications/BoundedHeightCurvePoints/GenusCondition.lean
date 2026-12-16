module
public import P.DiophantineApplications.BoundedHeightCurvePoints.BirationalData

public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
open Module Polynomial IntermediateField Corollaries.Curves

variable {K : Type} [Field K] [Algebra ℚ K]

private def submoduleInProof_58 (s : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (s ∈ O → f ∈ O) ∧ (s ∉ O → f / s ^ n ∈ O)}
  add_mem' {f g} hf hg O hO := ⟨fun h => add_mem ((hf O hO).1 h) ((hg O hO).1 h),
    fun h => by rw [add_div]; exact add_mem ((hf O hO).2 h) ((hg O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => zero_mem O, fun _ => by rw [zero_div]; exact zero_mem O⟩
  smul_mem' c f hf O hO := by
    simp only [Algebra.smul_def, mul_div_assoc]
    exact ⟨fun h => mul_mem (hO c) ((hf O hO).1 h), fun h => mul_mem (hO c) ((hf O hO).2 h)⟩

private lemma valuationLeMax (s f : K) (n : ℕ) : f ∈ submoduleInProof_58 s n ↔ ∀ O : ValuationSubring K,
    (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (s ∉ O ∧ f / s ^ n ∈ O) := by
  refine ⟨fun hf O hO => ?_, fun hf O hO => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · by_cases hs : s ∈ O
    · exact Or.inl ((hf O hO).1 hs)
    · exact Or.inr ⟨hs, (hf O hO).2 hs⟩
  · exact (hf O hO).resolve_right fun h => h.1 hs
  · rcases hf O hO with h | h
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem h (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) n)
    · exact h.2

private lemma aevalMemSubmodule_8 (s : K) (n : ℕ) (p : ℚ[X]) (hp : p ∈ degreeLT ℚ (n + 1)) :
    aeval s p ∈ submoduleInProof_58 s n := by
  have hd : p.natDegree < n + 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
      exact_mod_cast hp
  intro O hO
  rw [aeval_eq_sum_range' hd]
  refine ⟨fun hs => sum_mem fun i _ => ?_, fun hs => ?_⟩
  · rw [Algebra.smul_def]
    exact mul_mem (hO _) (pow_mem hs i)
  · have hs0 : s ≠ 0 := fun h => hs (h ▸ zero_mem O)
    rw [Finset.sum_div]
    refine sum_mem fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Algebra.smul_def, mul_div_assoc, div_eq_mul_inv, mul_comm (s ^ i), ← inv_pow_sub₀ hs0 hi]
    exact mul_mem (hO _) (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) _)

private def derivationInProof_18 (s : K) (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] submoduleInProof_58 s n :=
  LinearMap.codRestrict (submoduleInProof_58 s n) ((aeval s).toLinearMap ∘ₗ (degreeLT ℚ (n + 1)).subtype)
    fun p => aevalMemSubmodule_8 s n p p.2

private lemma injectiveDerivation {s : K} (hs : Transcendental ℚ s) (n : ℕ) : Function.Injective (derivationInProof_18 s n) := by
  intro p q h
  apply Subtype.ext
  exact transcendental_iff_injective.mp hs (congrArg Subtype.val h)

private lemma finrankEqAdd_13 (n : ℕ) : finrank ℚ (degreeLT ℚ (n + 1)) = n + 1 := by
  rw [(degreeLTEquiv ℚ (n + 1)).finrank_eq, finrank_fin_fun]

private lemma transcendentalInProof_45 {s : K} (hK : IsCurveFunctionField ℚ K) (hs : ℚ⟮s⟯ = ⊤) :
    Transcendental ℚ s := by
  obtain ⟨⟨t, ht, -⟩, hclImpl⟩ := hK
  intro halg
  obtain ⟨c, hc⟩ := hclImpl s halg
  have hbot : ℚ⟮s⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have htop : t ∈ (⊥ : IntermediateField ℚ K) := hbot ▸ hs ▸ mem_top
  obtain ⟨d, rfl⟩ := mem_bot.mp htop
  exact ht (isAlgebraic_algebraMap d)

theorem genusCondition_4 (degreeLeGenus : CharZeroTranscendentalCondition_3) : GenusCondition_7 := by
  intro K _ _ s hK hs
  have htrImpl := transcendentalInProof_45 hK hs
  obtain ⟨n₀, hn₀⟩ := degreeLeGenus ℚ K hK s htrImpl
  set n := max n₀ (functionFieldGenus ℚ K) with hn
  have key := hn₀ n (le_max_left _ _) (submoduleInProof_58 s n) fun f => valuationLeMax s f n
  rw [finrank_eq_one_iff_eq_top.mpr hs, mul_one] at key
  have hg : functionFieldGenus ℚ K ≤ n := le_max_right _ _
  have hpos : 0 < finrank ℚ (submoduleInProof_58 s n) := by omega
  have : FiniteDimensional ℚ (submoduleInProof_58 s n) := Module.finite_of_finrank_pos hpos
  have hle := LinearMap.finrank_le_finrank_of_injective (injectiveDerivation htrImpl n)
  rw [finrankEqAdd_13] at hle
  omega

end Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
