module
public import P.DiophantineApplications.RationalDistanceSets.NatDegreeLeD

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem CorollariesCurvesCondition_5.hInProof_3 {t : K} {ω ω' : ι → K} (hminImpl : CorollariesCurvesCondition_5 k t ω)
    (hScIdentity_4 : SubringFormLatticeActionData k t ω')
    (hle : ∑ l, isIntegralAdjoin_3 k t (ω' l) ≤ ∑ l, isIntegralAdjoin_3 k t (ω l)) : CorollariesCurvesCondition_5 k t ω' :=
  ⟨hScIdentity_4, fun hSumLeSum h'' => hle.trans (hminImpl.2 hSumLeSum h'')⟩

theorem algebraMapEqW_4
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t w : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hw : IsIntegral (Algebra.adjoin k {t}) w) (h0 : isIntegralAdjoin_3 k t w = 0) :
    ∃ a : k, algebraMap k K a = w := by
  have hB := isIntegralAdjoin_22 (valueNeZero_28 ht) hw
  rw [h0, pow_zero, mul_one] at hB
  exact hK w (isAlgebraicInProof_35 ht hw hB)

theorem oneIdentity_202
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hminImpl : CorollariesCurvesCondition_5 k t ω)
    (i0 : ι) : ∃ ω' : ι → K, CorollariesCurvesCondition_5 k t ω' ∧ ω' i0 = 1 := by
  classical
  obtain ⟨c, hc⟩ := hminImpl.1.genInProof 1 isIntegral_one
  obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ : ∃ analyticAtInProof, c analyticAtInProof ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    simp [hallImpl] at hc
  have hdegImpl := hminImpl.natDegreeLeD_8 hK ht hcard c (D := 0) (by simpa [← hc] using isIntegral_one)
    analyticAtInProof hAlgebraMapNeZero
  obtain ⟨a, ha⟩ := algebraMapEqW_4 hK ht (hminImpl.1.integral analyticAtInProof)
    (by omega)
  have hli := hminImpl.1.linearIndependentGtPow hcard
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hli.ne_zero analyticAtInProof (by rw [← ha, map_zero])
  have hupd : SubringFormLatticeActionData k t (Function.update ω analyticAtInProof 1) := by
    convert hminImpl.1.updateMemUniv analyticAtInProof (inv_ne_zero ha0) 0 using 2
    simp only [← ha, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, map_inv₀]
    exact (inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k K).injective).2 ha0)).symm
  have hminImpl_2 : CorollariesCurvesCondition_5 k t (Function.update ω analyticAtInProof 1) := by
    refine hminImpl.lamInProof_2 hupd fun l => ?_
    rcases eq_or_ne l analyticAtInProof with rfl | hl
    · rw [Function.update_self, valueEqZero_384]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hl]
  refine ⟨Function.update ω analyticAtInProof 1 ∘ Equiv.swap i0 analyticAtInProof,
    hminImpl_2.hInProof_3 (hupd.algebraicNumbers_2 _) ?_, by simp⟩
  exact le_of_eq (Equiv.sum_comp (Equiv.swap i0 analyticAtInProof)
    fun l => isIntegralAdjoin_3 k t (Function.update ω analyticAtInProof 1 l))

theorem traceEqZero_9 [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] {ω : ι → K} (hminImpl : CorollariesCurvesCondition_5 k t ω) (i0 : ι)
    (h1 : ω i0 = 1) : ∃ ω' : ι → K, CorollariesCurvesCondition_5 k t ω' ∧ ω' i0 = 1 ∧
      ∀ l, l ≠ i0 → Algebra.trace k⟮t⟯ K (ω' l) = 0 := by
  classical
  have ht0Impl := valueNeZero_28 ht
  have hp : ∀ l, ∃ p : k[X], ((Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) = aeval t p :=
    fun l => traceEqAeval ht k⟮t⟯ rfl (hminImpl.1.integral l)
  choose p hp using hp
  have hdegImpl : ∀ l, (p l).natDegree ≤ isIntegralAdjoin_3 k t (ω l) := by
    intro l
    have hB := isIntegralAdjoin_22 ht0Impl (hminImpl.1.integral l)
    obtain ⟨q, hq⟩ := traceEqAeval (transcendentalInProof_2 ht) k⟮t⟯ (intermediateFieldIdentity_10 t).symm hB
    have hmem : t⁻¹ ^ isIntegralAdjoin_3 k t (ω l) ∈ k⟮t⟯ :=
      pow_mem (inv_mem (mem_adjoin_simple_self k t)) _
    have hsmImpl : ω l * t⁻¹ ^ isIntegralAdjoin_3 k t (ω l) =
        (⟨t⁻¹ ^ isIntegralAdjoin_3 k t (ω l), hmem⟩ : k⟮t⟯) • ω l := by
      rw [mulIdentity_751, mul_comm]
    rw [hsmImpl, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul, hp l] at hq
    apply natDegreeLeD_9 ht (q := q)
    rw [← hq, mul_comm _ (aeval t (p l)), mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0Impl, one_pow,
      mul_one]
  have hn0Impl : (finrank k⟮t⟯ K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let r : ι → k[X] := fun l => if l = i0 then 0 else -(C ((finrank k⟮t⟯ K : k)⁻¹) * p l)
  have hr0 : r i0 = 0 := by simp [r]
  have hScIdentity_4 := hminImpl.1.mvPolynomialDvdAeval i0 r hr0
  have hminImpl_2 := hminImpl.lamInProof_2 hScIdentity_4 fun l => by
    apply dBound_5
    rw [add_mul]
    refine (isIntegralAdjoin_22 ht0Impl (hminImpl.1.integral l)).add ?_
    refine isIntegralAdjoin_14 ht0Impl (hminImpl.1.integral i0) ?_
    rw [h1, valueEqZero_384, add_zero]
    by_cases hl : l = i0
    · simp [r, hl]
    · simp only [r, hl, ↓reduceIte, natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (hdegImpl l)
  refine ⟨_, hminImpl_2, by simp [hr0, h1], fun l hl => ?_⟩
  apply Subtype.ext
  have hρ : aeval t (r l) * ω i0 =
      algebraMap k⟮t⟯ K ⟨aeval t (r l), aevalMembership_15 t _⟩ := by
    rw [h1, mul_one]
    rfl
  rw [hρ, map_add, Algebra.trace_algebraMap, AddMemClass.coe_add, hp l]
  have hNatDegreeNeCastNeZero : (finrank k⟮t⟯ K : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hl, ↓reduceIte, aeval_neg, map_mul, aeval_C, map_inv₀, map_natCast,
    SetLike.mk_smul_of_tower_mk, smul_neg, nsmul_eq_mul, ZeroMemClass.coe_zero, r]
  rw [← mul_assoc, mul_inv_cancel₀ hNatDegreeNeCastNeZero, one_mul, add_neg_cancel]

theorem CorollariesCurvesCondition_5.valuePos_118
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hminImpl : CorollariesCurvesCondition_5 k t ω)
    {i0 : ι} (h1 : ω i0 = 1) {l : ι} (hl : l ≠ i0) : 0 < isIntegralAdjoin_3 k t (ω l) := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨a, ha⟩ := algebraMapEqW_4 hK ht (hminImpl.1.integral l) h0
  have hli := hminImpl.1.linearIndependentGtPow hcard
  have key := Fintype.linearIndependent_iff.1 hli
    (Pi.single l 1 - Pi.single i0 (algebraMap k k⟮t⟯ a)) ?_ l
  · simp [hl] at key
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, ← ha, Algebra.smul_def, mul_one, sub_eq_zero]
    rfl

theorem CorollariesCurvesCondition_5.aevalIdentity_317
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hminImpl : CorollariesCurvesCondition_5 k t ω)
    {f : K} (hf : IsIntegral (Algebra.adjoin k {t⁻¹}) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ isIntegralAdjoin_3 k t (ω l)) := by
  have ht0Impl := valueNeZero_28 ht
  obtain ⟨N, hN⟩ : ∃ N, IsIntegral (Algebra.adjoin k {t}) (f * t ^ N) := by
    have h := existsIsIntegralAdjoin (inv_ne_zero ht0Impl) hf
    rwa [inv_inv] at h
  obtain ⟨c, hc⟩ := hminImpl.1.genInProof _ hN
  have hfe : (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ N = f := by
    rw [← hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0Impl, one_pow, mul_one]
  have hdegImpl := hminImpl.natDegreeLeD_8 hK ht hcard c (D := N) (by rw [hfe]; exact hf)
  refine ⟨fun l => reflect (N - isIntegralAdjoin_3 k t (ω l)) (c l), ?_⟩
  rw [← hfe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hclImpl : c l = 0
  · simp [hclImpl]
  have hl := hdegImpl l hclImpl
  rw [← aevalIdentity_101 ht0Impl (show (c l).natDegree ≤ N - isIntegralAdjoin_3 k t (ω l) by omega)]
  obtain ⟨E, hE⟩ : ∃ E, N = E + isIntegralAdjoin_3 k t (ω l) := ⟨N - isIntegralAdjoin_3 k t (ω l), by omega⟩
  rw [hE, Nat.add_sub_cancel, pow_add]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ ht0Impl, one_pow, mul_one]

end Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
