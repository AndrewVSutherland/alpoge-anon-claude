module

public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Arithmetic.AbelianHeights.Dual IntermediateField
open scoped NNReal

namespace LiftCardinalMkEqMaxLiftNotInfiniteTheory

theorem existsExistsMaxImageMapZero {K : Type} [Field K] (v : Valuation K ℝ≥0) {ι : Type} {s : Finset ι} {t : ι → K}
    (hs : ∑ i ∈ s, t i = 0) (hNeInProof : ∃ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) ∧ t i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, hCardinal⟩ := hNeInProof
  obtain ⟨k, hk, hExistsMaxImage_2⟩ := Finset.exists_max_image s (fun i => v (t i)) ⟨i₀, hi₀⟩
  have hk0Impl : t k ≠ 0 := by
    intro h0
    have h := hExistsMaxImage_2 i₀ hi₀
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact hCardinal h
  have hrestImpl : ∑ i ∈ s.erase k, t i = -t k := by
    rw [← Finset.add_sum_erase s t hk] at hs
    linear_combination hs
  have hFinrankNeNe : (s.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hrestImpl
    exact hk0Impl (neg_eq_zero.mp hrestImpl.symm)
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (s.erase k) (fun i => v (t i)) hFinrankNeNe
  have hle : v (t k) ≤ v (t j) := by
    have h := v.map_sum_le (s := s.erase k) (f := t) (g := v (t j)) hjmax
    rwa [hrestImpl, Valuation.map_neg] at h
  exact ⟨k, hk, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm,
    le_antisymm hle (hExistsMaxImage_2 j (Finset.mem_of_mem_erase hj)), hk0Impl⟩

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem existsMvPolynomialRingHom (J : Type) [Finite J] : ∃ T : J → ℂ, AlgebraicIndependent AlgebraicClosureCarrier T := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis'.{0} AlgebraicClosureCarrier ℂ
  have hQ : Cardinal.mk AlgebraicClosureCarrier ≤ Cardinal.aleph0 := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicClosureCarrier
  have : Infinite ι := by
    by_contra hι
    have : Finite ι := not_infinite_iff_finite.mp hι
    have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic AlgebraicClosureCarrier ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        exact (Algebra.IsAlgebraic.cardinalMk_le_max AlgebraicClosureCarrier ℂ).trans (max_le hQ le_rfl)
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at h
        rw [h]
        exact max_le (max_le hQ Cardinal.mk_le_aleph0) le_rfl
    rw [Cardinal.mk_complex] at hC
    exact absurd hC (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨x ∘ (Infinite.natEmbedding ι ∘ Fin.val ∘ e),
    hx.1.comp _ ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp e.injective))⟩

theorem subIdentity_9 (k : DualDualConditionExpansionData) (extend : ValuationCondition_22) (s : FieldPointAbsoluteValueStrictData) (n : ℕ) :
    ∃ (w : Valuation ℂ ℝ≥0) (T : Fin n → ℂ), MvPolynomialAevalCondition_17 s w T := by
  obtain ⟨T₀, hT₀⟩ := existsMvPolynomialRingHom (Fin n)
  let F := adjoin AlgebraicClosureCarrier (Set.range T₀)
  let T : Fin n → F := fun i => ⟨T₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hT : AlgebraicIndependent AlgebraicClosureCarrier T := AlgebraicIndependent.of_comp F.val hT₀
  have htop : adjoin AlgebraicClosureCarrier (Set.range T) = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, ← Set.range_comp]
    ext x
    rw [mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  obtain ⟨v, hvImpl⟩ := k.dualInProof_9 AlgebraicClosureCarrier F n T s.v hT htop
  obtain ⟨w, hw⟩ := extend F (algebraMap F ℂ) v
  refine ⟨w, T₀, fun P => ?_⟩
  have hP : MvPolynomial.aeval T₀ P = algebraMap F ℂ (MvPolynomial.aeval T P) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [hP, hw, hvImpl]

variable {s : FieldPointAbsoluteValueStrictData} {w : Valuation ℂ ℝ≥0}

theorem mvPolynomialAevalRename {n : ℕ} {T : Fin n → ℂ} (h : MvPolynomialAevalCondition_17 s w T) {J : Type} (e : J ≃ Fin n) :
    MvPolynomialAevalCondition_17 s w (T ∘ e) := by
  classical
  intro P
  rw [← MvPolynomial.aeval_rename, h, MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp [MvPolynomial.coeff_rename_mapDomain _ e.injective]

variable {J : Type} {T : J → ℂ}

theorem regAtEqMvPolynomial (h : MvPolynomialAevalCondition_17 s w T) (P : MvPolynomial J AlgebraicClosureCarrier) : ∃ c, w (MvPolynomial.aeval T P) = s.v c := by
  rw [h]
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · exact ⟨0, by simp [hP]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hP fun d => s.v (P.coeff d)
    exact ⟨_, hd⟩

theorem existsMemAdjoinIffDivAdjoinRangeEq (h : MvPolynomialAevalCondition_17 s w T) {x : ℂ} (hx : x ∈ adjoin AlgebraicClosureCarrier (Set.range T)) : ∃ c, w x = s.v c := by
  obtain ⟨r, hr, q, hq, rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  obtain ⟨a, ha⟩ := regAtEqMvPolynomial h P
  obtain ⟨b, hb⟩ := regAtEqMvPolynomial h Q
  exact ⟨a / b, by rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

theorem existsCoeffRange (h : MvPolynomialAevalCondition_17 s w T) {y : ℂ} (hy : MvPolynomialBoundedDegreeCondition_4 T y) : ∃ c, w y = s.v c := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨p, hp0, hpy⟩ := hy
  let t : ℕ → ℂ := fun i => (p.coeff i : ℂ) * y ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), t i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa [t, Algebra.smul_def] using hpy
  have hNeInProof : ∃ i ∈ Finset.range (p.natDegree + 1), t i ≠ 0 :=
    ⟨p.natDegree, by simp, mul_ne_zero (by simpa using hp0) (pow_ne_zero _ hy0)⟩
  obtain ⟨i, -, j, -, hij, heq, hti⟩ := existsExistsMaxImageMapZero w hsum hNeInProof
  have htjImpl : t j ≠ 0 := by
    rw [← (map_ne_zero w), ← heq, map_ne_zero]
    exact hti
  have hwy : w y ≠ 0 := by rwa [map_ne_zero]
  have key : ∀ i j, i < j → w (t i) = w (t j) → t j ≠ 0 → ∃ c, w y = s.v c := by
    intro i j hlt heq htjImpl
    have hJNotMemA : (p.coeff j : ℂ) ≠ 0 := left_ne_zero_of_mul htjImpl
    obtain ⟨a, ha⟩ := existsMemAdjoinIffDivAdjoinRangeEq h (p.coeff i).2
    obtain ⟨b, hb⟩ := existsMemAdjoinIffDivAdjoinRangeEq h (p.coeff j).2
    have hb0Impl : s.v b ≠ 0 := by rw [← hb, map_ne_zero]; exact hJNotMemA
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have e1 : s.v a = s.v b * w y ^ (m + 1) := by
      have h2 : s.v a * w y ^ i = s.v b * w y ^ (m + 1) * w y ^ i := by
        simp only [t, map_mul, map_pow, ha, hb] at heq
        rw [heq]
        ring
      exact mul_right_cancel₀ (pow_ne_zero _ hwy) h2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.pos_of_ne_zero hm)
    refine ⟨r, (pow_left_inj₀ zero_le zero_le hm).mp ?_⟩
    rw [← map_pow s.v, hr, map_div₀, e1, mul_div_cancel_left₀ _ hb0Impl]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt heq htjImpl
  · exact key j i hlt heq.symm hti

theorem algebraicIndependent_3 (h : MvPolynomialAevalCondition_17 s w T) : AlgebraicIndependent AlgebraicClosureCarrier T := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hNeInProof
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hNeInProof
  have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.mpr hd)
  rw [← h, hP, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
  exact hd hle

theorem schemeIdentity (h : MvPolynomialAevalCondition_17 s w T) (c : AlgebraicClosureCarrier) : w (algebraMap AlgebraicClosureCarrier ℂ c) = s.v c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have h1 := h (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h1
  rw [h1]
  simp [MvPolynomial.support_C, hc]

end LiftCardinalMkEqMaxLiftNotInfiniteTheory

theorem LiftCardinalMkEqMaxLiftNotInfiniteTheory.oneBound_282 (s : FieldPointAbsoluteValueStrictData) {c : AlgebraicClosureCarrier} (hc : IsIntegral ℤ c) : s.v c ≤ 1 :=
  (Valuation.integer.integers s.v).mem_of_integral (hc.tower_top (A := s.v.integer))

theorem extendSchemeIdentityMap : DualDualConditionExpansionData → ValuationCondition_22 → AlgebraicIndependentAlgebraMap := by
  intro k extend _ s J _
  refine ⟨?_, fun w T h => ⟨LiftCardinalMkEqMaxLiftNotInfiniteTheory.algebraicIndependent_3 h, LiftCardinalMkEqMaxLiftNotInfiniteTheory.schemeIdentity h,
    fun c hc => LiftCardinalMkEqMaxLiftNotInfiniteTheory.oneBound_282 s hc, fun y hy => LiftCardinalMkEqMaxLiftNotInfiniteTheory.existsCoeffRange h hy⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨w, T, hT⟩ := LiftCardinalMkEqMaxLiftNotInfiniteTheory.subIdentity_9 k extend s n
  exact ⟨w, T ∘ e, LiftCardinalMkEqMaxLiftNotInfiniteTheory.mvPolynomialAevalRename hT e⟩

end Arithmetic.AbelianHeights.RelativeForm
