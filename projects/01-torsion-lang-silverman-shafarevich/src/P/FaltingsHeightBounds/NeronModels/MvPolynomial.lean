module
public import P.FaltingsHeightBounds.NeronModels.ValueNeZero

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.LogConditionCondition
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (w : HeightOneSpectrum (𝓞 L))
  (R : Subring K) (τ : R →+* MvPowerSeries (Fin g) L) (valuationInProof_102 : Valuation K ℤᵐ⁰)
  (mvPowerSeries_53 : ∀ r : R, valuationInProof_102 (r : K) = hrankHsupp (w.valuation L) (τ r))

include mvPowerSeries_53 in
theorem algebraMapEqValuation (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)
    (mvPowerSeries_49 : ∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) (c : L) :
    valuationInProof_102 (algebraMap L K c) = w.valuation L c := by
  have hint : ∀ c, w.valuation L c ≤ 1 → valuationInProof_102 (algebraMap L K c) = w.valuation L c := by
    intro c hc
    have h1 : MvPowerSeriesCoeffCondition (w.valuation L) (MvPowerSeries.C c : MvPowerSeries (Fin g) L) (w.valuation L c) := by
      simpa using mvPowerSeries_33 (mvPowerSeries_26 (v := w.valuation L) (g := g)) c
    have := mvPowerSeries_53 ⟨_, hR c hc⟩
    rw [mvPowerSeries_49 c _ hc, h1.hrankHsuppEqA] at this
    exact this
  by_cases hc : w.valuation L c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hinv : w.valuation L c⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hc0).1 (lt_of_not_ge hc)).le
    have := hint c⁻¹ hinv
    rw [map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

variable {q : ℤᵐ⁰} (hq : q < 1) (valuationInProof_91 : ∀ r, ReducedBaseCondition (w.valuation L) q (τ r))

include mvPowerSeries_53 hq valuationInProof_91 in
theorem valuationIdentity_38 [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (hvalImpl : ∀ c : L, valuationInProof_102 (algebraMap L K c) = w.valuation L c) (x : K) :
    ∃ c : L, valuationInProof_102 x = valuationInProof_102 (algebraMap L K c) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨α, hα⟩ := (hrankHsupp_2 hq (valuationInProof_91 r)).2
  have hG := hrankHsupp_2 hq (valuationInProof_91 s)
  obtain ⟨β, hβ⟩ := hG.2
  refine ⟨MvPowerSeries.coeff α (τ r) / MvPowerSeries.coeff β (τ s), ?_⟩
  rw [map_div₀ (algebraMap L K), map_div₀ valuationInProof_102, map_div₀ valuationInProof_102, hvalImpl, hvalImpl, hα, hβ]
  exact congrArg₂ (· / ·) (mvPowerSeries_53 r) (mvPowerSeries_53 s)

def mvPolynomialInProof_684 (N : ℕ) (H : MvPowerSeries (Fin g) L) : MvPolynomial (Fin g) L :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (fun α => α.degree < N),
    MvPolynomial.monomial α (MvPowerSeries.coeff α H)

omit [NumberField L] in
theorem mvPolynomialEqDegree_2 (N : ℕ) (H : MvPowerSeries (Fin g) L) (α : Fin g →₀ ℕ) :
    (mvPolynomialInProof_684 N H).coeff α = if α.degree < N then MvPowerSeries.coeff α H else 0 := by
  classical
  simp only [mvPolynomialInProof_684, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : α.degree < N
  · have hmem : α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro j
      have : α j ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa using (this.trans hd.le)
    simp [hd, hmem]
  · simp [hd]

include mvPowerSeries_53 in
theorem valuationMvPowerSeries (T : Fin g → K) {π : L} (hπ : π ≠ 0)
    (hvalImpl : ∀ c : L, valuationInProof_102 (algebraMap L K c) = w.valuation L c)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    (P : MvPolynomial (Fin g) L) :
    MvPowerSeriesCoeffCondition (w.valuation L) (P : MvPowerSeries (Fin g) L) (valuationInProof_102 (MvPolynomial.aeval T P)) := by
  obtain ⟨k₀, hk⟩ := hS P
  obtain ⟨z, hAdjoinMembership_2, valuationInProof_97⟩ := hk k₀ le_rfl
  obtain ⟨a, ha⟩ := existsMvPowerSeries_2 (w.valuation L) P
  have h := mvPowerSeries_53 z
  rw [hAdjoinMembership_2, valuationInProof_97, (mvPowerSeries_33 ha _).hrankHsuppEqA, map_mul, hvalImpl] at h
  have hNeInProof : w.valuation L (π ^ k₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  rwa [mul_left_cancel₀ hNeInProof h]

include mvPowerSeries_53 hq valuationInProof_91 in
theorem bNeMvPolynomial [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (hvalImpl : ∀ c : L, valuationInProof_102 (algebraMap L K c) = w.valuation L c) (T : Fin g → K)
    (mvPolynomialInProof_1021 : ∀ P : MvPolynomial (Fin g) L,
      MvPowerSeriesCoeffCondition (w.valuation L) (P : MvPowerSeries (Fin g) L) (valuationInProof_102 (MvPolynomial.aeval T P)))
    {π : L} (hπ : π ≠ 0)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    {x : K} (hx : valuationInProof_102 x ≤ 1) :
    ∃ (B A : MvPolynomial (Fin g) L) (b : L), b ≠ 0 ∧ valuationInProof_102 (MvPolynomial.aeval T B) = w.valuation L b ∧
      valuationInProof_102 (MvPolynomial.aeval T A) ≤ w.valuation L b ∧
      valuationInProof_102 (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) < w.valuation L b := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [show algebraMap R K r = (r : K) from rfl, show algebraMap R K s = (s : K) from rfl] at hx ⊢
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hF := hrankHsupp_2 hq (valuationInProof_91 r)
  have hG := hrankHsupp_2 hq (valuationInProof_91 s)
  have hbv : hrankHsupp (w.valuation L) (τ s) ≠ 0 := fun h => hinj s hs0 (hG.iffGIdentity.1 h)
  obtain ⟨α₀, hα₀⟩ := hG.2
  have hb0Impl : MvPowerSeries.coeff α₀ (τ s) ≠ 0 := by
    intro h
    apply hbv
    rw [← hα₀, h, map_zero]
  have hrs : hrankHsupp (w.valuation L) (τ r) ≤ hrankHsupp (w.valuation L) (τ s) := by
    rw [map_div₀, mvPowerSeries_53 r, mvPowerSeries_53 s] at hx
    exact (div_le_one₀ (zero_lt_iff.2 hbv)).1 hx
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hbv)
  simp only [Units.val_mk0] at hN
  set bv := hrankHsupp (w.valuation L) (τ s)
  have finsuppSingle_53 : ∀ H : MvPowerSeries (Fin g) L, ReducedBaseCondition (w.valuation L) q H → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (H - (mvPolynomialInProof_684 N H : MvPowerSeries (Fin g) L))) < bv := by
    intro H hH α
    rw [map_sub, MvPolynomial.coeff_coe, mvPolynomialEqDegree_2]
    split_ifs with hd
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 hbv
    · rw [sub_zero]
      exact (hH α).trans_lt ((pow_le_pow_right_of_le_one' hq.le (not_lt.1 hd)).trans_lt hN)
  have hle : ∀ (H : MvPowerSeries (Fin g) L) (a : ℤᵐ⁰), MvPowerSeriesCoeffCondition (w.valuation L) H a → a ≤ bv → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (mvPolynomialInProof_684 N H : MvPowerSeries (Fin g) L)) ≤ bv := by
    intro H a ha hab α
    rw [MvPolynomial.coeff_coe, mvPolynomialEqDegree_2]
    split_ifs
    · exact (ha.1 α).trans hab
    · rw [map_zero]
      exact zero_le'
  have hBle := hle (τ s) bv hG le_rfl
  have hAle := hle (τ r) _ hF hrs
  have hDegreeEqBy_2 : α₀.degree < N := by
    by_contra h
    have := (valuationInProof_91 s α₀).trans (pow_le_pow_right_of_le_one' hq.le (not_lt.1 h))
    rw [hα₀] at this
    exact absurd hN (not_lt.2 this)
  have hBmax : MvPowerSeriesCoeffCondition (w.valuation L) (mvPolynomialInProof_684 N (τ s) : MvPowerSeries (Fin g) L) bv :=
    ⟨hBle, α₀, by rw [MvPolynomial.coeff_coe, mvPolynomialEqDegree_2, if_pos hDegreeEqBy_2, hα₀]⟩
  have hMvPolynomialEqIsomorphic : valuationInProof_102 (MvPolynomial.aeval T (mvPolynomialInProof_684 N (τ s))) = bv := (mvPolynomialInProof_1021 _).isomorphicImpl hBmax
  have hAevalIdentity_66 : valuationInProof_102 (MvPolynomial.aeval T (mvPolynomialInProof_684 N (τ r))) ≤ bv := by
    obtain ⟨α, hα⟩ := (mvPolynomialInProof_1021 (mvPolynomialInProof_684 N (τ r))).2
    rw [← hα]
    exact hAle α
  refine ⟨mvPolynomialInProof_684 N (τ s), mvPolynomialInProof_684 N (τ r), _, hb0Impl, hMvPolynomialEqIsomorphic.trans hα₀.symm, hα₀.symm ▸ hAevalIdentity_66, ?_⟩
  rw [hα₀]
  obtain ⟨powEqMul_2, hKLePow⟩ := hS (mvPolynomialInProof_684 N (τ s))
  obtain ⟨powEqMul, hkA⟩ := hS (mvPolynomialInProof_684 N (τ r))
  obtain ⟨onePoint_3, hOnePointMax, hOnePointMax_2⟩ := hKLePow (max powEqMul_2 powEqMul) (le_max_left _ _)
  obtain ⟨onePointSubfield, hMaxLeMaxRight_2, hMaxLeMaxRight_3⟩ := hkA (max powEqMul_2 powEqMul) (le_max_right _ _)
  have hm0 : w.valuation L (π ^ max powEqMul_2 powEqMul) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  have hdivImpl : (s : K) * ((r : K) / s) = r := by field_simp
  have boundedDegree_145 : ((onePoint_3 * r - onePointSubfield * s : R) : K) = algebraMap L K (π ^ max powEqMul_2 powEqMul) * (s : K) *
      (MvPolynomial.aeval T (mvPolynomialInProof_684 N (τ s)) * ((r : K) / s) - MvPolynomial.aeval T (mvPolynomialInProof_684 N (τ r))) := by
    push_cast
    rw [hOnePointMax, hMaxLeMaxRight_2]
    simp only [map_pow]
    linear_combination (-(algebraMap L K π ^ max powEqMul_2 powEqMul * MvPolynomial.aeval T (mvPolynomialInProof_684 N (τ s)))) * hdivImpl
  have hMulEqMvPowerSeries : τ (onePoint_3 * r - onePointSubfield * s) = MvPowerSeries.C (π ^ max powEqMul_2 powEqMul) *
      ((mvPolynomialInProof_684 N (τ s) : MvPowerSeries (Fin g) L) * τ r - (mvPolynomialInProof_684 N (τ r) : MvPowerSeries (Fin g) L) * τ s) := by
    rw [map_sub, map_mul, map_mul, hOnePointMax_2, hMaxLeMaxRight_3]
    ring
  have hbbImpl : bv * bv ≠ 0 := mul_ne_zero hbv hbv
  have hValuationEqBy_53 : valuationInProof_102 ((onePoint_3 * r - onePointSubfield * s : R) : K) < w.valuation L (π ^ max powEqMul_2 powEqMul) * (bv * bv) := by
    obtain ⟨γ, hγ⟩ := (hrankHsupp_2 hq (valuationInProof_91 (onePoint_3 * r - onePointSubfield * s))).2
    rw [mvPowerSeries_53, ← hγ, hMulEqMvPowerSeries, MvPowerSeries.coeff_C_mul, map_mul]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hm0)
    have hidImpl : (mvPolynomialInProof_684 N (τ s) : MvPowerSeries (Fin g) L) * τ r -
        (mvPolynomialInProof_684 N (τ r) : MvPowerSeries (Fin g) L) * τ s =
        (mvPolynomialInProof_684 N (τ s) : MvPowerSeries (Fin g) L) * (τ r - mvPolynomialInProof_684 N (τ r)) -
          (mvPolynomialInProof_684 N (τ r) : MvPowerSeries (Fin g) L) * (τ s - mvPolynomialInProof_684 N (τ s)) := by ring
    rw [hidImpl, map_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ hbbImpl fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (hBle p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (finsuppSingle_53 _ (valuationInProof_91 r) p.2) (zero_lt_iff.2 hbv))
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ hbbImpl fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (hAle p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (finsuppSingle_53 _ (valuationInProof_91 s) p.2) (zero_lt_iff.2 hbv))
  rw [boundedDegree_145, map_mul, map_mul, hvalImpl, mvPowerSeries_53 s] at hValuationEqBy_53
  by_contra hgeImpl
  push_neg at hgeImpl
  have := mul_le_mul' (le_refl (w.valuation L (π ^ max powEqMul_2 powEqMul) * bv)) hgeImpl
  exact absurd hValuationEqBy_53 (not_lt.2 (by rw [← mul_assoc]; exact this))

end Arithmetic.AbelianHeights.Neron.LogConditionCondition
