module
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.DiophantineApplications.CurveFunctionFields.CorollariesCurvesCondition
public import P.DiophantineApplications.CurveFunctionFields.AdjoinEqRingClosureMemIntegral
public import P.DiophantineApplications.CurveFunctionFields.MvPolynomialAeval
public import P.DiophantineApplications.CurveFunctionFields.ForallCongrImpCongrRight
public import P.DiophantineApplications.CurveFunctionFields.MemOrInvMemHt
public import P.DiophantineApplications.CurveFunctionFields.Submodule
public import P.DiophantineApplications.CurveFunctionFields.HderivTranscendental
public import P.DiophantineApplications.CurveFunctionFields.HpAlgebraMap
public import P.DiophantineApplications.CurveFunctionFields.LocalRing

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace NumberFieldIsIntegralCondition

open Polynomial IntermediateField Arithmetic.CurveFunctionFields

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

theorem qEqZero_2 (ht : Transcendental k t) {p : k[X]} (h : aeval t p = 0) : p = 0 := by
  by_contra hp
  exact ht ⟨p, hp, h⟩

theorem pEqQ_21 (ht : Transcendental k t) {p q : k[X]} (h : aeval t p = aeval t q) : p = q :=
  sub_eq_zero.mp (qEqZero_2 ht (by rw [map_sub, h, sub_self]))

theorem qMemAdjoin_2 (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) (n : ℕ) :
    ∀ a b : k[X], b ≠ 0 → b.natDegree = n → q = aeval t a / aeval t b → q ∈ Algebra.adjoin k ({t} : Set K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hb0Impl hn hq
  have hNeInProof : ∀ {p : k[X]}, p ≠ 0 → aeval t p ≠ 0 := fun hp h0 => hp (qEqZero_2 ht h0)
  by_cases hu : IsUnit b
  · obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨C c⁻¹ * a, ?_⟩
    rw [hq]
    simp [div_eq_mul_inv, mul_comm]
  · obtain ⟨P, hP, b₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hb0Impl
    obtain ⟨a', b', hb', hq'⟩ := h P hP
    have hMaxEqLeMaxRight : b' ≠ 0 := fun h0 => hb' (h0 ▸ dvd_zero P)
    have hP0 : P ≠ 0 := left_ne_zero_of_mul hb0Impl
    have hRightNeZeroOfMulDistinct_3 : b₁ ≠ 0 := right_ne_zero_of_mul hb0Impl
    have heq : a * b' = a' * (P * b₁) := by
      apply pEqQ_21 ht
      rw [hq, div_eq_div_iff (hNeInProof hb0Impl) (hNeInProof hMaxEqLeMaxRight)] at hq'
      rw [map_mul, map_mul, hq']
    have hPa : P ∣ a := by
      have hd : P ∣ a * b' := ⟨a' * b₁, by rw [heq]; ring⟩
      exact (hP.prime.dvd_or_dvd hd).resolve_right hb'
    obtain ⟨a₁, rfl⟩ := hPa
    refine ih b₁.natDegree ?_ a₁ b₁ hRightNeZeroOfMulDistinct_3 rfl ?_
    · rw [← hn, natDegree_mul hP0 hRightNeZeroOfMulDistinct_3]
      have := hP.natDegree_pos
      omega
    · rw [hq, map_mul, map_mul, mul_div_mul_left _ _ (hNeInProof hP0)]

theorem qMemAdjoin (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) :
    q ∈ Algebra.adjoin k ({t} : Set K) := by
  obtain ⟨a, b, hb, hq⟩ := h X irreducible_X
  exact qMemAdjoin_2 ht h _ a b (fun h0 => hb (h0 ▸ dvd_zero X)) rfl hq

theorem gNeIsIntegral (hfin : FiniteDimensional k⟮t⟯ K) (x : K) :
    ∃ g : k[X], g ≠ 0 ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t g * x) := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨y, hy, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k ({t} : Set K)) x).exists_integral_multiple
  obtain ⟨g, hg⟩ : (y : K) ∈ (aeval (R := k) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact y.2
  replace hg : aeval t g = (y : K) := hg
  refine ⟨g, ?_, ?_⟩
  · rintro rfl
    exact hy (Subtype.ext (by simpa using hg.symm))
  · rw [hg]
    simpa [Algebra.smul_def] using hint

theorem valuationEqOne_176 {O : ValuationSubring K} (hk : AlgebraMapCondition_8 k K O) (hOMembership_3 : t ∈ O)
    (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) {g : k[X]} (hg : g ≠ 0) :
    O.valuation (aeval t g) = 1 := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hg
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C]
    refine CharZeroValuationSubringCondition_15.valuationEqOne_10 ((_root_.map_ne_zero _).mpr hc.ne_zero) (hk c) ?_
    rw [← map_inv₀]
    exact hk _
  | mul a p ha hp ih =>
    rw [map_mul, Valuation.map_mul, ih ha, mul_one]
    exact le_antisymm ((O.valuation_le_one_iff _).mpr (CharZeroValuationSubringCondition_15.aevalMemAdjoin hk hOMembership_3 p))
      (not_lt.mp (hP p hp))

theorem xMemO_7 (hfin : FiniteDimensional k⟮t⟯ K) {O : ValuationSubring K} (hk : AlgebraMapCondition_8 k K O)
    (hOMembership_3 : t ∈ O) (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) (x : K) : x ∈ O := by
  obtain ⟨g, hg, hint⟩ := gNeIsIntegral hfin x
  have h1 : aeval t g * x ∈ O := (adjoinEqRingClosureMemIntegral k K t _).mpr hint O hk hOMembership_3
  have hvImpl := valuationEqOne_176 hk hOMembership_3 hP hg
  have hg0 : aeval t g ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hvImpl
    exact zero_ne_one hvImpl
  have hinv : (aeval t g)⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hvImpl, inv_one])
  have hm := mul_mem hinv h1
  rwa [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] at hm

theorem isIntegralDivisibility_3 (hfin : FiniteDimensional k⟮t⟯ K) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : x ∈ valuationSubringInProof_41 k K t P) :
    ∃ b : k[X], ¬ P ∣ b ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t b * x) := by
  obtain ⟨g, hg, hint⟩ := gNeIsIntegral hfin x
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hg hP
  refine ⟨b, hb, (adjoinEqRingClosureMemIntegral k K t _).mp fun O hk hOMembership_3 => ?_⟩
  have hgx : aeval t (P ^ n * b) * x ∈ O := (adjoinEqRingClosureMemIntegral k K t _).mpr hint O hk hOMembership_3
  by_cases hlt : O.valuation (aeval t P) < 1
  · exact mul_mem (CharZeroValuationSubringCondition_15.aevalMemAdjoin hk hOMembership_3 b) (hx O ⟨hk, hOMembership_3, hlt⟩)
  · have h1 : O.valuation (aeval t P) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (CharZeroValuationSubringCondition_15.aevalMemAdjoin hk hOMembership_3 P)) (not_lt.mp hlt)
    have e : aeval t (P ^ n * b) * x = aeval t P ^ n * (aeval t b * x) := by
      rw [map_mul, map_pow]
      ring
    rw [← O.valuation_le_one_iff] at hgx ⊢
    rwa [e, Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul] at hgx

theorem traceEqAeval_6 (s x : K) (b : k[X]) :
    (Algebra.trace k⟮t⟯ K (s * (aeval t b * x)) : K) = aeval t b * Algebra.trace k⟮t⟯ K (s * x) := by
  have hb : aeval t b = algebraMap k⟮t⟯ K (aeval (AdjoinSimple.gen k t) b) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [hb, mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rfl

theorem irreducibleInProof_19 : CorollariesCurvesCondition_19 := by
  intro hD k K _ _ _ _ t s ht hfin
  constructor
  · intro hreg f hf
    refine qMemAdjoin ht fun P hP => ?_
    have hloc := (hD k K t P ht hfin hP s).mp fun O hO => hreg O hO.1 hO.2.1
    exact hloc f fun O hO => (adjoinEqRingClosureMemIntegral k K t f).mpr hf O hO.1 hO.2.1
  · intro htrImpl O hk hOMembership_3
    by_cases hP : ∃ P : k[X], Irreducible P ∧ O.valuation (aeval t P) < 1
    · obtain ⟨P, hP, hlt⟩ := hP
      refine (hD k K t P ht hfin hP s).mpr (fun x hx => ?_) O ⟨hk, hOMembership_3, hlt⟩
      obtain ⟨b, hb, hint⟩ := isIntegralDivisibility_3 hfin hP hx
      have hmem := htrImpl _ hint
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, b, hb, ?_⟩
      have hb0Impl : aeval t b ≠ 0 := fun h0 => hb (qEqZero_2 ht h0 ▸ dvd_zero P)
      rw [traceEqAeval_6] at ha
      rw [eq_div_iff hb0Impl, mul_comm]
      exact ha.symm
    · push Not at hP
      have hs := xMemO_7 hfin hk hOMembership_3 (fun P hP' => not_lt.mpr (hP P hP')) s
      exact Submodule.subset_span ⟨s, hs, t, hOMembership_3, rfl⟩

end NumberFieldIsIntegralCondition

open Arithmetic.CurveFunctionFields in
theorem hspanLinearMap : NumberFieldIsIntegralCondition :=
  NumberFieldIsIntegralCondition.irreducibleInProof_19 (forallCongrImpCongrRight memOrInvMemHt finiteDimensionalBas hderivTranscendental mvPolynomialAeval_20
    hpAlgebraMap transcendentalIrreducible)

end Corollaries.Curves
