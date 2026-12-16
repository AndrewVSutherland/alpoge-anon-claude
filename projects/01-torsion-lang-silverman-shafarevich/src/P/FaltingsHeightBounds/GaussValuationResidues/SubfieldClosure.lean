module
public import P.FaltingsHeightBounds.GaussValuationExtensions.DerivationHuHcardCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.UpdateCondition
open Polynomial
open scoped NNReal

namespace SubfieldClosureCondition_3

variable {F : Type} [Field F] {v : Valuation F ℝ≥0}

private lemma huHcardIff {x : F} (hx : v x ≤ 1) : huHcard v x hx = 0 ↔ v x < 1 := by
  unfold huHcard
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma huHcardIdentity_4 {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x * y) ≤ 1) :
    huHcard v (x * y) hxy = huHcard v x hx * huHcard v y hy :=
  map_mul (IsLocalRing.residue v.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private lemma huHcardIdentity_13 {x y : F} (e : x = y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    huHcard v x hx = huHcard v y hy := by
  subst e; rfl

private def algebIdentity (v : Valuation F ℝ≥0) (K : Subfield (DepSubalgebraEndDegreeDepData v)) : Subring F :=
  (K.toSubring.comap (IsLocalRing.residue v.valuationSubring)).map v.valuationSubring.subtype

private lemma algebIdentityIffHuHcard {K : Subfield (DepSubalgebraEndDegreeDepData v)} {x : F} (hx : v x ≤ 1) :
    x ∈ algebIdentity v K ↔ huHcard v x hx ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable [Algebra AlgebraicClosureCarrier F]

private lemma algebraMapMembership (scaleInProof_5 : PrimeIsPrimitiveRootCondition) {s : FieldPointAbsoluteValueStrictData} (hplImpl : ArithmeticCondition_4 s v) (K : Subfield (DepSubalgebraEndDegreeDepData v))
    (hK : ∀ y : DepSubalgebraEndDegreeDepData v, y ^ s.p ∈ K) (c : AlgebraicClosureCarrier) (hc : s.v c ≤ 1) : algebraMap AlgebraicClosureCarrier F c ∈ algebIdentity v K := by
  have hc' : v (algebraMap AlgebraicClosureCarrier F c) ≤ 1 := by rw [hplImpl.const]; exact hc
  rw [algebIdentityIffHuHcard hc']
  obtain ⟨n, hn, hlt⟩ := (scaleInProof_5 s).2.1 c hc
  have h0 : IsLocalRing.residue v.valuationSubring
      ((⟨algebraMap AlgebraicClosureCarrier F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap AlgebraicClosureCarrier F c, hc'⟩) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have e1 : (((⟨algebraMap AlgebraicClosureCarrier F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap AlgebraicClosureCarrier F c, hc'⟩ :
        v.valuationSubring) : F) = algebraMap AlgebraicClosureCarrier F (c ^ s.p ^ n - c) := by
      rw [map_sub, map_pow]; rfl
    rw [e1, hplImpl.const]
    exact hlt
  rw [map_sub, map_pow, sub_eq_zero] at h0
  have e : huHcard v (algebraMap AlgebraicClosureCarrier F c) hc' = huHcard v (algebraMap AlgebraicClosureCarrier F c) hc' ^ s.p ^ n := h0.symm
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact hK _

private lemma aevalMemAdjoin (scaleInProof_5 : PrimeIsPrimitiveRootCondition) {s : FieldPointAbsoluteValueStrictData} (hplImpl : ArithmeticCondition_4 s v) {K : Subfield (DepSubalgebraEndDegreeDepData v)}
    (hK : ∀ y : DepSubalgebraEndDegreeDepData v, y ^ s.p ∈ K) {g : ℕ} (T : Fin g → F) (hT : ∀ i, T i ∈ algebIdentity v K)
    (P : MvPolynomial (Fin g) AlgebraicClosureCarrier) (hP : ∀ d, s.v (P.coeff d) ≤ 1) : MvPolynomial.aeval T P ∈ algebIdentity v K := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (algebraMapMembership scaleInProof_5 hplImpl K hK _ (hP d)) (Subring.prod_mem _ fun i _ => pow_mem (hT i) _)

private lemma toRingHomIdentity (s : FieldPointAbsoluteValueStrictData) {g : ℕ} {T : Fin g → F} {y : F} (hy : y ∈ Subring.closure (Set.range T)) :
    ∃ P : MvPolynomial (Fin g) AlgebraicClosureCarrier, (∀ d, s.v (P.coeff d) ≤ 1) ∧ MvPolynomial.aeval T P = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.aeval_X _ _⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  | zero => exact ⟨0, fun d => by simp, map_zero _⟩
  | one => exact ⟨1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact s.v.map_add_le (hP d) (hQ d), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun d => by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact hP d, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, map_mul _ _ _⟩
    rw [MvPolynomial.coeff_mul]
    exact s.v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

private lemma yMemAlgebIdentity (scaleInProof_5 : PrimeIsPrimitiveRootCondition) {s : FieldPointAbsoluteValueStrictData} (hplImpl : ArithmeticCondition_4 s v) {K : Subfield (DepSubalgebraEndDegreeDepData v)}
    (hK : ∀ y : DepSubalgebraEndDegreeDepData v, y ^ s.p ∈ K) {g : ℕ} {T : Fin g → F} (hT : ∀ i, T i ∈ algebIdentity v K)
    (hG : ContinuousOnPtsCondition s.v v T) {y : F} (hy : y ∈ Subfield.closure (Set.range T)) (hvImpl : v y ≤ 1) :
    y ∈ algebIdentity v K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨P, -, rfl⟩ := toRingHomIdentity s ha
  obtain ⟨Q, -, rfl⟩ := toRingHomIdentity s hb
  by_cases h0 : MvPolynomial.aeval T Q = 0
  · rw [h0, div_zero]
    exact zero_mem _
  have hAevalGtElim : Q ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨d₀, hd₀, hmax⟩ := Q.support.exists_max_image (fun d => s.v (Q.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hAevalGtElim))
  have hc : Q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hle : ∀ d, s.v (Q.coeff d) ≤ s.v (Q.coeff d₀) := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have hvalImpl : ∀ R : MvPolynomial (Fin g) AlgebraicClosureCarrier, MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * R) =
      algebraMap AlgebraicClosureCarrier F (Q.coeff d₀)⁻¹ * MvPolynomial.aeval T R := fun R => by
    rw [map_mul, MvPolynomial.aeval_C]
  have hQ' : ∀ d, s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hle d) (zero_le)
  have comapAlgebraMap_11 : v (MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q)) = 1 := by
    rw [hG]
    apply le_antisymm (Finset.sup_le fun d _ => hQ' d)
    have hMvPolynomialEqBy_6 : d₀ ∈ (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d)) hMvPolynomialEqBy_6)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hy' : MvPolynomial.aeval T P / MvPolynomial.aeval T Q =
      MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * P) /
        MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q) := by
    rw [hvalImpl, hvalImpl, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc))]
  rw [hy'] at hvImpl ⊢
  set P' := MvPolynomial.C (Q.coeff d₀)⁻¹ * P
  set Q' := MvPolynomial.C (Q.coeff d₀)⁻¹ * Q
  have hMvPolynomialDistinct_13 : MvPolynomial.aeval T Q' ≠ 0 := fun h => by
    rw [h, map_zero] at comapAlgebraMap_11
    exact zero_ne_one comapAlgebraMap_11
  have hPv : v (MvPolynomial.aeval T P') ≤ 1 := by
    rw [← div_mul_cancel₀ (MvPolynomial.aeval T P') hMvPolynomialDistinct_13, map_mul, comapAlgebraMap_11, mul_one]
    exact hvImpl
  have hP' : ∀ d, s.v (P'.coeff d) ≤ 1 := fun d => by
    by_cases hd : d ∈ P'.support
    · rw [hG] at hPv
      exact le_trans (Finset.le_sup (f := fun d => s.v (P'.coeff d)) hd) hPv
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have constInProof_2 := aevalMemAdjoin scaleInProof_5 hplImpl hK T hT P' hP'
  have matrixGeneralLinearGroup_3 := aevalMemAdjoin scaleInProof_5 hplImpl hK T hT Q' hQ'
  have hQ1Impl : v (MvPolynomial.aeval T Q') ≤ 1 := comapAlgebraMap_11.le
  rw [algebIdentityIffHuHcard hPv] at constInProof_2
  rw [algebIdentityIffHuHcard hQ1Impl] at matrixGeneralLinearGroup_3
  rw [algebIdentityIffHuHcard hvImpl]
  have hr : huHcard v (MvPolynomial.aeval T Q') hQ1Impl ≠ 0 := by
    rw [Ne, huHcardIff, comapAlgebraMap_11]
    exact lt_irrefl 1
  have hm := huHcardIdentity_4 hvImpl hQ1Impl (by rw [div_mul_cancel₀ _ hMvPolynomialDistinct_13]; exact hPv)
  rw [huHcardIdentity_13 (div_mul_cancel₀ _ hMvPolynomialDistinct_13) _ hPv] at hm
  rw [eq_div_of_mul_eq hr hm.symm]
  exact div_mem constInProof_2 matrixGeneralLinearGroup_3

end SubfieldClosureCondition_3

open SubfieldClosureCondition_3 in
public theorem subfieldClosure_4 : SubfieldClosureCondition_3 := by
  intro scaleInProof_5 F _ _ s v g T h
  classical
  set K := Subfield.closure (Set.range (fun y : DepSubalgebraEndDegreeDepData v => y ^ s.p) ∪
    Set.range fun i => huHcard v (T i) (h.frame.mem i)) with hLogIdentity_4
  have hK : ∀ y : DepSubalgebraEndDegreeDepData v, y ^ s.p ∈ K := fun y => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hT : ∀ i, T i ∈ algebIdentity v K := fun i =>
    (algebIdentityIffHuHcard (h.frame.mem i)).2 (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (DepSubalgebraEndDegreeDepData v) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    have h1 : v ((s.p : ℕ) : F) < 1 := by
      rw [← map_natCast (algebraMap AlgebraicClosureCarrier F), h.place.const]
      exact s.lt
    have h2 : ((s.p : ℕ) : DepSubalgebraEndDegreeDepData v) = huHcard v ((s.p : ℕ) : F) h1.le := by
      rw [← map_natCast (IsLocalRing.residue v.valuationSubring)]
      rfl
    rw [h2, huHcardIff]
    exact h1
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hx' : v x ≤ 1 := hx
  change huHcard v x hx' ∈ K
  obtain ⟨q, hq, evalDerivative_2, hMvPolynomialHx⟩ := h.mvPolynomialInProof_17 x hx'
  obtain ⟨valuationSubringMembership_2, hPolynomialIdentity_4⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hq n).2⟩, rfl⟩ :
      q ∈ Polynomial.lifts v.valuationSubring.subtype)
  have hcoefImpl : ∀ n, IsLocalRing.residue v.valuationSubring (valuationSubringMembership_2.coeff n) ∈ K := fun n => by
    have e0 := congrArg (fun p => Polynomial.coeff p n) hPolynomialIdentity_4
    simp only [Polynomial.coeff_map] at e0
    have e : valuationSubringMembership_2.coeff n = ⟨q.coeff n, (hq n).2⟩ := Subtype.ext e0
    have genIdentity := yMemAlgebIdentity scaleInProof_5 h.place hK hT h.algebraicIndependentIdentity (hq n).1 (hq n).2
    rw [algebIdentityIffHuHcard (hq n).2] at genIdentity
    rw [e]
    exact genIdentity
  obtain ⟨hOfRealRatCastIdentity, hIrreducibleIdentity⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoefImpl n⟩, by rw [Polynomial.coeff_map]; rfl⟩ :
      valuationSubringMembership_2.map (IsLocalRing.residue v.valuationSubring) ∈ Polynomial.lifts (algebraMap K (DepSubalgebraEndDegreeDepData v)))
  have logHeightLeFinrank : ∀ r : (v.valuationSubring)[X],
      ((r.eval (⟨x, hx'⟩ : v.valuationSubring) : v.valuationSubring) : F) =
        (r.map v.valuationSubring.subtype).eval x := fun r => by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom v.valuationSubring.subtype (⟨x, hx'⟩ : v.valuationSubring)).symm
  set submoduleInProof_41 := huHcard v x hx' with hxb
  have hPolynomialIdentity_44 : Polynomial.aeval submoduleInProof_41 hOfRealRatCastIdentity = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hIrreducibleIdentity, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) valuationSubringMembership_2 = 0
    rw [Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, logHeightLeFinrank, hPolynomialIdentity_4]
    exact evalDerivative_2
  have hderImpl : Polynomial.aeval submoduleInProof_41 (Polynomial.derivative hOfRealRatCastIdentity) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hIrreducibleIdentity,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) (Polynomial.derivative valuationSubringMembership_2) ≠ 0
    rw [Polynomial.eval₂_hom, Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, logHeightLeFinrank,
      ← Polynomial.derivative_map, hPolynomialIdentity_4, hMvPolynomialHx]
    exact lt_irrefl 1
  have hint : IsIntegral K submoduleInProof_41 := ⟨Polynomial.X ^ s.p - Polynomial.C ⟨submoduleInProof_41 ^ s.p, hK submoduleInProof_41⟩,
    Polynomial.monic_X_pow_sub_C _ s.prime.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      rfl⟩
  have hsep : IsSeparable K submoduleInProof_41 := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    obtain ⟨r, hr⟩ := minpoly.dvd K submoduleInProof_41 hPolynomialIdentity_44
    apply hderImpl
    rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hpc : submoduleInProof_41 ∈ perfectClosure K (DepSubalgebraEndDegreeDepData v) :=
    (mem_perfectClosure_iff_pow_mem s.p).2 ⟨1, by rw [pow_one]; exact ⟨⟨submoduleInProof_41 ^ s.p, hK submoduleInProof_41⟩, rfl⟩⟩
  have hmem : submoduleInProof_41 ∈ separableClosure K (DepSubalgebraEndDegreeDepData v) ⊓ perfectClosure K (DepSubalgebraEndDegreeDepData v) :=
    ⟨mem_separableClosure_iff.2 hsep, hpc⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hk]
  exact k.2

end Arithmetic.AbelianHeights.Dual.UpdateCondition
