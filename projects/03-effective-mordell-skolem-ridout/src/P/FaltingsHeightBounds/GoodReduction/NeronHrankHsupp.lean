module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubringPolynomialCondition
public import P.FaltingsHeightBounds.GoodReduction.GenLift
public import P.FaltingsHeightBounds.GoodReduction.HrankHsupp

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8.NumberFieldHeightOneSpectrum_14
open NumberField IsDedekindDomain
open scoped Polynomial

theorem xLeWithZero {x : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hx : x < 1) :
    x ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log hx0] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega

section Ring
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring K)

theorem aevalMemAdjoin {q : F[X]} (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) {x : K}
    (hx : x ∈ O) : Polynomial.aeval x q ∈ O := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hq i)) (pow_mem hx i)

theorem oMembership_5 {g : F[X]} (hg : g.Monic) (hc : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1)
    {θ : K} (hθ : Polynomial.aeval θ g = 0) : θ ∈ O := by
  have hlifts : g.map (algebraMap F K) ∈ Polynomial.lifts (algebraMap O K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (O.valuation_le_one_iff _).1 (hc k)⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts (hg.map _)
  have hI : IsIntegral O θ := ⟨q, hqm, by
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, hθ]⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hI
  rw [← hy]
  exact y.2

theorem valuationLeOne_47 {p q : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) (i : ℕ) :
    O.valuation (algebraMap F K ((p * q).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_mul, map_sum]
  exact sum_mem fun x _ => by
    rw [map_mul]
    exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) ((O.valuation_le_one_iff _).1 (hq _))

theorem valuationLeOne_59 {p : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (i : ℕ) : O.valuation (algebraMap F K ((Polynomial.derivative p).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_derivative, map_mul]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) (by simpa using natCast_mem O (i + 1))

end Ring

theorem bEqOne {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : b = 1 :=
  le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)

theorem neron (hG : NumberFieldHeightOneSpectrum_53) (hS : ValuationSubringPolynomialCondition_2) (hR : ValuationSubringPolynomialCondition_4) :
    NumberFieldHeightOneSpectrum_14 := by
  intro L K _ _ _ _ n u θ w f A B D O hadj hmonImpl oneLeExpExp hrootsInProof_8 hf hB hDle hHBAlgebraMap setInProof_4 hOL hrank
  set F := IntermediateField.adjoin L (Set.range u) with hF
  let inlInr_6 : Fin n → F := fun i => ⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial (Fin n) L →ₐ[L] F := MvPolynomial.aeval inlInr_6
  have hψ : ∀ P, algebraMap F K (ψ P) = MvPolynomial.aeval u P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, ψ, MvPolynomial.aeval_X]; rfl
  have hcmp : ∀ a b : L, O.valuation (algebraMap L K a) ≤ O.valuation (algebraMap L K b) ↔
      w.valuation L a ≤ w.valuation L b := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have h1 : 0 < O.valuation (algebraMap L K b) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
    have h2 : 0 < w.valuation L b := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hb
    rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
      O.valuation_le_one_iff, hOL]
  have hlt : ∀ c : L, O.valuation (algebraMap L K c) < 1 ↔ w.valuation L c < 1 := by
    intro c
    have h := hcmp 1 c
    simp only [map_one] at h
    exact lt_iff_lt_of_le_iff_le h
  have hEqInProof_36 := hG L K n u w O setInProof_4 hOL fun q hq0Impl hq x hx hxi => (hrank q hq0Impl hq).2 x hx hxi
  have hValuationIdentity_33 : ∀ y : F, ∃ c : L, O.valuation (algebraMap F K y) = O.valuation (algebraMap L K c) := by
    intro y
    obtain ⟨r, hr, s, hs, hy⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    have hy' : algebraMap F K y = MvPolynomial.aeval u P / MvPolynomial.aeval u Q := hy
    rw [hy']
    rcases eq_or_ne P 0 with rfl | hP
    · exact ⟨0, by simp⟩
    rcases eq_or_ne Q 0 with rfl | hQ
    · exact ⟨0, by simp⟩
    obtain ⟨d, -, -, hvImpl⟩ := hEqInProof_36 P hP
    obtain ⟨d', -, -, hv'⟩ := hEqInProof_36 Q hQ
    exact ⟨P.coeff d / Q.coeff d', by rw [map_div₀, map_div₀, map_div₀, hvImpl, hv']⟩
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  have hDvdNegIdentity : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  set endRatFunc : F := algebraMap L F π with hIdealIdentity_10
  have hAlgebraMapIdentity_219 : algebraMap F K endRatFunc = algebraMap L K π := (IsScalarTower.algebraMap_apply L F K π).symm
  have hMapNeZeroDistinct_10 : endRatFunc ≠ 0 := (map_ne_zero _).2 hValueNeZero
  have hValuationEqZeroLtIff_4 : O.valuation (algebraMap F K endRatFunc) < 1 := by rw [hAlgebraMapIdentity_219]; exact (hlt π).2 hDvdNegIdentity
  have hValuationDistinct_11 : O.valuation (algebraMap F K endRatFunc) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hMapNeZeroDistinct_10
  have hValuationStrictBound_3 : ∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K endRatFunc) := by
    intro y hy
    obtain ⟨c, hc⟩ := hValuationIdentity_33 y
    rw [hc] at hy ⊢
    rw [hAlgebraMapIdentity_219, hcmp]
    have hw := (hlt c).1 hy
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    rw [hπ]
    exact xLeWithZero ((Valuation.ne_zero_iff _).2 hc0) hw
  have hrk : ∀ x : K, x ≠ 0 → ∃ m : ℕ, O.valuation (algebraMap F K endRatFunc) ^ m ≤ O.valuation x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hrank π hValueNeZero hDvdNegIdentity).1 x⁻¹
    refine ⟨k, ?_⟩
    have h := (O.valuation_le_one_iff _).2 hk
    have hx0 : 0 < O.valuation x := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hx
    simp only [map_mul, map_pow, map_inv₀] at h
    rw [← div_eq_mul_inv, div_le_one₀ hx0] at h
    rw [hAlgebraMapIdentity_219]
    exact h
  set g : F[X] := f.map (ψ : MvPolynomial (Fin n) L →+* F) with hg
  have hgcImpl : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1 := by
    intro i
    rw [hg, Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (f.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (setInProof_4 (f.coeff i)).2 (hf i)
  have hgm : g.Monic := hmonImpl.map _
  have hcomp : (algebraMap F K).comp (ψ : MvPolynomial (Fin n) L →+* F) =
      (MvPolynomial.aeval u).toRingHom := RingHom.ext hψ
  have hPolynomialIdentity_22 : Polynomial.aeval θ g = 0 := by
    rw [Polynomial.aeval_def, hg, Polynomial.eval₂_map, hcomp]
    exact oneLeExpExp
  have hAlgebraMapEqMemInsertSelf : θ ∈ O := oMembership_5 O hgm hgcImpl hPolynomialIdentity_22
  have hD0 : D ≠ 0 := by
    obtain ⟨d, hd⟩ := hHBAlgebraMap
    rintro rfl
    simp at hd
  have hValuationEqOne : O.valuation (MvPolynomial.aeval u D) = 1 := by
    obtain ⟨d, -, hmax, hvImpl⟩ := hEqInProof_36 D hD0
    obtain ⟨d₀, hd₀⟩ := hHBAlgebraMap
    have hWLeD : w.valuation L (D.coeff d) = 1 := le_antisymm (hDle d) (hd₀ ▸ hmax d₀)
    rw [hvImpl]
    refine le_antisymm ?_ ?_
    · have h := (hcmp (D.coeff d) 1).2 (by rw [hWLeD, map_one])
      simpa using h
    · have h := (hcmp 1 (D.coeff d)).2 (by rw [hWLeD, map_one])
      simpa using h
  set B' : F[X] := B.map (ψ : MvPolynomial (Fin n) L →+* F) with hB'
  have indepInProof_48 : ∀ i, O.valuation (algebraMap F K (B'.coeff i)) ≤ 1 := by
    intro i
    rw [hB', Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (B.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (setInProof_4 (B.coeff i)).2 (hB i)
  have logHeightLeFinrank : Polynomial.aeval θ B' * Polynomial.aeval θ (Polynomial.derivative g) = MvPolynomial.aeval u D := by
    have h := congrArg (fun p => Polynomial.aeval θ (p.map (ψ : MvPolynomial (Fin n) L →+* F))) hrootsInProof_8
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      map_add, map_mul, Polynomial.aeval_C] at h
    rw [← hg, ← hB', hPolynomialIdentity_22, mul_zero, zero_add] at h
    rw [h]
    exact hψ D
  have hunit : O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 := by
    refine bEqOne ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O indepInProof_48 hAlgebraMapEqMemInsertSelf))
      ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O (valuationLeOne_59 O hgcImpl) hAlgebraMapEqMemInsertSelf)) ?_
    rw [← map_mul, logHeightLeFinrank, hValuationEqOne]
  have hgen : ∀ x : K, ∃ h : F[X], x = Polynomial.aeval θ h := by
    have hIsIntegralEqPolynomial_2 : IsIntegral F θ := ⟨g, hgm, by rw [← Polynomial.aeval_def]; exact hPolynomialIdentity_22⟩
    have htop : IntermediateField.adjoin F {θ} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := L), hF,
        IntermediateField.adjoin_adjoin_left]
      exact hadj
    intro x
    have hx : x ∈ (IntermediateField.adjoin F {θ}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralEqPolynomial_2.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨h, hh⟩ := hx
    exact ⟨h, hh.symm⟩
  have hstepImpl := hS F K O endRatFunc θ g hMapNeZeroDistinct_10 hValuationStrictBound_3 hgm hgcImpl hPolynomialIdentity_22 hunit
  have hValuationBound : ∀ N : ℕ, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      Polynomial.aeval θ h ≠ 0 → O.valuation (algebraMap F K endRatFunc) ^ N ≤ O.valuation (Polynomial.aeval θ h) →
      ∃ k : ℕ, O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K endRatFunc) ^ k := by
    intro N
    induction N with
    | zero =>
      intro h hI _ hle
      refine ⟨0, ?_⟩
      rw [pow_zero] at hle ⊢
      exact le_antisymm ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O hI hAlgebraMapEqMemInsertSelf)) hle
    | succ N ih =>
      intro h hI hNeInProof hle
      by_cases h1 : O.valuation (Polynomial.aeval θ h) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt1 : O.valuation (Polynomial.aeval θ h) < 1 :=
        lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O hI hAlgebraMapEqMemInsertSelf)) h1
      obtain ⟨t, r, -, hr, htv, hEqImpl⟩ := hstepImpl h hI hlt1
      have hVrEqExp : O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K endRatFunc) * O.valuation (Polynomial.aeval θ r) := by
        have h' := congrArg O.valuation hEqImpl
        rw [map_mul, map_mul, htv, one_mul] at h'
        exact h'
      have hr0 : Polynomial.aeval θ r ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at hVrEqExp
        exact hNeInProof ((Valuation.zero_iff _).1 hVrEqExp)
      have hle' : O.valuation (algebraMap F K endRatFunc) ^ N ≤ O.valuation (Polynomial.aeval θ r) := by
        rw [hVrEqExp, pow_succ, mul_comm] at hle
        exact (mul_le_mul_iff_right₀ (zero_lt_iff.2 hValuationDistinct_11)).1 hle
      obtain ⟨k, hk⟩ := ih r hr hr0 hle'
      exact ⟨k + 1, by rw [hVrEqExp, hk, pow_succ, mul_comm]⟩
  have hpres : ∀ m : ℕ, ∀ x ∈ O, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      algebraMap F K (endRatFunc ^ m) * x = Polynomial.aeval θ h →
      ∃ h' t : F[X], (∀ i, O.valuation (algebraMap F K (h'.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h' := by
    intro m
    induction m with
    | zero =>
      intro x _ h hI hEqImpl
      refine ⟨h, 1, hI, fun i => ?_, by simp, by rw [← hEqImpl]; simp⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    | succ m ih =>
      intro x hx h hI hEqImpl
      have hpowImpl : O.valuation (algebraMap F K (endRatFunc ^ (m + 1))) < 1 := by
        rw [map_pow, map_pow]
        exact pow_lt_one₀ zero_le' hValuationEqZeroLtIff_4 (Nat.succ_ne_zero m)
      have hlt1 : O.valuation (Polynomial.aeval θ h) < 1 := by
        rw [← hEqImpl, map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)).trans_lt hpowImpl
      obtain ⟨t₁, r, ht₁, hr, hHEqHstep, hEq'⟩ := hstepImpl h hI hlt1
      have hK0Membership : algebraMap F K endRatFunc ≠ 0 := (map_ne_zero _).2 hMapNeZeroDistinct_10
      have hEq2 : algebraMap F K (endRatFunc ^ m) * (x * Polynomial.aeval θ t₁) = Polynomial.aeval θ r := by
        apply mul_left_cancel₀ hK0Membership
        rw [← hEq', ← hEqImpl, pow_succ, map_mul]
        ring
      have hx' : x * Polynomial.aeval θ t₁ ∈ O := mul_mem hx (aevalMemAdjoin O ht₁ hAlgebraMapEqMemInsertSelf)
      obtain ⟨h', t, hh', ht, htv, hHhHx⟩ := ih _ hx' r hr hEq2
      refine ⟨h', t₁ * t, hh', valuationLeOne_47 O ht₁ ht, ?_, ?_⟩
      · rw [map_mul, map_mul, hHEqHstep, htv, one_mul]
      · rw [map_mul, ← mul_assoc, hHhHx]
  have hden : ∀ y : F, ∃ k : ℕ, O.valuation (algebraMap F K (endRatFunc ^ k * y)) ≤ 1 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have hIsIntegralIdentity : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy
    obtain ⟨k, hk⟩ := hrk (algebraMap F K y)⁻¹ (inv_ne_zero hIsIntegralIdentity)
    refine ⟨k, ?_⟩
    have hy0 : O.valuation (algebraMap F K y) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hIsIntegralIdentity
    rw [map_inv₀] at hk
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (algebraMap F K endRatFunc) ^ k * O.valuation (algebraMap F K y)
        ≤ (O.valuation (algebraMap F K y))⁻¹ * O.valuation (algebraMap F K y) :=
          mul_le_mul_of_nonneg_right hk zero_le'
      _ = 1 := inv_mul_cancel₀ hy0
  choose kf hkf using hden
  have hValuationBound_5 : ∀ x ∈ O, ∃ h t : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h := by
    intro x hx
    obtain ⟨h₀, hh₀⟩ := hgen x
    set m := h₀.support.sup fun i => kf (h₀.coeff i)
    have hI₀ : ∀ i, O.valuation (algebraMap F K ((Polynomial.C (endRatFunc ^ m) * h₀).coeff i)) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ h₀.support
      · have hle : kf (h₀.coeff i) ≤ m := Finset.le_sup (f := fun i => kf (h₀.coeff i)) hi
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, map_mul]
        refine mul_le_one' ?_ (hkf _)
        rw [map_pow, map_pow]
        exact pow_le_one' hValuationEqZeroLtIff_4.le _
      · rw [Polynomial.notMem_support_iff.1 hi, mul_zero, map_zero, map_zero]
        exact zero_le'
    exact hpres m x hx _ hI₀ (by rw [map_mul, Polynomial.aeval_C, ← hh₀])
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    have key : ∀ y ∈ O, y ≠ 0 → ∃ k : ℕ, O.valuation y = O.valuation (algebraMap F K endRatFunc) ^ k := by
      intro y hy hy0
      obtain ⟨h, t, hI, -, htv, hEqImpl⟩ := hValuationBound_5 y hy
      have hvImpl : O.valuation y = O.valuation (Polynomial.aeval θ h) := by rw [← hEqImpl, map_mul, htv, mul_one]
      have listHeightLog : Polynomial.aeval θ h ≠ 0 := by
        rw [← hEqImpl]
        refine mul_ne_zero hy0 fun h0 => ?_
        rw [h0, map_zero] at htv
        exact zero_ne_one htv
      obtain ⟨N, hN⟩ := hrk _ listHeightLog
      obtain ⟨k, hk⟩ := hValuationBound N h hI listHeightLog hN
      exact ⟨k, hvImpl.trans hk⟩
    by_cases hxO : x ∈ O
    · obtain ⟨k, hk⟩ := key x hxO hx0
      exact ⟨π ^ k, by rw [hk, map_pow, map_pow, hAlgebraMapIdentity_219]⟩
    · have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
      obtain ⟨k, hk⟩ := key x⁻¹ hxi (inv_ne_zero hx0)
      refine ⟨(π ^ k)⁻¹, ?_⟩
      rw [map_inv₀] at hk
      rw [map_inv₀, map_inv₀, map_pow, map_pow, ← hAlgebraMapIdentity_219, ← hk, inv_inv]
  · obtain ⟨q, hq, hq1Impl, hq2Impl⟩ := hR F K O θ g hgm hgcImpl hPolynomialIdentity_22 hunit hValuationBound_5 x hx
    refine ⟨q.map (algebraMap F K), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Polynomial.coeff_map, ← O.valuation_le_one_iff]
      exact hq i
    · rw [Polynomial.coeff_map]
      exact (q.coeff i).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hq1Impl
    · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hq2Impl

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8.NumberFieldHeightOneSpectrum_14

namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8

public theorem neronHrankHsupp : NumberFieldHeightOneSpectrum_14 :=
  NumberFieldHeightOneSpectrum_14.neron NumberFieldHeightOneSpectrum_14.hrankHsupp NumberFieldHeightOneSpectrum_14.liftInProof_12
    NumberFieldHeightOneSpectrum_14.genLift

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8
