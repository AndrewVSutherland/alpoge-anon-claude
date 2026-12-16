module

public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaAffineCharts.ExistsBasisLinearIndependent
public import P.FaltingsHeightBounds.ThetaAffineCharts.FormallyEtaleOfIsSeparable

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain KaehlerDifferential

theorem finiteDimensionalIntermediateField_5 (L' K' : Type) [Field L'] [Field K']
    [Algebra L' K'] {g : ℕ} (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (hfg : (⊤ : IntermediateField L' K').FG) :
    FiniteDimensional (IntermediateField.adjoin L' (Set.range x)) K' := by
  classical
  have halg := hx.isAlgebraic_field
  obtain ⟨S, hSfinImpl, hS⟩ := IntermediateField.fg_def.1 hfg
  have htop : IntermediateField.adjoin (IntermediateField.adjoin L' (Set.range x)) S = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top L' hS
  have : Finite S := hSfinImpl.to_subtype
  have hfd : FiniteDimensional (IntermediateField.adjoin L' (Set.range x))
      (IntermediateField.adjoin (IntermediateField.adjoin L' (Set.range x)) S) :=
    IntermediateField.finiteDimensional_adjoin fun s _ =>
      (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private theorem derivationEqSum_10 (L' K' : Type) [Field L'] [Field K'] [Algebra L' K']
    [CharZero L'] {g : ℕ} (x : Fin g → K') (hx : IsTranscendenceBasis L' x) :
    ∃ δ : Fin g → Derivation L' K' K', (∀ i j, δ i (x j) = if i = j then 1 else 0) ∧
      ∀ w, D L' K' w = ∑ j, δ j w • D L' K' (x j) := by
  classical
  set E := IntermediateField.adjoin L' (Set.range x)
  let y : Fin g → E := fun j => ⟨x j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hy : AlgebraicIndependent L' y := AlgebraicIndependent.of_comp E.val hx.1
  have hIntermediateFieldEqTop_9 : IntermediateField.adjoin L' (Set.range y) = ⊤ := by
    apply IntermediateField.map_injective E.val
    have hc : (⇑E.val ∘ y) = x := rfl
    rw [IntermediateField.adjoin_map, ← Set.range_comp, hc]
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    constructor
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  obtain ⟨hli, hspImpl⟩ := existsBasisLinearIndependent L' E g y hy hIntermediateFieldEqTop_9
  have : Algebra.IsAlgebraic E K' := hx.isAlgebraic_field
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L' E).injective
  obtain ⟨linearIndependentInProof_54, hspImpl_2⟩ := formallyEtaleOfIsSeparable L' E K' g y hli hspImpl
  let b : Module.Basis (Fin g) K' Ω[K'⁄L'] := Module.Basis.mk linearIndependentInProof_54 (by rw [hspImpl_2])
  have hb : ∀ j, b j = D L' K' (x j) := fun j => by
    simp only [b, Module.Basis.mk_apply]
    rfl
  let δ : Fin g → Derivation L' K' K' := fun j => (b.coord j).compDer (D L' K')
  have hδ : ∀ j w, δ j w = b.repr (D L' K' w) j := fun j w => rfl
  refine ⟨δ, fun i j => ?_, fun w => ?_⟩
  · rw [hδ, ← hb, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  · conv_lhs => rw [← b.sum_repr (D L' K' w)]
    simp only [hδ, hb]

private theorem mvPolynomialIdentity_378 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (x : Fin g → K') (δ : Derivation L' K' K') (i : Fin g)
    (hδ : ∀ j, δ (x j) = if i = j then 1 else 0) (P : MvPolynomial (Fin g) L') :
    δ (MvPolynomial.aeval x P) = MvPolynomial.aeval x (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.aeval_X, hδ]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, smul_eq_mul, Pi.single_apply]
    by_cases h : i = j
    · subst h
      simp [mul_comm]
    · simp [h, Ne.symm h, mul_comm]

private theorem oMembership_43 {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] {g : ℕ} (x : Fin g → K') (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K')
    (mvPolynomialInProof_1021 : ∀ P : MvPolynomial (Fin g) L',
        MvPolynomial.aeval x P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1)
    (hunit : ∀ f ∈ IntermediateField.adjoin L' (Set.range x), f ≠ 0 → ∃ c : L', c ≠ 0 ∧
        f / algebraMap L' K' c ∈ O ∧ algebraMap L' K' c / f ∈ O)
    (δ : Derivation L' K' K') (i : Fin g) (hδ : ∀ j, δ (x j) = if i = j then 1 else 0)
    (f : K') (hFMemIntermediateField : f ∈ IntermediateField.adjoin L' (Set.range x)) (hFMemO : f ∈ O) : δ f ∈ O := by
  classical
  have hpd : ∀ P : MvPolynomial (Fin g) L', MvPolynomial.aeval x P ∈ O →
      δ (MvPolynomial.aeval x P) ∈ O := by
    intro P hP
    rw [mvPolynomialIdentity_378 x δ i hδ, mvPolynomialInProof_1021]
    intro d
    rw [MvPolynomial.coeff_pderiv, map_mul]
    have hn : w'.valuation L' ((d i + 1 : ℕ) : L') ≤ 1 := by
      have := w'.valuation_le_one (K := L') ((d i + 1 : ℕ) : 𝓞 L')
      simpa using this
    push_cast at hn
    exact mul_le_one' ((mvPolynomialInProof_1021 P).1 hP _) hn
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L' x f).1 hFMemIntermediateField
  by_cases hs : MvPolynomial.aeval x s = 0
  · rw [hs, div_zero, map_zero]
    exact O.zero_mem
  have hsF : MvPolynomial.aeval x s ∈ IntermediateField.adjoin L' (Set.range x) :=
    (IntermediateField.mem_adjoin_range_iff L' x _).2 ⟨s, 1, by simp⟩
  obtain ⟨c, hc0, hc1, hc2Impl⟩ := hunit _ hsF hs
  have hCoeffEqPosOfNeZero : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
  set r' := MvPolynomial.C c⁻¹ * r
  set s' := MvPolynomial.C c⁻¹ * s
  have hr' : MvPolynomial.aeval x r' = MvPolynomial.aeval x r / algebraMap L' K' c := by
    simp [r', div_eq_inv_mul]
  have hs' : MvPolynomial.aeval x s' = MvPolynomial.aeval x s / algebraMap L' K' c := by
    simp [s', div_eq_inv_mul]
  have hFinitePlaceIdentity_2 : MvPolynomial.aeval x s' ≠ 0 := by
    rw [hs']
    exact div_ne_zero hs hCoeffEqPosOfNeZero
  have hquot : MvPolynomial.aeval x r / MvPolynomial.aeval x s =
      MvPolynomial.aeval x r' / MvPolynomial.aeval x s' := by
    rw [hr', hs']
    field_simp
  have hMvPolynomialEqHs : MvPolynomial.aeval x s' ∈ O := by rw [hs']; exact hc1
  have hMvPolynomialEqBy_17 : (MvPolynomial.aeval x s')⁻¹ ∈ O := by
    rw [hs', inv_div]; exact hc2Impl
  have hValuationIdentity_28 : MvPolynomial.aeval x r' ∈ O := by
    have : MvPolynomial.aeval x r' =
        MvPolynomial.aeval x r / MvPolynomial.aeval x s * MvPolynomial.aeval x s' := by
      rw [hquot]
      field_simp
    rw [this]
    exact mul_mem hFMemO hMvPolynomialEqHs
  rw [hquot, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine mul_mem (pow_mem hMvPolynomialEqBy_17 2) (sub_mem (mul_mem hMvPolynomialEqHs (hpd _ hValuationIdentity_28))
    (mul_mem hValuationIdentity_28 (hpd _ hMvPolynomialEqHs)))


private theorem bMemO_2 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') (b : K')
    (hb : ∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
      Polynomial.aeval b p = 0) : b ∈ O := by
  by_contra hbO
  obtain ⟨p, hmonImpl, hcoeff, oneLeExpExp⟩ := hb
  have hb0Impl : b ≠ 0 := fun h => hbO (h ▸ O.zero_mem)
  have hinv : b⁻¹ ∈ O := (O.mem_or_inv_mem b).resolve_left hbO
  set n := p.natDegree with natDegreeInProof_33
  have hn : 0 < n := by
    by_contra h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonImpl (by omega)
    simp [this] at oneLeExpExp
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmonImpl.coeff_natDegree, one_smul]
    at oneLeExpExp
  apply hbO
  have h' : b ^ n = -∑ k ∈ Finset.range n, p.coeff k • b ^ k := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact oneLeExpExp
  have hbnImpl : b = b ^ n * b⁻¹ ^ (n - 1) := by
    rw [show b ^ n = b ^ (n - 1) * b by rw [← pow_succ, Nat.sub_add_cancel hn], mul_comm _ b,
      mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0Impl, one_pow, mul_one]
  rw [hbnImpl, h', neg_mul, Finset.sum_mul]
  refine neg_mem (sum_mem fun k hk => ?_)
  have hk' : k ≤ n - 1 := by
    simp only [Finset.mem_range] at hk
    omega
  have e : b ^ k * (b⁻¹ ^ (n - 1 - k) * b⁻¹ ^ k) = b⁻¹ ^ (n - 1 - k) := by
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hb0Impl, one_pow, mul_one]
  rw [Algebra.smul_def, mul_assoc, ← pow_sub_mul_pow b⁻¹ hk', e]
  exact mul_mem (hcoeff k) (pow_mem hinv _)


private theorem isIntegralMemIco {K' : Type} [Field K'] (R : Subring K') (w : K') (hw : w ≠ 0)
    (m : ℕ) (a : ℕ → K') (ha : ∀ k, a k ∈ R)
    (hrel : ∑ k ∈ Finset.range (m + 1), a k * w ^ k = 0) (j : ℕ) (hj : j ≤ m) :
    IsIntegral R (∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ (k - j)) := by
  classical
  rcases hj.eq_or_lt with rfl | hjm
  · simp only [Finset.Ico_self, Finset.sum_empty]
    exact isIntegral_zero
  set t := ∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ (k - j) with ht
  have htzImpl : t = ∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ ((k : ℤ) - j) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : j ≤ k := by simp at hk; omega
    rw [← zpow_natCast, Nat.cast_sub hk']
  have hneg : t = -∑ k ∈ Finset.range (j + 1), a k * w ^ ((k : ℤ) - j) := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun k => a k * w ^ ((k : ℤ) - j))
      (show j + 1 ≤ m + 1 by omega)
    have hallImpl : ∑ k ∈ Finset.range (m + 1), a k * w ^ ((k : ℤ) - j) = 0 := by
      have : ∑ k ∈ Finset.range (m + 1), a k * w ^ ((k : ℤ) - j) =
          (∑ k ∈ Finset.range (m + 1), a k * w ^ k) * w ^ (-(j : ℤ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sub_eq_add_neg, zpow_add₀ hw, zpow_natCast, mul_assoc]
      rw [this, hrel, zero_mul]
    rw [htzImpl]
    linear_combination hsplit + hallImpl
  let N : Submodule R K' :=
    Submodule.span R ((fun e : ℤ => w ^ e) '' Set.Icc (-(j : ℤ)) ((m : ℤ) - j - 1))
  have hgen : ∀ e : ℤ, -(j : ℤ) ≤ e → e ≤ (m : ℤ) - j - 1 → w ^ e ∈ N := fun e h1 h2 =>
    Submodule.subset_span ⟨e, ⟨h1, h2⟩, rfl⟩
  have htermImpl : ∀ k (e : ℤ), -(j : ℤ) ≤ e → e ≤ (m : ℤ) - j - 1 → a k * w ^ e ∈ N := by
    intro k e h1 h2
    have := N.smul_mem (⟨a k, ha k⟩ : R) (hgen e h1 h2)
    simpa [Subring.smul_def] using this
  apply isIntegral_of_smul_mem_submodule N
  · intro hN
    have h0 := hgen (-(j : ℤ)) le_rfl (by omega)
    rw [hN, Submodule.mem_bot] at h0
    exact zpow_ne_zero _ hw h0
  · exact Submodule.fg_span ((Set.finite_Icc _ _).image _)
  · intro n hn
    induction hn using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact N.smul_mem r hx
    | mem x hx =>
      obtain ⟨e, ⟨he1, he2Impl⟩, rfl⟩ := hx
      rw [smul_eq_mul]
      rcases le_or_gt 0 e with he | he
      · rw [hneg, neg_mul, Finset.sum_mul]
        refine N.neg_mem (N.sum_mem fun k hk => ?_)
        have hk : k ≤ j := by simp at hk; omega
        rw [mul_assoc, ← zpow_add₀ hw]
        exact htermImpl k _ (by omega) (by omega)
      · rw [htzImpl, Finset.sum_mul]
        refine N.sum_mem fun k hk => ?_
        have hk : j + 1 ≤ k ∧ k ≤ m := by simp at hk; omega
        rw [mul_assoc, ← zpow_add₀ hw]
        exact htermImpl k _ (by omega) (by omega)

private theorem monicEqZero_21 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') (b : K')
    (hb : IsIntegral (F.toSubalgebra.toSubring ⊓ O.toSubring : Subring K') b) :
    ∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
      Polynomial.aeval b p = 0 := by
  obtain ⟨q, hqm, hq⟩ := hb
  let φ : (F.toSubalgebra.toSubring ⊓ O.toSubring : Subring K') →+* F :=
    { toFun := fun r => ⟨r, (Subring.mem_inf.1 r.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨q.map φ, hqm.map φ, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (Subring.mem_inf.1 (q.coeff k).2).2
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hq

private theorem polynomialIdentity_111 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') [FiniteDimensional F K'] (w : K')
    (hw : w ∈ O) : ∃ b s : K',
      (∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
        Polynomial.aeval b p = 0) ∧
      (∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
        Polynomial.aeval s p = 0) ∧ s⁻¹ ∈ O ∧ w = b / s := by
  classical
  set R : Subring K' := F.toSubalgebra.toSubring ⊓ O.toSubring with hR
  by_cases hw0 : w = 0
  · exact ⟨0, 1, monicEqZero_21 O F 0 isIntegral_zero,
      monicEqZero_21 O F 1 isIntegral_one, by simp, by simp [hw0]⟩
  have hint : IsIntegral F w := IsIntegral.of_finite F w
  set Q := minpoly F w with hQ
  set m := Q.natDegree with hm
  set q : ℕ → K' := fun k => algebraMap F K' (Q.coeff k) with hq
  set v := O.valuation with hvImpl
  obtain ⟨mvPolynomialInProof, hMvPolynomialExistsMaxImage, hk0Impl⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun k => v (q k))
    ⟨0, by simp⟩
  set T := (Finset.range (m + 1)).filter (fun k => v (q k) = v (q mvPolynomialInProof)) with hTdef
  have hT : T.Nonempty := ⟨mvPolynomialInProof, Finset.mem_filter.2 ⟨hMvPolynomialExistsMaxImage, rfl⟩⟩
  set r := T.max' hT with maxInProof_116
  have realInProof_70 : r ∈ T := T.max'_mem hT
  have hrm : r < m + 1 := Finset.mem_range.1 (Finset.mem_filter.1 realInProof_70).1
  have hVrEqExp : v (q r) = v (q mvPolynomialInProof) := (Finset.mem_filter.1 realInProof_70).2
  have hCoeffIdentity_40 : ∀ k, ¬ k < m + 1 → q k = 0 := by
    intro k hk
    have : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [q, this]
  have hmax : ∀ k, v (q k) ≤ v (q r) := by
    intro k
    by_cases hk : k < m + 1
    · rw [hVrEqExp]; exact hk0Impl k (Finset.mem_range.2 hk)
    · rw [hCoeffIdentity_40 k hk, map_zero]; exact zero_le
  have hlead : q m = 1 := by
    simp only [q, m, Q, (minpoly.monic hint).coeff_natDegree, map_one]
  have hByIdentity_478 : 1 ≤ v (q r) := by
    have := hmax m
    rwa [hlead, map_one] at this
  have hSumEqSumIcoSuccBot : q r ≠ 0 := by
    intro h
    rw [h, map_zero] at hByIdentity_478
    exact absurd hByIdentity_478 (not_le.2 zero_lt_one)
  have hZeroLtIffIdentity_15 : 0 < v (q r) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hSumEqSumIcoSuccBot)
  have hgt : ∀ k, r < k → v (q k) < v (q r) := by
    intro k hk
    by_cases injRingHom : k < m + 1
    · rcases (hmax k).lt_or_eq with h | h
      · exact h
      · have hkT : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 injRingHom, h.trans hVrEqExp⟩
        exact absurd (T.le_max' k hkT) (by omega)
    · rw [hCoeffIdentity_40 k injRingHom, map_zero]; exact hZeroLtIffIdentity_15
  set a : ℕ → K' := fun k => q k / q r with ha
  have haR : ∀ k, a k ∈ R := by
    intro k
    refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · show q k / q r ∈ F
      exact F.div_mem (Q.coeff k).2 (Q.coeff r).2
    · show q k / q r ∈ O
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax k) zero_le
  have hrel0 : ∑ k ∈ Finset.range (m + 1), q k * w ^ k = 0 := by
    have := minpoly.aeval F w
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [Algebra.smul_def, q] using this
  have hrel : ∑ k ∈ Finset.range (m + 1), a k * w ^ k = 0 := by
    simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, hrel0, zero_div]
  set t : ℕ → K' := fun j => ∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ (k - j) with htdef
  have hDivSelfIdentity_3 : a r = 1 := div_self hSumEqSumIcoSuccBot
  have htrImpl : v (t r) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    have hk' : r < k := by simp at hk; omega
    have hak : v (a k) < 1 := by
      rw [ha, map_div₀]
      exact (div_lt_one₀ hZeroLtIffIdentity_15).2 (hgt k hk')
    have hwk : v (w ^ (k - r)) ≤ 1 := (O.valuation_le_one_iff _).2 (pow_mem hw _)
    rw [map_mul]
    calc v (a k) * v (w ^ (k - r)) ≤ v (a k) * 1 := by gcongr
      _ = v (a k) := mul_one _
      _ < 1 := hak
  set s := 1 + t r with hsdef
  have hvs : v s = 1 := Valuation.map_one_add_of_lt _ htrImpl
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hvs
    exact zero_ne_one hvs
  have hLeSupRightIdentity : s⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, hvs, inv_one]
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    apply hs0
    rw [← hrel, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1),
      hsdef, htdef]
    simp only [hr0] at hDivSelfIdentity_3 ⊢
    simp [hDivSelfIdentity_3]
  have hb : t (r - 1) = w * s := by
    simp only [htdef, hsdef]
    rw [show r - 1 + 1 = r by omega, Finset.sum_eq_sum_Ico_succ_bot hrm, hDivSelfIdentity_3, mul_add,
      Finset.mul_sum]
    congr 1
    · rw [show r - (r - 1) = 1 by omega, pow_one, one_mul, mul_one]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : r + 1 ≤ k := by simp at hk; omega
      rw [show k - (r - 1) = (k - r) + 1 by omega, pow_succ]
      ring
  refine ⟨t (r - 1), s,
    monicEqZero_21 O F _ (isIntegralMemIco R w hw0 m a haR hrel (r - 1) (by omega)),
    monicEqZero_21 O F _
      (IsIntegral.add isIntegral_one (isIntegralMemIco R w hw0 m a haR hrel r (by omega))),
    hLeSupRightIdentity, ?_⟩
  rw [hb, mul_div_cancel_right₀ _ hs0]

private theorem polynomialMemO {K' R : Type} [Field K'] [CommRing R] [Algebra R K']
    (O : ValuationSubring K') (y : K') (hy : y ∈ O) (hR : ∀ a : R, algebraMap R K' a ∈ O)
    (q : Polynomial R) : Polynomial.aeval y q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [Polynomial.aeval_monomial]; exact mul_mem (hR a) (pow_mem hy n)

private theorem polynomialIdentity_139 {L' K' R : Type} [Field L'] [Field K'] [Algebra L' K']
    [CommRing R] [Algebra R K'] (O : ValuationSubring K') (δ : Derivation L' K' K') (y : K')
    (hy : y ∈ O) (hR : ∀ a : R, δ (algebraMap R K' a) ∈ O) (q : Polynomial R) :
    ∃ r ∈ O, δ (Polynomial.aeval y q) =
      r + Polynomial.aeval y (Polynomial.derivative q) * δ y := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r1, hr1, h1⟩ := hp
    obtain ⟨r2, hr2Impl, h2⟩ := hq
    refine ⟨r1 + r2, add_mem hr1 hr2Impl, ?_⟩
    rw [map_add, map_add, h1, h2, Polynomial.derivative_add, map_add]
    ring
  | monomial n a =>
    refine ⟨y ^ n * δ (algebraMap R K' a), mul_mem (pow_mem hy n) (hR a), ?_⟩
    rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      Polynomial.derivative_monomial, Polynomial.aeval_monomial, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private theorem polynomialDistinct_10 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [CharZero K'] (O : ValuationSubring K') (F : IntermediateField L' K') [FiniteDimensional F K']
    {g : ℕ} (δ : Fin g → Derivation L' K' K') (hδ : ∀ i, ∀ f ∈ F, f ∈ O → δ i f ∈ O) :
    ∃ β : K', β ≠ 0 ∧ ∀ i b, (∃ p : Polynomial F, p.Monic ∧
      (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧ Polynomial.aeval b p = 0) →
        ∃ c ∈ O, δ i b = β * c := by
  classical
  let A : ValuationSubring F := O.comap (algebraMap F K')
  let _ : Algebra A K' := ((algebraMap F K').comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAO : ∀ a : A, algebraMap A K' a ∈ O := fun a => a.2
  have hFinrankEqMulLeMulOfNonnegLeft : ∀ i (a : A), δ i (algebraMap A K' a) ∈ O := fun i a =>
    hδ i _ (a : F).2 (hAO a)
  have hint : ∀ b : K', (∃ p : Polynomial F, p.Monic ∧
      (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧ Polynomial.aeval b p = 0) → IsIntegral A b := by
    rintro b ⟨p, hpmImpl, valuationInProof_92, hpb⟩
    have hl : p ∈ Polynomial.lifts (algebraMap A F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨p.coeff n, valuationInProof_92 n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hpmImpl
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, hpb]
  have hCircleMapDistinct : ∀ z : K', IsIntegral A z → z ∈ O := by
    rintro z ⟨q, hqm, hq⟩
    refine bMemO_2 O F z ⟨q.map (algebraMap A F), hqm.map _, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hAO _
    · rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
      exact hq
  have : CharZero F := ⟨fun m n h => by
    have := congrArg (algebraMap F K') h
    simpa using this⟩
  have : Algebra.IsSeparable F K' := Algebra.IsSeparable.of_integral F K'
  let integralBoundIff_3 := Field.powerBasisOfFiniteOfSeparable F K'
  have hIsAlgebraicIdentity_5 : IsAlgebraic A integralBoundIff_3.gen :=
    (IsFractionRing.isAlgebraic_iff A F K').2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨a, ha0, hya⟩ := hIsAlgebraicIdentity_5.exists_integral_multiple
  obtain ⟨y, hydef⟩ : ∃ y : K', y = a • integralBoundIff_3.gen := ⟨_, rfl⟩
  rw [← hydef] at hya
  have nonnegativeGt : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have haF : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hgen : integralBoundIff_3.gen = ((a : F)⁻¹) • y := by
    rw [hydef, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
    change integralBoundIff_3.gen = (algebraMap F K' (a : F)⁻¹ * algebraMap F K' (a : F)) * integralBoundIff_3.gen
    rw [← map_mul, inv_mul_cancel₀ haF, map_one, one_mul]
  have hadj : Algebra.adjoin F {y} = ⊤ := by
    rw [eq_top_iff, ← integralBoundIff_3.adjoin_gen_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
      hgen]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) _
  let pb := PowerBasis.ofAdjoinEqTop nonnegativeGt hadj
  have hGenEqPowerBasis : pb.gen = y := PowerBasis.ofAdjoinEqTop_gen nonnegativeGt hadj
  have hyO : y ∈ O := hCircleMapDistinct y hya
  set Δ := Algebra.discr F pb.basis with hPeriodPairIdentity_2
  have hValueNonneg_26 : Δ ≠ 0 := Algebra.discr_not_zero_of_basis F pb.basis
  have hIsIntegralEqDiscrIsIntegral : IsIntegral A Δ := Algebra.discr_isIntegral F fun i => by
    rw [pb.basis_eq_pow, hGenEqPowerBasis]
    exact hya.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 hIsIntegralEqDiscrIsIntegral
  have hAevalEqArithmetic : algebraMap F K' Δ ∈ O := by rw [← hd]; exact hAO d
  have hAlgebraMapIdentity_246 : ∀ i, δ i (algebraMap F K' Δ) ∈ O := fun i => by rw [← hd]; exact hFinrankEqMulLeMulOfNonnegLeft i d
  set P := minpoly A y
  have overInProof_24 : minpoly F y = P.map (algebraMap A F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hya
  have hPolynomialDistinct : Polynomial.aeval y (Polynomial.derivative P) ≠ 0 := by
    have hsep : (minpoly F y).Separable := Algebra.IsSeparable.isSeparable F y
    have := hsep.aeval_derivative_ne_zero (minpoly.aeval F y)
    rwa [overInProof_24, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at this
  have hPolynomialIdentity_29 : Polynomial.aeval y (Polynomial.derivative P) ∈ O :=
    polynomialMemO O y hyO hAO _
  have hAlgebraMapNeMapNeZero_10 : algebraMap F K' Δ ≠ 0 := (map_ne_zero _).2 hValueNonneg_26
  refine ⟨(Polynomial.aeval y (Polynomial.derivative P) * algebraMap F K' Δ)⁻¹,
    inv_ne_zero (mul_ne_zero hPolynomialDistinct hAlgebraMapNeMapNeZero_10), fun i b hb => ?_⟩
  have hbIImpl := hint b hb
  have hbO := hCircleMapDistinct b hbIImpl
  obtain ⟨tendstoGtAtTop, hr0, hP⟩ := polynomialIdentity_139 O (δ i) y hyO (hFinrankEqMulLeMulOfNonnegLeft i) P
  rw [minpoly.aeval, map_zero] at hP
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin F (B := pb) (by rw [hGenEqPowerBasis]; exact hya) hbIImpl
  rw [Algebra.adjoin_singleton_eq_range_aeval, hGenEqPowerBasis] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hq' : Polynomial.aeval y q = algebraMap F K' Δ * b := by
    rw [← Algebra.smul_def]
    exact hq
  obtain ⟨r, hr, hD⟩ := polynomialIdentity_139 O (δ i) y hyO (hFinrankEqMulLeMulOfNonnegLeft i) q
  rw [hq', Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hPolynomialIdentity_4 : Polynomial.aeval y (Polynomial.derivative q) ∈ O := polynomialMemO O y hyO hAO _
  refine ⟨Polynomial.aeval y (Polynomial.derivative P) * algebraMap F K' Δ * δ i b, ?_, ?_⟩
  · have hkeyImpl : Polynomial.aeval y (Polynomial.derivative P) * algebraMap F K' Δ * δ i b =
        Polynomial.aeval y (Polynomial.derivative P) * r +
          Polynomial.aeval y (Polynomial.derivative q) * (-tendstoGtAtTop) -
            Polynomial.aeval y (Polynomial.derivative P) * (b * δ i (algebraMap F K' Δ)) := by
      have hValueNonneg_54 : Polynomial.aeval y (Polynomial.derivative P) * δ i y = -tendstoGtAtTop := by
        linear_combination -hP
      linear_combination (Polynomial.aeval y (Polynomial.derivative P)) * hD +
        (Polynomial.aeval y (Polynomial.derivative q)) * hValueNonneg_54
    rw [hkeyImpl]
    exact sub_mem (add_mem (mul_mem hPolynomialIdentity_29 hr) (mul_mem hPolynomialIdentity_4 (neg_mem hr0)))
      (mul_mem hPolynomialIdentity_29 (mul_mem hbO (hAlgebraMapIdentity_246 i)))
  · field_simp
private theorem mulDistinct_23 {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [CharZero K'] (O : ValuationSubring K') (F : IntermediateField L' K')
    [FiniteDimensional F K'] {g : ℕ} (δ : Fin g → Derivation L' K' K')
    (hδ : ∀ i, ∀ f ∈ F, f ∈ O → δ i f ∈ O) :
    ∃ β : K', β ≠ 0 ∧ ∀ i, ∀ w ∈ O, ∃ c ∈ O, δ i w = β * c := by
  obtain ⟨β, hβ, hb⟩ := polynomialDistinct_10 O F δ hδ
  refine ⟨β, hβ, fun i w hw => ?_⟩
  obtain ⟨b, s, hbIImpl, hsIImpl, hLeSupRightIdentity, rfl⟩ := polynomialIdentity_111 O F w hw
  have hbO := bMemO_2 O F b hbIImpl
  have hSMemO := bMemO_2 O F s hsIImpl
  obtain ⟨c1, hc1, h1⟩ := hb i b hbIImpl
  obtain ⟨c2, hc2Impl, h2⟩ := hb i s hsIImpl
  refine ⟨s⁻¹ ^ 2 * (s * c1 - b * c2),
    mul_mem (pow_mem hLeSupRightIdentity 2) (sub_mem (mul_mem hSMemO hc1) (mul_mem hbO hc2Impl)), ?_⟩
  rw [Derivation.leibniz_div, h1, h2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem sumIdentity_327 (L' K' : Type) [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] (g : ℕ) (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (hfg : (⊤ : IntermediateField L' K').FG) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K')
    (mvPolynomialInProof_1021 : ∀ P : MvPolynomial (Fin g) L',
        MvPolynomial.aeval x P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1)
    (hunit : ∀ f ∈ IntermediateField.adjoin L' (Set.range x), f ≠ 0 → ∃ c : L', c ≠ 0 ∧
        f / algebraMap L' K' c ∈ O ∧ algebraMap L' K' c / f ∈ O) :

    ∃ β : K', β ≠ 0 ∧ ∀ w ∈ O, ∃ c : Fin g → K', (∀ j, c j ∈ O) ∧
      D L' K' w = ∑ j, (β * c j) • D L' K' (x j) := by
  classical
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have := finiteDimensionalIntermediateField_5 L' K' x hx hfg
  obtain ⟨δ, hdmemInProof, hD⟩ := derivationEqSum_10 L' K' x hx
  obtain ⟨β, hβ, hb⟩ := mulDistinct_23 O
    (IntermediateField.adjoin L' (Set.range x)) δ
    (fun i f hf hFMemO => oMembership_43 x w' O mvPolynomialInProof_1021 hunit (δ i) i (fun j => hdmemInProof i j) f hf hFMemO)
  refine ⟨β, hβ, fun w hw => ?_⟩
  choose c hc algebraMapInProof_149 using fun i => hb i w hw
  exact ⟨c, hc, by rw [hD]; simp only [algebraMapInProof_149]⟩



end Arithmetic.AbelianHeights
