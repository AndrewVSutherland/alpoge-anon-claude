module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement UniqueFactorizationMonoid

private lemma multisetLeProd (s : Multiset ℚ[X]) (h : ∀ q ∈ s, Irreducible q) :
    Multiset.card s ≤ s.prod.natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have hprodImpl : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs 0 h0).ne_zero rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha.ne_zero hprodImpl]
    have h1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have h2 := ih hs
    omega

private lemma normalizedFactorsLeNatDegree (f : ℚ[X]) (hf : f ≠ 0) :
    #(normalizedFactors f).toFinset ≤ f.natDegree := by
  have h1 := Multiset.toFinset_card_le (normalizedFactors f)
  have h2 := multisetLeProd (normalizedFactors f)
    (fun q hq => irreducible_of_normalized_factor q hq)
  have h3 : (normalizedFactors f).prod.natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))
  omega

private lemma gMemNormalizedFactors {f g : ℚ[X]} (hf : f ≠ 0) (hg : g.Monic)
    (hirr : Irreducible g) (hdvd : g ∣ f) : g ∈ (normalizedFactors f).toFinset := by
  classical
  obtain ⟨q, hq, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  have hqm : q.Monic := by
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  rw [eq_of_monic_of_associated hg hqm hassoc]
  exact Multiset.mem_toFinset.mpr hq

private lemma subLeLog {K : Type} [Field K] [NumberField K] (x y : K) :
    ht (x - y) ≤ log 2 + ht x + ht y := by
  unfold ht
  have h := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank K] at h
  have hs : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  linarith


private lemma abcStatementLeLog (hR : NumberFieldNatDegreeCondition_4) (K : Type) [Field K] [NumberField K]
    (m : ℤ) (Y : ℝ) (hY : 2 ≤ Y) (hm : |(m : ℝ)| ≤ 2 * Y) :
    ht (m : K) ≤ (corollariesUpdateCondition_29 1 2 : ℝ) * log Y := by
  refine hR 1 2 K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m) (natDegree_X_sub_C m).le
    (fun i => ?_) (by simp)
  have hOneIdentity_12 : 2 * Y ≤ Y ^ 2 := by nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans hOneIdentity_12
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    nlinarith
  · rw [coeff_sub, coeff_C_of_ne_zero (by omega), coeff_X_of_ne_one (by omega)]
    simp only [sub_zero, Int.cast_zero, abs_zero]
    positivity

private lemma aevalEqIntermediateField_2 (g : ℚ[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      aeval α g = 0 ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible g) := ⟨hg⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_,
    IntermediateField.adjoin_root_eq_top g⟩
  exact (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self


private lemma logBound_655 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) (Y : ℝ)
    (hY : (rangeInProof_30 C r a J : ℝ) ≤ Y) :
    2 ≤ Y ∧
      3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ) + 1 ≤ log Y ∧
      (J : ℝ) < Y ^ (1 / ((a : ℝ) + 1) / 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 + 2 * J * J + ∑ s ∈ range (r + 1), corollariesUpdateCondition_14 C s J :=
    ⟨_, rfl⟩
  have hT : (rangeInProof_30 C r a J : ℝ) = (3 : ℝ) ^ N + ((J : ℝ) + 1) ^ (2 * (a + 1)) := by
    rw [hN, rangeInProof_30]; push_cast; ring
  rw [hT] at hY
  have hPowEqExp : (3 : ℝ) ≤ 3 ^ N := le_self_pow₀ (by norm_num) (by omega)
  have hJpow : 0 ≤ ((J : ℝ) + 1) ^ (2 * (a + 1)) := by positivity
  have hLamIdentity_3 : (3 : ℝ) ^ N ≤ Y := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hPowEqPowPos : 0 < Y := by linarith
    rw [Real.le_log_iff_exp_le  hPowEqPowPos]
    have hy : 3 * log 2 + J *   log (2 * J) + ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ) + 1 ≤
        (N : ℝ) := by
      have hl2Impl : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hJlImpl : (J : ℝ) * log (2 * J) ≤ 2 * J * J := by
        rcases Nat.eq_zero_or_pos J with h | h
        · simp [h]
        · have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast h
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * J)
          nlinarith
      rw [hN]; push_cast; linarith
    calc exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ) + 1)
        ≤ exp N := exp_le_exp.mpr hy
      _ = exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ N := pow_le_pow_left₀ (exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) N
      _ ≤ Y := hLamIdentity_3
  · have hJY : ((J : ℝ) + 1) ^ (2 * (a + 1)) ≤ Y := by
      have : (0 : ℝ) ≤ 3 ^ N := by positivity
      linarith
    have h1 : (((J : ℝ) + 1) ^ (2 * (a + 1))) ^ (1 / ((a : ℝ) + 1) / 2) ≤
        Y ^ (1 / ((a : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (by positivity) hJY (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have he : ((2 * (a + 1) : ℕ) : ℝ) * (1 / ((a : ℝ) + 1) / 2) = 1 := by
      push_cast; field_simp
    rw [he, Real.rpow_one] at h1
    linarith

theorem hRootHcoef : CorollariesUpdateConditionCondition_11 := by
  intro C hRootInProof_12 hRootHzero_2 hRootHcoef_2 hRoot hquotInProof r A a J Y hY f u v D m rEqZero hfr hcoefImpl hrootsInProof_8 hm hvalImpl
  obtain ⟨hOneIdentity_12, hL, hPJ⟩ := logBound_655 C r a J Y hY
  obtain ⟨η, antidiagonalTupleInProof_5⟩ : ∃ η : ℝ, η = 1 / ((a : ℝ) + 1) := ⟨_, rfl⟩
  rw [← antidiagonalTupleInProof_5] at hPJ ⊢
  have hη : 0 < η := by rw [antidiagonalTupleInProof_5]; positivity
  obtain ⟨c, hCEqAdd⟩ : ∃ c : ℝ, c = corollariesUpdateCondition_29 r A := ⟨_, rfl⟩
  obtain ⟨c₁, totientInProof⟩ : ∃ c : ℝ, c = corollariesUpdateCondition_29 1 2 := ⟨_, rfl⟩
  obtain ⟨c', algebraMapInProof_190⟩ : ∃ c : ℝ, c = corollariesUpdateCondition_27 r A := ⟨_, rfl⟩
  have hc := hRoot r A
  have hc₁ := abcStatementLeLog hRoot
  have hc' := hquotInProof r A
  rw [← hCEqAdd] at hc
  rw [← totientInProof] at hc₁
  rw [← algebraMapInProof_190] at hc'
  have hc0 : 0 ≤ c := by rw [hCEqAdd]; positivity
  have hValueNonneg_66 : 0 ≤ c₁ := by rw [totientInProof]; positivity
  have hValueNonneg_36 : 0 ≤ c' := by rw [algebraMapInProof_190]; positivity
  obtain ⟨j₁, hNormalizedFactors⟩ : ∃ j : ℕ, j = 2 * r * (a + 1) *
      (3 * (corollariesUpdateCondition_29 r A + corollariesUpdateCondition_29 1 2) + corollariesUpdateCondition_27 r A + 1) := ⟨_, rfl⟩
  have hexc : corollariesUpdateCondition_22 r A a = r * j₁ := by rw [hNormalizedFactors]; rfl
  have hj : (r : ℝ) * (3 * (c + c₁) + c' + 1) ≤ j₁ * (η / 2) := by
    apply le_of_eq
    rw [hNormalizedFactors, antidiagonalTupleInProof_5, hCEqAdd, totientInProof, algebraMapInProof_190]
    push_cast
    field_simp
  rw [hexc]
  suffices key : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ range J ∧ ∃ p : ℕ, p.Prime ∧ Y ^ (η / 2) < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ))) → #S ≤ r * j₁ by
    have aux : ∀ S : Finset ℤ, (∀ i ∈ S, (∃ n < J, (n : ℤ) = i) ∧ ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)) →
        #S ≤ r * j₁ := by
      intro S hS
      classical
      have hinj : Set.InjOn Int.toNat S := by
        intro a ha b hb hab
        obtain ⟨⟨k, -, rfl⟩, -⟩ := hS a ha
        obtain ⟨⟨l, -, rfl⟩, -⟩ := hS b hb
        simp only [Int.toNat_natCast] at hab
        rw [hab]
      rw [← card_image_of_injOn hinj]
      apply key
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      obtain ⟨⟨k, hk, rfl⟩, hq⟩ := hS i hi
      simp only [Int.toNat_natCast]
      exact ⟨mem_range.mpr hk, hq⟩
    exact aux _ (fun i hi => by
      simp only [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hi
      exact ⟨by simpa using h1, h2⟩)
  intro S hS
  by_contra! hlt
  have hPowEqPowPos : 0 < Y := by linarith
  have hL0Impl : 0 < log Y := log_pos (by linarith)
  have hLogLeS : log (Y ^ (η / 2)) = η / 2 * log Y := Real.log_rpow hPowEqPowPos _
  have hPreEqConstantCoeff : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr rEqZero
  have hdegImpl : (f.map (Int.castRingHom ℚ)).natDegree ≤ r := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact hfr
  have hG := (normalizedFactorsLeNatDegree _ hPreEqConstantCoeff).trans hdegImpl
  have hchoice : ∀ i ∈ S,
      ∃ g ∈ (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset, ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ)) ∧
        g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
          ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧
            w.valuation K (α - ((m + (i : ℤ) : ℤ) : K)) < 1 := by
    intro i hi
    obtain ⟨hIMemRange, p, hp, hpP, hpD, hp2⟩ := hS i hi
    have hplImpl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => hpD (dvd_mul_of_dvd_right h D)
    have hp1 : (p : ℤ) ∣ f.eval (m + i) := dvd_trans (dvd_pow_self _ two_ne_zero) hp2
    obtain ⟨g, hgm, hgi, hgd, hEvalEqZero⟩ :=
      hRootHzero_2 f (m + i) p hp hplImpl hp1 (hvalImpl i (mem_range.mp hIMemRange))
    exact ⟨g, gMemNormalizedFactors hPreEqConstantCoeff hgm hgi hgd, p, hp, hpP, hpD, hp2, hgm,
      hgi, hgd, hEvalEqZero⟩
  choose! subInProof_11 hDerivativeIdentity_2 hrestImpl using hchoice
  obtain ⟨g, I, hIS, hCircleIntegrableEqCongrCodiscrete, hgIImpl⟩ : ∃ g : ℚ[X], ∃ I ⊆ S, (∀ i ∈ I, subInProof_11 i = g) ∧ j₁ < #I := by
    classical
    obtain ⟨g, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hDerivativeIdentity_2
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hG) hlt)
    exact ⟨g, _, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, h⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hgIImpl)
  obtain ⟨-, -, -, -, -, -, hHrest_3, hHrest_2, -⟩ := hrestImpl i₀ (hIS hi₀)
  rw [hCircleIntegrableEqCongrCodiscrete i₀ hi₀] at hHrest_3 hHrest_2
  obtain ⟨K, _, _, α, hGenIdentityEqHc, htop⟩ := aevalEqIntermediateField_2 g hHrest_3
  have hAlgebraMapSmulIdentity : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := hHrest_2
    have h : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hq, map_mul, hGenIdentityEqHc, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h
  have hsr : finrank ℚ K ≤ r := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have h1 : finrank ℚ K = (minpoly ℚ α).natDegree := by
      rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
    rw [h1]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ α hGenIdentityEqHc) hHrest_3.ne_zero).trans
      ((natDegree_le_of_dvd hHrest_2 hPreEqConstantCoeff).trans hdegImpl)
  have hs1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hxi : ∀ i < J, α - (m : K) ≠ (i : K) := by
    intro i hi hx
    apply hvalImpl i hi
    have hIsIntegralIdentity_6 : α = ((m + i : ℤ) : K) := by push_cast; rw [← hx]; ring
    have h0 := hAlgebraMapSmulIdentity
    rw [hIsIntegralIdentity_6, aeval_def, eval₂_eq_eval_map, eval_intCast_map] at h0
    exact (algebraMap ℤ K).injective_int (h0.trans (map_zero _).symm)
  have hIEqIdeal : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧
        w.valuation K (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, hpD, hp2, -, -, -, hw⟩ := hrestImpl i (hIS hi)
    rw [hCircleIntegrableEqCongrCodiscrete i hi] at hw
    obtain ⟨w, hAevalEqPow, hwv⟩ := hw K α hGenIdentityEqHc
    refine ⟨p, w, hp, hpP.le, hAevalEqPow, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact hRootInProof_12 K α f u v D (m + i) p hp hAlgebraMapSmulIdentity hrootsInProof_8 hpD hp2 w hAevalEqPow hwv
  have helimInProof_3 := hRootHcoef_2 (finrank ℚ K) J K rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi hIEqIdeal
  have hHcoefIdentity := hc K α f Y hOneIdentity_12 rEqZero hfr hcoefImpl hAlgebraMapSmulIdentity
  have hByIdentity_58 := hc₁ K m Y hOneIdentity_12 hm
  have hdisc := hc' K α f Y hOneIdentity_12 rEqZero hfr hcoefImpl hAlgebraMapSmulIdentity htop
  have hMaxIdentity_10 := subLeLog α (m : K)
  have hCs : (corollariesUpdateCondition_14 C (finrank ℚ K) J : ℝ) ≤
      ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ) :=
    single_le_sum (f := fun s => (corollariesUpdateCondition_14 C s J : ℝ)) (fun s _ => Nat.cast_nonneg _)
      (mem_range.mpr (by omega))
  rw [hLogLeS] at helimInProof_3
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have algebraicNumbersInr : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hgIImpl
  set s : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hsdef
  have hs0 : 1 ≤ s := by rw [hsdef]; exact_mod_cast hs1
  have hSMemR : s ≤ r := by rw [hsdef]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans hSMemR
  set L := log Y with hLdef
  have hTendstoIdentity_3 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hCm : 0 ≤ ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ) :=
    sum_nonneg (fun s _ => Nat.cast_nonneg _)
  have hLogIdentity_3 : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr K : ℝ)|
  set CK : ℝ := (corollariesUpdateCondition_14 C (finrank ℚ K) J : ℝ) with hCK
  set M : ℝ := 3 * log 2 + 3 * (c + c₁) * L + J * log (2 * J) +
    ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ) with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + CK) + D' := by
    have h := helimInProof_3
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + CK) * s =
        s * (3 * ht' + J * log (2 * J) + CK) + D' := by
      field_simp
      ring
    linarith
  have h2 : 3 * ht' + J * log (2 * J) + CK ≤ M := by
    rw [hM]; nlinarith
  have hM0Impl : 0 ≤ M := by
    rw [hM]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (c + c₁)) hL0Impl.le
    linarith
  have h3 : s * (3 * ht' + J * log (2 * J) + CK) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right hSMemR hM0Impl)
  have h4 : D' ≤ r * (c' * L) := by
    have : c' * L ≤ r * (c' * L) :=
      le_mul_of_one_le_left (mul_nonneg hValueNonneg_36 hL0Impl.le) hR1
    linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right algebraicNumbersInr (by positivity)
  have h6Impl : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj hL0Impl.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ) + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hLBound_2 : 0 ≤ η / 2 * L := by positivity
  have hrM : (r : ℝ) * M = r * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (corollariesUpdateCondition_14 C s J : ℝ)) + r * (3 * (c + c₁)) * L := by
    rw [hM]; ring
  have h8Impl : N * (η / 2 * L) ≤ r * (3 * (c + c₁) + c' + 1) * L - r := by
    have h9Impl : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L =
        r * (3 * (c + c₁)) * L + r * (c' * L) + r * L := by ring
    linarith
  have h10Impl : (j₁ + 1) * (η / 2 * L) = j₁ * (η / 2) * L + η / 2 * L := by ring
  linarith

end Corollaries.PowerFreeValues
