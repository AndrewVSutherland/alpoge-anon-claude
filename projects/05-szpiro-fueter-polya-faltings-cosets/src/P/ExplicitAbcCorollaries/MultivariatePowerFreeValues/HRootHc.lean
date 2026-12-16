module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries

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

private lemma abcStatementLeLog (hR : NumberFieldAevalCondition) : ∃ c : ℝ, ∀ (K : Type) [Field K]
    [NumberField K] (m : ℤ) (Y : ℝ), 2 ≤ Y → |(m : ℝ)| ≤ 2 * Y → ht (m : K) ≤ c * log Y := by
  obtain ⟨c, hc⟩ := hR 1 2
  refine ⟨c, fun K _ _ m Y hY hm => hc K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m)
    (natDegree_X_sub_C m).le (fun i => ?_) (by simp)⟩
  have hOneIdentity_12 : 2 * Y ≤ Y ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans hOneIdentity_12
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    linarith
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

theorem hRootHc : CorollariesCondition_59 := by
  intro hRootInProof_12 hRootHzero_2 hRootHcoef_2 hRoot hquotInProof r A η hη
  obtain ⟨c, hc⟩ := hRoot r A
  obtain ⟨c₁, hc₁⟩ := abcStatementLeLog hRoot
  obtain ⟨c', hc'⟩ := hquotInProof r A
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, 2 * r * (3 * (|c| + |c₁|) + |c'| + 1) / η ≤ j₁ :=
    exists_nat_ge _
  refine ⟨r * j₁, fun J => ?_⟩
  choose C hC using fun s => hRootHcoef_2 s J
  refine ⟨max (max 2 (exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s| + 1)))
    ((J + 1 : ℝ) ^ (2 / η)), fun Y hY f u v D m rEqZero hfr hcoefImpl hrootsInProof_8 hm hvalImpl => ?_⟩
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
  have hOneIdentity_12 : 2 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hPowEqPowPos : 0 < Y := by linarith
  have hL : 3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s| + 1 ≤ log Y := by
    rw [Real.le_log_iff_exp_le hPowEqPowPos]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hL0Impl : 0 < log Y := log_pos (by linarith)
  have hPJ : (J : ℝ) < Y ^ (η / 2) := by
    have h1 : ((J + 1 : ℝ) ^ (2 / η)) ^ (η / 2) ≤ Y ^ (η / 2) :=
      Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hY) (by positivity)
    rw [← Real.rpow_mul (by positivity), show 2 / η * (η / 2) = 1 by field_simp,
      Real.rpow_one] at h1
    linarith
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
    exact (algebraMap ℤ (K)).injective_int (h0.trans (map_zero _).symm)
  have hIEqIdeal : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 (K))), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 (K)) ∈ w.asIdeal ∧
        w.valuation (K) (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, hpD, hp2, -, -, -, hw⟩ := hrestImpl i (hIS hi)
    rw [hCircleIntegrableEqCongrCodiscrete i hi] at hw
    obtain ⟨w, hAevalEqPow, hwv⟩ := hw (K) α hGenIdentityEqHc
    refine ⟨p, w, hp, hpP.le, hAevalEqPow, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact hRootInProof_12 (K) α f u v D (m + i) p hp hAlgebraMapSmulIdentity hrootsInProof_8 hpD hp2 w hAevalEqPow hwv
  have helimInProof_3 := hC (finrank ℚ (K)) (K) rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi hIEqIdeal
  have hHcoefIdentity := hc (K) α f Y hOneIdentity_12 rEqZero hfr hcoefImpl hAlgebraMapSmulIdentity
  have hByIdentity_58 := hc₁ (K) m Y hOneIdentity_12 hm
  have hdisc := hc' (K) α f Y hOneIdentity_12 rEqZero hfr hcoefImpl hAlgebraMapSmulIdentity htop
  have hMaxIdentity_10 := subLeLog α (m : K)
  have hCs : C (finrank ℚ (K)) ≤ ∑ s ∈ range (r + 1), |C s| :=
    (le_abs_self _).trans (single_le_sum (fun s _ => abs_nonneg (C s))
      (mem_range.mpr (by omega)))
  rw [hLogLeS] at helimInProof_3
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have algebraicNumbersInr : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hgIImpl
  set s : ℝ := ((finrank ℚ (K) : ℕ) : ℝ) with hsdef
  have hs0 : 1 ≤ s := by rw [hsdef]; exact_mod_cast hs1
  have hSMemR : s ≤ r := by rw [hsdef]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans hSMemR
  set L := log Y with hLdef
  have hTendstoIdentity_3 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hCm : 0 ≤ ∑ s ∈ range (r + 1), |C s| := sum_nonneg (fun s _ => abs_nonneg (C s))
  have hLogIdentity_3 : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr (K) : ℝ)|
  set M : ℝ := 3 * log 2 + 3 * (|c| + |c₁|) * L + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s|
    with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + C (finrank ℚ (K))) +
      D' := by
    have h := helimInProof_3
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + C (finrank ℚ (K))) * s =
        s * (3 * ht' + J * log (2 * J) + C (finrank ℚ (K))) + D' := by
      field_simp
      ring
    linarith
  have hca : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0Impl.le
  have hMulEqMulLeMulOfNonnegRight_26 : c₁ * L ≤ |c₁| * L := mul_le_mul_of_nonneg_right (le_abs_self c₁) hL0Impl.le
  have hCoeffDistinct : c' * L ≤ |c'| * L := mul_le_mul_of_nonneg_right (le_abs_self c') hL0Impl.le
  have h2 : 3 * ht' + J * log (2 * J) + C (finrank ℚ (K)) ≤ M := by
    rw [hM]; nlinarith
  have hM0Impl : 0 ≤ M := by
    rw [hM]; have := abs_nonneg c; have := abs_nonneg c₁; positivity
  have h3 : s * (3 * ht' + J * log (2 * J) + C (finrank ℚ (K))) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right hSMemR hM0Impl)
  have h4 : D' ≤ r * (|c'| * L) := by
    have : |c'| * L ≤ r * (|c'| * L) :=
      le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) hL0Impl.le) hR1
    linarith
  have hj : (r : ℝ) * (3 * (|c| + |c₁|) + |c'| + 1) ≤ j₁ * (η / 2) := by
    rw [div_le_iff₀ hη] at hj₁; linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right algebraicNumbersInr (by positivity)
  have h6Impl : (r : ℝ) * (3 * (|c| + |c₁|) + |c'| + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj hL0Impl.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s| + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hLBound_2 : 0 ≤ η / 2 * L := by positivity
  rw [hM] at h3
  nlinarith

end Corollaries
