import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Eval

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private lemma aevalLeOne_6 (u : Valuation F ℝ≥0) {a : F} (ha : u a ≤ 1) (f : K[X])
    (hf : ∀ k, u (algebraMap K F (f.coeff k)) ≤ 1) : u (aeval a f) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine u.map_sum_le fun k _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hf k) (pow_le_one' ha k)

private lemma aevalLtOne_4 (u : Valuation F ℝ≥0) {a : F} (ha : u a ≤ 1) (f : K[X])
    (hf : ∀ k, u (algebraMap K F (f.coeff k)) < 1) : u (aeval a f) < 1 := by
  rw [aeval_eq_sum_range]
  refine u.map_sum_lt one_ne_zero fun k _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one' ha k)).trans_lt (hf k)

end Eval

private lemma coeffLeDerivative {K : Type} [Field K] (w : Valuation K ℝ≥0)
    (hchar : ∀ n : ℕ, n ≠ 0 → w n = 1) (p : K[X]) (hp : p.Monic) (hpi : ∀ k, w (p.coeff k) ≤ 1) :
    ∃ (N : ℕ) (q h u t : K[X]), (∀ k, w (q.coeff k) ≤ 1) ∧ (∀ k, w ((derivative q).coeff k) ≤ 1) ∧
      (∀ k, w (u.coeff k) ≤ 1) ∧ (∀ k, w (t.coeff k) ≤ 1) ∧
      (∀ k, w ((q ^ (N + 1) - p * h).coeff k) < 1) ∧
      (∀ k, w ((u * q + t * derivative q - 1).coeff k) < 1) := by
  set O := w.valuationSubring
  let f : O →+* K := algebraMap O K
  let π := IsLocalRing.residue O
  have hint : ∀ (Q : O[X]) k, w ((Q.map f).coeff k) ≤ 1 := fun Q k => by
    rw [coeff_map]; exact (Q.coeff k).2
  have finsuppSingle_53 : ∀ x : O, π x = 0 → w (f x) < 1 := fun x hx => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hx
    exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.2 hx
  have hIsUnitIdentity_2 : ∀ Q : O[X], Q.map π = 0 → ∀ k, w ((Q.map f).coeff k) < 1 := fun Q hQ k => by
    rw [coeff_map]; apply finsuppSingle_53; rw [← coeff_map, hQ, coeff_zero]
  have : CharZero (IsLocalRing.ResidueField O) := charZero_of_inj_zero fun n hn => by
    by_contra h0
    have := finsuppSingle_53 (n : O) (by rw [map_natCast]; exact hn)
    rw [map_natCast, hchar n h0] at this
    exact lt_irrefl _ this
  obtain ⟨P, hMvPolynomialIdentity_39, -, hSubringGtMvPolynomial⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := f) p).2 fun k => ⟨⟨p.coeff k, hpi k⟩, rfl⟩) hp
  have hP0 : P.map π ≠ 0 := (hSubringGtMvPolynomial.map π).ne_zero
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hP0
  obtain ⟨H', hHImpl⟩ : P.map π ∣ UniqueFactorizationMonoid.radical (P.map π) ^ (n + 1) :=
    hn.trans (pow_dvd_pow _ n.le_succ)
  have hsep : (UniqueFactorizationMonoid.radical (P.map π)).Separable :=
    PerfectField.separable_iff_squarefree.2 UniqueFactorizationMonoid.squarefree_radical
  obtain ⟨u', t', hut⟩ := hsep
  have hsurj := map_surjective π (IsLocalRing.residue_surjective)
  obtain ⟨S, hS⟩ := hsurj (UniqueFactorizationMonoid.radical (P.map π))
  obtain ⟨H, hH⟩ := hsurj H'
  obtain ⟨U, hU⟩ := hsurj u'
  obtain ⟨T, hT⟩ := hsurj t'
  refine ⟨n, S.map f, H.map f, U.map f, T.map f, hint S, ?_, hint U, hint T, ?_, ?_⟩
  · rw [derivative_map]; exact hint _
  · have h0 : (S ^ (n + 1) - P * H).map π = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hS, hH, hHImpl, sub_self]
    intro k
    convert hIsUnitIdentity_2 _ h0 k using 3
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hMvPolynomialIdentity_39]
  · have h0 : (U * S + T * derivative S - 1).map π = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hS, hU, hT, Polynomial.map_one, hut, sub_self]
    intro k
    convert hIsUnitIdentity_2 _ h0 k using 3
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, derivative_map,
      Polynomial.map_one]

theorem charIsEmptyOrNonempty : ArithmeticCondition_326 := by
  intro _ hCIImpl liftInProof_38 L Ω F _ _ _ _ _ b hb z ι _ v hfin hL a ha
  have := hfin
  have := hb.char
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have hg0 : ContinuousOnPtsCondition b (v i₀) z := (hL _).2 ⟨i₀, rfl⟩
  obtain ⟨fIdentity, hiff, -⟩ := liftInProof_38 L Ω F b hb (v i₀) z hg0
  set w := (v i₀).comap (algebraMap Ω⟮z⟯ F) with hw
  have hvImpl : ∀ i (r : Ω⟮z⟯), v i (algebraMap Ω⟮z⟯ F r) = w r := fun i r =>
    (hiff (v i)).1 ((hL _).2 ⟨i, rfl⟩) r
  have hchar : ∀ n : ℕ, n ≠ 0 → w n = 1 := fun n hn => by
    rw [← map_natCast (algebraMap Ω Ω⟮z⟯), fIdentity.1, ← map_natCast (algebraMap L Ω)]
    exact hb.const _ (Nat.cast_ne_zero.2 hn)
  set p := (LinearMap.mulLeft Ω⟮z⟯ a).charpoly
  have hpa : aeval a p = 0 := Algebra.aeval_self_charpoly_lmul a
  have hpi : ∀ k, w (p.coeff k) ≤ 1 := fun k => by
    rw [← hvImpl i₀]; exact ((hCIImpl L Ω F b hb z ι v hL a ha i₀).2 k)
  obtain ⟨N, q, h, u, t, hq, hq', hu, ht, hE, hD⟩ :=
    coeffLeDerivative w hchar p (LinearMap.charpoly_monic _) hpi
  refine ⟨q, fun i => ⟨fun k => by rw [← IntermediateField.algebraMap_apply, hvImpl]; exact hq k, ?_, ?_⟩⟩
  · have h1 := aevalLtOne_4 (v i) (ha i) _ fun k => by rw [hvImpl]; exact hE k
    rw [map_sub, map_pow, map_mul, hpa, zero_mul, sub_zero, map_pow] at h1
    by_contra hc
    exact (not_lt.2 (one_le_pow₀ (not_lt.1 hc))) h1
  · have hqa : v i (aeval a q) < 1 := by
      have h1 := aevalLtOne_4 (v i) (ha i) _ fun k => by rw [hvImpl]; exact hE k
      rw [map_sub, map_pow, map_mul, hpa, zero_mul, sub_zero, map_pow] at h1
      by_contra hc
      exact (not_lt.2 (one_le_pow₀ (not_lt.1 hc))) h1
    have hD1 := aevalLtOne_4 (v i) (ha i) _ fun k => by rw [hvImpl]; exact hD k
    rw [map_sub, map_add, map_mul, map_mul, map_one] at hD1
    have huqImpl : v i (aeval a u * aeval a q) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le
        (aevalLeOne_6 (v i) (ha i) _ fun k => by rw [hvImpl]; exact hu k)).trans_lt hqa
    have hx : v i (aeval a t * aeval a (derivative q) - 1) < v i 1 := by
      rw [map_one]
      have : aeval a t * aeval a (derivative q) - 1 =
          (aeval a u * aeval a q + aeval a t * aeval a (derivative q) - 1) - aeval a u * aeval a q := by
        ring
      rw [this]
      exact lt_of_le_of_lt ((v i).map_sub _ _) (max_lt hD1 huqImpl)
    have h1 := (v i).map_eq_of_sub_lt hx
    rw [map_one, map_mul] at h1
    have ht1Impl := aevalLeOne_6 (v i) (ha i) t fun k => by rw [hvImpl]; exact ht k
    have hq1Impl := aevalLeOne_6 (v i) (ha i) (derivative q) fun k => by rw [hvImpl]; exact hq' k
    refine le_antisymm hq1Impl ?_
    calc (1 : ℝ≥0) = _ := h1.symm
      _ ≤ 1 * v i (aeval a (derivative q)) := mul_le_mul_of_nonneg_right ht1Impl zero_le
      _ = _ := one_mul _

end Arithmetic.FunctionFieldCurves.NodalReduction
