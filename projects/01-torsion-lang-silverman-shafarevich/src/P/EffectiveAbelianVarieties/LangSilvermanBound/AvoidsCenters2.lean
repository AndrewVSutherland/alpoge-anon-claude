import P.EffectiveAbelianVarieties.LangSilvermanBound.PolynomialMvPolynomial

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

open IntegralNormalizationMapIsCoprimeTheory in
theorem avoidsCenters_2 : AvoidsCenters → NumberFieldCardCondition_15 := by
  intro hC L _ ι _ G δ t H v ht hH hvImpl
  classical
  let w : ι → (Fin δ → Option (Option (Fin G))) → 𝓞 L := fun i m => ⟨v i m, ((hvImpl i).2 m).1⟩
  have hw : ∀ i m, house (algebraMap (𝓞 L) L (w i m)) ≤ Real.exp H := fun i m => ((hvImpl i).2 m).2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin G) (algebraicNumbers_15 L)) :=
    MvPolynomial.map_injective _ injectiveAlgebraicNumbers
  have hrel : ∀ i, hNeBoundedDegree (v i) = (natDegreeIdentity (w i)).map (MvPolynomial.map (algebraicNumbers_15 L)) := by
    intro i
    rw [algebraMapIdentity_11, algebraicNumbersIdentity_7]
    rfl
  set P : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => natDegreeIdentity (w i)
  have hNatDegreeLeN : ∀ i, 1 ≤ (P i).natDegree := by
    intro i
    have := (hvImpl i).1.1
    rwa [hrel i, Polynomial.natDegree_map_eq_of_injective hinj] at this
  have hNatDegreeIdentity_4 : ∀ i, (P i).natDegree ≤ δ := fun i => natDegreeBound_4 _
  have hP0 : ∀ i, P i ≠ 0 := fun i => Polynomial.ne_zero_of_natDegree_gt (hNatDegreeLeN i)
  set l : ι → MvPolynomial (Fin G) (𝓞 L) := fun i => (P i).leadingCoeff
  set Φ : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => (P i).integralNormalization
  set r : ι → MvPolynomial (Fin G) (𝓞 L) :=
    fun i => (Φ i).resultant (Polynomial.derivative (Φ i))
  have hAlgebraMapNeZero : ∀ i, l i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hP0 i)
  have hr0 : ∀ i, r i ≠ 0 := fun i =>
    integralNormalizationNeZero _ (by rw [← hrel i]; exact (hvImpl i).1)
  have hNatDegreeLeG : ∀ i, (Φ i).natDegree = (P i).natDegree :=
    fun i => Polynomial.natDegree_integralNormalization
  have hPolynomialIdentity_63 : ∀ i, (Polynomial.derivative (Φ i)).natDegree ≤ δ :=
    fun i => (Polynomial.natDegree_derivative_le _).trans (by rw [hNatDegreeLeG]; have := hNatDegreeIdentity_4 i; omega)
  set D : ℕ := Fintype.card ι * (δ + 2 * δ * (δ + δ * δ)) with hD
  set Q := ∏ i, l i * r i with hQEqAdd
  have hAevalGtElim : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hAlgebraMapNeZero i) (hr0 i)
  have hNatDegreeEqFinrank : ∀ i k, ((Φ i).coeff k).totalDegree ≤ δ + δ * δ := fun i k =>
    integralNormalizationLeAdd _ (fun k => coeffBound_19 _ k) (hNatDegreeIdentity_4 i) k
  have conjInProof_4 : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (l i * r i).totalDegree ≤ ∑ _i : ι, (δ + 2 * δ * (δ + δ * δ)) := by
          refine Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact coeffBound_19 _ _
          · refine (resultantLeAdd _ _ _ _ (δ + δ * δ) (hNatDegreeEqFinrank i)
              (polynomialLeA _ _ (hNatDegreeEqFinrank i))).trans ?_
            have h1 := hPolynomialIdentity_63 i
            have h2 : (Φ i).natDegree ≤ δ := by rw [hNatDegreeLeG]; exact hNatDegreeIdentity_4 i
            have : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by omega
            calc _ ≤ 2 * δ * (δ + δ * δ) := Nat.mul_le_mul_right _ this
              _ = _ := rfl
      _ = D := by simp [hD]
  obtain ⟨u₀, minimalPeriodInProof, hAevalEqZero_3⟩ := mvPolynomialIdentity_10 Q hAevalGtElim D conjInProof_4
  have hCardIdentity_60 : Fintype.card ι ≤ t := by omega
  have hNormLtSum : δ ≤ t := by omega
  have realInProof_49 : G ≤ t := by omega
  have eNNRealOfReal_9 : finrank ℚ L ≤ t := by omega
  set M : ℝ := (t : ℝ) + 2 with hM
  have hclosedInProof_2 : (D : ℝ) ≤ M ^ 5 := by
    have : D ≤ t * (t + 2 * t * (t + t * t)) := by
      rw [hD]
      exact Nat.mul_le_mul hCardIdentity_60 (by gcongr)
    calc (D : ℝ) ≤ ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ M ^ 5 := by
        have : 0 ≤ M ^ 5 - ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by
          rw [hM]; push_cast; ring_nf; positivity
        linarith
  have hN1 : (1 : ℝ) ≤ M ^ 5 :=
    one_le_pow₀ (by rw [hM]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hu : ∀ j, |(u₀ j : ℝ)| ≤ M ^ 5 := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (minimalPeriodInProof j).1)]
    exact (show ((u₀ j : ℤ) : ℝ) ≤ D by exact_mod_cast (minimalPeriodInProof j).2).trans hclosedInProof_2
  set B₀ : ℝ := ((G : ℝ) + 2) ^ δ * Real.exp H * (M ^ 5) ^ δ
  have hNatDegreeIntegralNormalization : 1 ≤ B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp hH)) (one_le_pow₀ hN1)
  set E : ℝ := ((δ : ℝ) + 1) * B₀ ^ δ
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hNatDegreeIntegralNormalization)
  set H' : ℝ := M ^ 6 * (1 + H) with hHImpl
  have hbound : ((2 * δ).factorial : ℝ) * E ^ (2 * δ) ≤ Real.exp H' :=
    expBound_8 t δ G hNormLtSum realInProof_49 H (M ^ 5) hH hN1 le_rfl
  have coneInProof_46 : ∀ i k, house (polynomialMvPolynomial_46 L u₀ ((P i).coeff k)) ≤ B₀ := fun i k =>
    houseLeExp_9 u₀ (w i) H (M ^ 5) hN1 hu (hw i) k
  have hHouseIdentity_2 : ∀ i k, house (polynomialMvPolynomial_46 L u₀ ((Φ i).coeff k)) ≤ B₀ ^ δ := fun i k =>
    houseLePow_3 u₀ _ B₀ hNatDegreeIntegralNormalization (coneInProof_46 i) (hNatDegreeLeN i) (hNatDegreeIdentity_4 i) k
  have hl : ∀ i, house (polynomialMvPolynomial_46 L u₀ (l i)) ≤ Real.exp H' := by
    intro i
    have hδ1 : 1 ≤ δ := (hNatDegreeLeN i).trans (hNatDegreeIdentity_4 i)
    calc house (polynomialMvPolynomial_46 L u₀ (l i)) ≤ B₀ := coneInProof_46 i _
      _ ≤ B₀ ^ δ := le_self_pow₀ hNatDegreeIntegralNormalization (by omega)
      _ ≤ E := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ E ^ (2 * δ) := le_self_pow₀ hE1 (by omega)
      _ ≤ ((2 * δ).factorial : ℝ) * E ^ (2 * δ) :=
        le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      _ ≤ _ := hbound
  have hr : ∀ i, house (polynomialMvPolynomial_46 L u₀ (r i)) ≤ Real.exp H' := by
    intro i
    have hNatDegreeIdentity_25 : (Φ i).natDegree ≤ δ := by rw [hNatDegreeLeG]; exact hNatDegreeIdentity_4 i
    have e : polynomialMvPolynomial_46 L u₀ (r i) = ((Φ i).map (polynomialMvPolynomial_46 L u₀)).resultant
        ((Polynomial.derivative (Φ i)).map (polynomialMvPolynomial_46 L u₀)) (Φ i).natDegree
        (Polynomial.derivative (Φ i)).natDegree := by
      rw [Polynomial.resultant_map_map]
    rw [e]
    refine (houseLeFactorial_4 _ _ _ _ E (by linarith) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (hHouseIdentity_2 i k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [Polynomial.coeff_map]
      refine (houseLeMul_3 u₀ _ _ (by positivity) (hHouseIdentity_2 i) hNatDegreeIdentity_25 k).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine le_trans ?_ hbound
      have hs : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by
        have := hPolynomialIdentity_63 i; omega
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hs) (pow_le_pow_right₀ hE1 hs)
        (by positivity) (by positivity)
  let y : ι ⊕ ι → L := Sum.elim (fun i => polynomialMvPolynomial_46 L u₀ (l i)) (fun i => polynomialMvPolynomial_46 L u₀ (r i))
  have hy : ∀ k, IsIntegral ℤ (y k) ∧ house (y k) ≤ Real.exp H' := by
    rintro (i | i)
    · exact ⟨RingOfIntegers.isIntegral_coe _, hl i⟩
    · exact ⟨RingOfIntegers.isIntegral_coe _, hr i⟩
  have hValuePos_6 : 0 ≤ H' := by positivity
  obtain ⟨n, hn0Impl, naturalInProof_40, hContradiction_5⟩ := (hC L (ι ⊕ ι) y).2 H' hValuePos_6 hy
  have hNeInProof : ∀ i, polynomialMvPolynomial_46 L u₀ (l i) ≠ 0 ∧ polynomialMvPolynomial_46 L u₀ (r i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (by rwa [hQEqAdd, map_prod] at hAevalEqZero_3) i (Finset.mem_univ _)
    rw [map_mul] at h
    have hInjOnEqBy_4 := IsFractionRing.injective (𝓞 L) L
    exact ⟨(map_ne_zero_iff _ hInjOnEqBy_4).mpr (left_ne_zero_of_mul h),
      (map_ne_zero_iff _ hInjOnEqBy_4).mpr (right_ne_zero_of_mul h)⟩
  refine ⟨u₀, n, hn0Impl, ?_, fun i => ?_⟩
  · refine naturalInProof_40.trans ?_
    rw [Fintype.card_sum]
    have h1 : ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) ≤ 2 * t := by
      exact_mod_cast (by omega : Fintype.card ι + Fintype.card ι ≤ 2 * t)
    have h2 : (finrank ℚ L : ℝ) ≤ t := by exact_mod_cast eNNRealOfReal_9
    have h3 : 2 * (t : ℝ) * t ≤ M ^ 3 := by
      have : 0 ≤ M ^ 3 - 2 * (t : ℝ) * t := by rw [hM]; ring_nf; positivity
      linarith
    calc ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) * (finrank ℚ L * H')
        ≤ (2 * t) * (t * H') := by gcongr
      _ = (2 * t * t) * M ^ 6 * (1 + H) := by rw [hHImpl]; ring
      _ ≤ M ^ 3 * M ^ 6 * (1 + H) := by gcongr
      _ = (t + 2) ^ 9 * (1 + H) := by rw [hM]; ring
  · rw [hrel i, Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.integralNormalization_map _ _ ((map_ne_zero_iff _ hinj).mpr (hAlgebraMapNeZero i))]
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Φ i)
      (Polynomial.derivative (Φ i)) le_rfl le_rfl (Or.inl (by rw [hNatDegreeLeG]; have := hNatDegreeLeN i; omega))
    refine ⟨(Polynomial.monic_integralNormalization (hP0 i)).map _, ?_,
      ⟨mvPolynomialAlgebraicNumbers_3 _, fun k => by rw [Polynomial.coeff_map]; exact mvPolynomialAlgebraicNumbers_3 _⟩, ?_,
      ⟨p.map (MvPolynomial.map (algebraicNumbers_15 L)), q.map (MvPolynomial.map (algebraicNumbers_15 L)),
        MvPolynomial.map (algebraicNumbers_15 L) (r i), fun k => ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact Polynomial.natDegree_map_le.trans
        (by rw [Polynomial.natDegree_integralNormalization]; exact hNatDegreeIdentity_4 i)
    · rw [mvPolynomialEqAlgebraMap_20]
      exact hContradiction_5 (Sum.inl i) (hNeInProof i).1
    · rw [Polynomial.coeff_map]; exact mvPolynomialAlgebraicNumbers_3 _
    · rw [Polynomial.coeff_map]; exact mvPolynomialAlgebraicNumbers_3 _
    · have := congrArg (Polynomial.map (MvPolynomial.map (algebraicNumbers_15 L))) e
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [Polynomial.derivative_map, ← this]
      ring
    · rw [mvPolynomialEqAlgebraMap_20]
      exact hContradiction_5 (Sum.inr i) (hNeInProof i).2

end ExplicitAbelianVarieties.RelativeFormImpl
