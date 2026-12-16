module

public import P.EffectiveFunctionFields.PrimitiveElementModels.ModelElim

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2

open MvPolynomial Arithmetic.V.EffectiveForm Fintype Arithmetic.EffectiveAlgebra MinimalPrimTheory ValuationConditionArithmetic_3

public theorem ofDigitsFin_2 : ValuationConditionArithmetic_3 := by
  intro G hG hT E s F Y κ _ x hτ hκ monicInProof_34 modelInProof_49 hF hx
  classical
  obtain ⟨⟨⟨-, toSInProof, -, -, quotInProof_4, spanInProof_20, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, errInProof_14⟩ := hT
  have hbv : (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).ofDigitsFin = cardInProof_68 E := modelElimEqCard hτ monicInProof_34 modelInProof_49 hF
  have hpvImpl : (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).aevalPrim = Y := modelElimEqY hτ monicInProof_34 modelInProof_49 hF
  have hdisc := modelElimEqResultant hτ monicInProof_34 modelInProof_49 hF
  set Res := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hms : (F.map (mvPolynomialCard_7 E)).natDegree ≤ s := Polynomial.natDegree_map_le.trans modelInProof_49.1
  have hindep : AlgebraicIndependent ℚ (cardInProof_68 E) := E.indep.comp _ (equivFin E.τ).symm.injective
  have hResNeHdisc : Res ≠ 0 := fun h => (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).aevalNeZero_3 (by rw [hdisc, h]; exact map_zero _)
  have hAevalIdentity_18 : aeval (cardInProof_68 E) (map (algebraMap ℤ ℚ) (mvPolynomialCard_7 E Res)) = aeval E.y Res := by
    rw [aeval_map_algebraMap, aevalIdentity_336]
  have hRK : aeval E.y Res ≠ 0 := by
    rw [← hAevalIdentity_18]
    intro h
    apply hResNeHdisc
    have h0 : map (algebraMap ℤ ℚ) (mvPolynomialCard_7 E Res) = 0 := hindep (by rw [h, map_zero])
    have h1 : mvPolynomialCard_7 E Res = 0 :=
      MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
    rw [← pIdentity_33 Res, h1, map_zero]
  have hg : (s + 1) ≤ G s := hG.valuationStrictBound_2 s
  have fin : ∀ {k y : ℕ}, k ≤ 39 → y ≤ G^[k] (s + 1) → y ≤ G^[40] s := fun hk hy =>
    hy.trans ((hG.powLeSize hk hg).trans (le_of_eq (Function.iterate_succ_apply G 39 s).symm))
  have wittVector_7 : 1 ≤ G^[1] (s + 1) := (show 1 ≤ (s + 1) by omega).trans (hG.bLePow 1 (s + 1))
  have h2g : 2 * (s + 1) + 1 ≤ G^[2] (s + 1) := by
    have a1 : (s + 1) + (s + 1) ≤ G^[1] (s + 1) := hG.add_memInProof (i := 0) le_rfl le_rfl
    have a2 : (s + 1) + (s + 1) + 1 ≤ G^[2] (s + 1) := hG.add_memInProof (i := 1) a1 wittVector_7
    omega
  have hg1 : G (2 * (s + 1) + 1) ≤ G^[3] (s + 1) := hG.powBoundInProof_4 h2g
  have hg2 : G (G (G (2 * (s + 1) + 1))) ≤ G^[5] (s + 1) := hG.powBoundInProof_4 (hG.powBoundInProof_4 hg1)
  have hAddIdentity_447 : (s + 1) ≤ G (2 * (s + 1) + 1) := (show (s + 1) ≤ 2 * (s + 1) + 1 by omega).trans (hG.valuationStrictBound_2 _).le
  have h8Impl : 8 * (s + 1) ^ 2 ≤ G^[3] (s + 1) := by
    have hsq : (s + 1) ^ 2 ≤ G^[2] (s + 1) := by rw [sq]; exact hG.up (hG.mulLeMax (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.mulLeMax (le_trans (by norm_num) (hG.powBoundInProof_7 (s + 1)) : 8 ≤ G^[2] (s + 1)) hsq
  have hFamIdentity_12 : E.FamImpl (s + 1) (cardInProof_68 E) :=
    ⟨hτ.trans (Nat.le_succ s), by rw [Fintype.card_fin]; exact hτ.trans (Nat.le_succ s),
      fun k => algOfSize_4 (show 1 ≤ s + 1 by omega) (algOfSize_3 E.y _)⟩
  have hxi : ∀ l, IsIntegral (subalgebraInProof_16 (cardInProof_68 E)) (x l) := fun l => by
    have h := (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).isIntegralOfDigitsFin (hx l).2.1
    rwa [hbv] at h
  obtain ⟨submoduleMatrix, uniformPointsIffValuationSubring, hN1, hSubmoduleMatrixCard, hW1Impl⟩ := polynomialEqZero_4 hG hInt quotInProof_4 E (s + 1) (card E.τ) (cardInProof_68 E) hFamIdentity_12 x
    (hκ.trans (Nat.le_succ s)) (fun l => algOfSize_4 (Nat.le_succ s) (hx l).2.2)
    (fun l => isIntegralAdjoin_23 _ (hxi l))
  have hcoord : ∀ l, ∃ c : Fin (F.map (mvPolynomialCard_7 E)).natDegree → MvPolynomial (Fin (card E.τ)) ℚ,
      aeval E.y Res * x l = ∑ j, aeval (cardInProof_68 E) (c j) * Y ^ (j : ℕ) := fun l => by
    obtain ⟨c, hc⟩ := mvPolynomialEqAeval_26 (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF) ⟨x l, (hx l).1⟩
      ((modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).isIntegralOfDigitsFin (hx l).2.1)
    rw [hbv, hpvImpl, hdisc] at hc
    exact ⟨c, by rw [← hAevalIdentity_18]; exact hc⟩
  choose c hc using hcoord
  have hYLeS : AlgOfSize (2 * s + 1) E.y Y := toRingHomAlgOfSize E.y F monicInProof_34 modelInProof_49 ((hF F).mpr dvd_rfl)
  have hAlgOfSizeIdentity_32 : ∀ j : Fin (F.map (mvPolynomialCard_7 E)).natDegree, AlgOfSize (G (2 * s + 1)) E.y (Y ^ (j : ℕ)) := fun j => by
    have hq : QuotOfSize (2 * s + 1) (fun _ : Unit => Y) (Y ^ (j : ℕ)) := by
      refine ⟨X () ^ (j : ℕ), 1, boundedDegree_8 (by have := j.2; omega) (boundedDegree_4 (boundedDegreeMvPolynomial ()) _), ?_,
        by simp, by simp⟩
      rw [← C_1]; exact boundedDegreeMvPolynomial_4 1 Nat.one_le_two_pow
    exact (toSInProof E (2 * s + 1) Unit).1 (fun _ => Y) _ (fun _ => hYLeS) hq
  have hOneLeSqrtIdentity : s + 1 ≤ G (2 * s + 1) := (show s + 1 ≤ 2 * s + 1 by omega).trans (hG.valuationStrictBound_2 _).le
  have hg1 : G (2 * s + 1) ≤ G^[3] (s + 1) := hG.powBoundInProof_4 (by omega)
  have hθ : E.FamImpl (G (2 * s + 1)) (fun j : Fin (F.map (mvPolynomialCard_7 E)).natDegree => Y ^ (j : ℕ)) :=
    ⟨by omega, by rw [Fintype.card_fin]; omega, hAlgOfSizeIdentity_32⟩
  have hy : E.FamImpl (G (2 * s + 1)) E.y :=
    ⟨by omega, by omega, fun i => algOfSize_4 (by omega) (algOfSize_3 E.y i)⟩
  have hgen : gen (cardInProof_68 E) = gen E.y := by
    show IntermediateField.adjoin ℚ (Set.range (E.y ∘ (equivFin E.τ).symm)) = _
    rw [(equivFin E.τ).symm.surjective.range_comp]
  have hmem : ∀ l, x l ∈ Submodule.span (gen E.y) (Set.range fun j : Fin (F.map (mvPolynomialCard_7 E)).natDegree => Y ^ (j : ℕ)) := fun l => by
    have hx' : x l = ∑ j, (aeval E.y Res)⁻¹ * aeval (cardInProof_68 E) (c l j) * Y ^ (j : ℕ) := by
      have h0 : x l = (aeval E.y Res)⁻¹ * (aeval E.y Res * x l) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRK, one_mul]
      rw [h0, hc l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hinImpl : (aeval E.y Res)⁻¹ * aeval (cardInProof_68 E) (c l j) ∈ gen E.y := by
      rw [← hgen, ← hAevalIdentity_18]
      exact mul_mem (inv_mem (aevalGtElim _ _)) (aevalGtElim _ _)
    exact Submodule.smul_mem _ (⟨_, hinImpl⟩ : gen E.y) (Submodule.subset_span ⟨j, rfl⟩)
  have hcoImpl := fun l => mvPolynomialEqAlgOfSize hG spanInProof_20 quotInProof_4 E (G (2 * s + 1)) _ Y (x l) hθ hy
    (algOfSize_4 (by omega) (hx l).2.2) (hmem l)
  choose a p q hxa hpq using hcoImpl
  have hden : ∀ l j, ∃ notBallCountable : ℕ, notBallCountable ≠ 0 ∧ ∃ zeroLocusGt : MvPolynomial (Fin (card E.τ)) ℤ,
      map (algebraMap ℤ ℚ) zeroLocusGt = (notBallCountable : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => nNeMvPolynomial _
  choose notBallCountable hnc zeroLocusGt hcz using hden
  have hAevalIdentity_218 : ∀ l j, aeval (cardInProof_68 E) (zeroLocusGt l j) = notBallCountable l j * aeval (cardInProof_68 E) (c l j) := fun l j => by
    rw [← aeval_map_algebraMap ℚ, hcz, map_mul, map_natCast]
  have huniq : ∀ l j, aeval E.y Res * a l j = aeval (cardInProof_68 E) (c l j) := by
    intro l
    have h := valueEqZero_188 (cardInProof_68 E) (F.map (mvPolynomialCard_7 E)) (monicInProof_34.map _) Y (evalIff_32 hF)
      (fun j => aeval E.y Res * a l j - aeval (cardInProof_68 E) (c l j))
      (fun j => C ((notBallCountable l j : ℕ) : ℤ) * (mvPolynomialCard_7 E Res * mvPolynomialCard_7 E (p l j)) - mvPolynomialCard_7 E (q l j) * zeroLocusGt l j)
      (fun j => C ((notBallCountable l j : ℕ) : ℤ) * mvPolynomialCard_7 E (q l j))
      (fun j => by
        rw [map_mul, aeval_C, aevalIdentity_336]
        exact mul_ne_zero (by simpa using hnc l j) (hpq l j).2.2.2.1)
      (fun j => by
        have e1 : aeval (cardInProof_68 E) (C ((notBallCountable l j : ℕ) : ℤ) * mvPolynomialCard_7 E (q l j)) = (notBallCountable l j : E.K) * aeval E.y (q l j) := by
          rw [map_mul, aeval_C, aevalIdentity_336]; simp
        have e2 : aeval (cardInProof_68 E) (C ((notBallCountable l j : ℕ) : ℤ) * (mvPolynomialCard_7 E Res * mvPolynomialCard_7 E (p l j)) - mvPolynomialCard_7 E (q l j) * zeroLocusGt l j) =
            (notBallCountable l j : E.K) * (aeval E.y Res * aeval E.y (p l j)) -
              aeval E.y (q l j) * ((notBallCountable l j : E.K) * aeval (cardInProof_68 E) (c l j)) := by
          rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aevalIdentity_336, aevalIdentity_336, aevalIdentity_336, hAevalIdentity_218]
          simp
        rw [e1, e2, ← (hpq l j).2.2.2.2]
        ring)
      (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hc l, show ∑ j, aeval E.y Res * a l j * Y ^ (j : ℕ) = aeval E.y Res * ∑ j, a l j * Y ^ (j : ℕ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← hxa l, sub_self])
    exact fun j => sub_eq_zero.mp (h j)
  have hrel : ∀ l j, map (algebraMap ℤ ℚ) (mvPolynomialCard_7 E (q l j)) * c l j =
      map (algebraMap ℤ ℚ) (mvPolynomialCard_7 E Res * mvPolynomialCard_7 E (p l j)) := fun l j => hindep (by
    simp only [map_mul, aeval_map_algebraMap, aevalIdentity_336, ← huniq l j, ← (hpq l j).2.2.2.2]
    ring)
  have mvPolynomialInProof_1021 : ∀ l j, ∃ mvPolynomialCard_15 : ℕ, 0 < mvPolynomialCard_15 ∧ mvPolynomialCard_15 ≤ 2 ^ G (G (G (2 * s + 1))) ∧
      ∃ d : MvPolynomial (Fin (card E.τ)) ℤ, map (algebraMap ℤ ℚ) d = (mvPolynomialCard_15 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => by
      have hConstantCoeffEqZero_2 : mvPolynomialCard_7 E (q l j) ≠ 0 := fun h => (hpq l j).2.2.2.1 (by rw [← aevalIdentity_336, h, map_zero])
      obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero hConstantCoeffEqZero_2
      obtain ⟨mvPolynomialCard_15, algebraicNumbersInr, hRes_11, d, hd⟩ := coeffEqMvPolynomial_5 _ _ (c l j) (hrel l j) hm0
      refine ⟨mvPolynomialCard_15, algebraicNumbersInr, hRes_11.trans ?_, d, hd⟩
      exact (Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_support_iff.mpr hm0)).trans
        (boundedDegreeRename _ (hpq l j).2.2.1).2
  choose SubfieldExplicitInequalities hNBound_5 resInProof_34 d hd using mvPolynomialInProof_1021
  set N2 : ℕ := ∏ t : κ × Fin (F.map (mvPolynomialCard_7 E)).natDegree, SubfieldExplicitInequalities t.1 t.2 with hN2
  have hProdPosIdentity_7 : 0 < N2 := Finset.prod_pos fun t _ => hNBound_5 t.1 t.2
  set unpairPair : κ → Fin (F.map (mvPolynomialCard_7 E)).natDegree → ℕ := fun l j => ∏ t ∈ Finset.univ.erase (l, j), SubfieldExplicitInequalities t.1 t.2
  have hN2EqUnpairPair : ∀ l j, N2 = SubfieldExplicitInequalities l j * unpairPair l j := fun l j =>
    (Finset.mul_prod_erase _ (fun t : κ × Fin (F.map (mvPolynomialCard_7 E)).natDegree => SubfieldExplicitInequalities t.1 t.2) (Finset.mem_univ (l, j))).symm
  set D : κ → Fin (F.map (mvPolynomialCard_7 E)).natDegree → MvPolynomial (Fin (card E.τ)) ℤ := fun l j => C ((submoduleMatrix * unpairPair l j : ℕ) : ℤ) * d l j with hD
  have hFinrankLeFactorial : ∀ l j, aeval (cardInProof_68 E) (d l j) = SubfieldExplicitInequalities l j * aeval (cardInProof_68 E) (c l j) := fun l j =>
    aevalIdentity_412 _ (hd l j)
  have algebraMapInProof_152 : ∀ l j, aeval E.y (mvPolynomialCard_12 E (D l j)) = ((submoduleMatrix * N2 : ℕ) : E.K) * aeval (cardInProof_68 E) (c l j) := fun l j => by
    have e1 : aeval (cardInProof_68 E) (D l j) = ((submoduleMatrix * unpairPair l j : ℕ) : E.K) * aeval (cardInProof_68 E) (d l j) := by
      simp only [hD]
      rw [map_mul, aeval_C]
      simp
    rw [aevalIdentity_335, e1, hFinrankLeFactorial, hN2EqUnpairPair l j]
    push_cast
    ring
  have hLogEqDivLeSelf : submoduleMatrix ≤ G^[9] (s + 1) := hSubmoduleMatrixCard
  have hPowIdentity_888 : ∀ l j, SubfieldExplicitInequalities l j ≤ G^[6] (s + 1) := fun l j =>
    (resInProof_34 l j).trans (hG.powLeExp (hG.powBoundInProof_4 (hG.powBoundInProof_4 hg1)))
  have hcardJ : card (κ × Fin (F.map (mvPolynomialCard_7 E)).natDegree) ≤ G^[6] (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.mulLeMax (i := 0) (show card κ ≤ s + 1 by omega) (show (F.map (mvPolynomialCard_7 E)).natDegree ≤ s + 1 by omega))
      (by norm_num)
  have hPowEqLtOfLtOfLe_6 : 0 < G^[6] (s + 1) := lt_of_lt_of_le (Nat.succ_pos s) (hG.bLePow 6 _)
  have hPowEqBy_750 : N2 ≤ G^[7] (s + 1) := by
    have h1 : N2 ≤ G^[6] (s + 1) ^ card (κ × Fin (F.map (mvPolynomialCard_7 E)).natDegree) := by
      rw [hN2]
      have := Finset.prod_le_pow_card Finset.univ (fun t : κ × Fin (F.map (mvPolynomialCard_7 E)).natDegree => SubfieldExplicitInequalities t.1 t.2) (G^[6] (s + 1))
        fun t _ => hPowIdentity_888 t.1 t.2
      simpa using this
    exact h1.trans ((Nat.pow_le_pow_right hPowEqLtOfLtOfLe_6 hcardJ).trans (hG.derivIdealSheafIterate_pow_le le_rfl le_rfl))
  have hN : submoduleMatrix * N2 ≤ G^[10] (s + 1) := hG.mulLeMax hLogEqDivLeSelf (hG.up hPowEqBy_750 (by norm_num))
  have hExpEqBy_7 : submoduleMatrix * N2 ≤ 2 ^ G^[10] (s + 1) := hN.trans Nat.lt_two_pow_self.le
  have hBoundedDegreeEqBy_8 : Bounded (8 * (s + 1) ^ 2) Res := by
    have h := (modelElim s F Y hτ monicInProof_34 modelInProof_49 hF).boundedDegree_40
    rw [hdisc] at h
    have h2 := boundedDegreeRename (equivFin E.τ).symm h
    rwa [show rename (equivFin E.τ).symm (mvPolynomialCard_7 E Res) = Res from pIdentity_33 Res] at h2
  have hDb : ∀ l j, Bounded (G^[14] (s + 1)) (mvPolynomialCard_12 E (D l j)) := fun l j => by
    have hpB : Bounded (G^[5] (s + 1)) (p l j) := boundedDegree_8 (hG.powBoundInProof_4 (hG.powBoundInProof_4 hg1)) (hpq l j).2.1
    have coeffInProof_55 : Bounded (G^[5] (s + 1)) (q l j) := boundedDegree_8 (hG.powBoundInProof_4 (hG.powBoundInProof_4 hg1)) (hpq l j).2.2.1
    have hALeB : Bounded (G^[12] (s + 1)) (C ((submoduleMatrix * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      have h1 : Bounded (G^[10] (s + 1)) (C ((submoduleMatrix * N2 : ℕ) : ℤ) : MvPolynomial E.τ ℤ) :=
        boundedDegreeMvPolynomial_4 _ (by rw [Int.natAbs_natCast]; exact hExpEqBy_7)
      have h2 := boundedDegree_3 h1 (boundedDegree_3 hBoundedDegreeEqBy_8 hpB)
      refine boundedDegree_8 ?_ h2
      have e1 : 8 * (s + 1) ^ 2 + G^[5] (s + 1) ≤ G^[11] (s + 1) :=
        hG.add_memInProof (hG.up h8Impl (by norm_num)) (hG.up le_rfl (by norm_num))
      exact hG.add_memInProof (hG.up le_rfl (by norm_num)) e1
    have hvImpl : aeval E.y (q l j) * aeval E.y (mvPolynomialCard_12 E (D l j)) =
        aeval E.y (C ((submoduleMatrix * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      rw [algebraMapInProof_152, map_mul, map_mul, aeval_C, ← huniq l j, ← (hpq l j).2.2.2.2]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      ring
    have hquot : QuotOfSize (G^[12] (s + 1)) E.y (aeval E.y (mvPolynomialCard_12 E (D l j))) :=
      ⟨_, _, hALeB, boundedDegree_8 (hG.up le_rfl (by norm_num)) coeffInProof_55, (hpq l j).2.2.2.1, hvImpl⟩
    have heightLeFinrank := (toSInProof E (G^[12] (s + 1)) E.τ).1 E.y _
      (fun i => algOfSize_4 ((show 1 ≤ s + 1 by omega).trans (hG.bLePow 12 _)) (algOfSize_3 E.y i)) hquot
    have hb := errInProof_14 E (G (G^[12] (s + 1))) (mvPolynomialCard_12 E (D l j))
      (hτ.trans ((Nat.le_succ s).trans ((hG.bLePow 12 _).trans (hG.valuationStrictBound_2 _).le))) heightLeFinrank
    rwa [← Function.iterate_succ_apply' G 12, ← Function.iterate_succ_apply' G 13] at hb
  refine ⟨submoduleMatrix * N2, fun l => ∑ j, Polynomial.C (mvPolynomialCard_12 E (D l j)) * Polynomial.X ^ (j : ℕ),
    fun l => ((uniformPointsIffValuationSubring l).scaleRoots (C (N2 : ℤ))).map (mvPolynomialCard_12 E), Nat.mul_pos hN1 hProdPosIdentity_7, fin (k := 10) (by norm_num) hN,
    hResNeHdisc, fun l => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact boundedDegree_35 (fin (k := 14) (by norm_num) le_rfl) (polynomialInProof_70 _ (hDb l)
      (hms.trans ((Nat.le_succ s).trans (hG.bLePow 14 _))))
  · have hn : ∀ k ≤ (uniformPointsIffValuationSubring l).natDegree, N2 ^ k ≤ 2 ^ G^[10] (s + 1) := fun k hk =>
      ((Nat.pow_le_pow_right hProdPosIdentity_7 (hk.trans (hW1Impl l).2.1.1)).trans
        ((Nat.pow_le_pow_left (hPowEqBy_750.trans (hG.up le_rfl (by norm_num))) _).trans
          (hG.derivIdealSheafIterate_pow_le le_rfl le_rfl))).trans Nat.lt_two_pow_self.le
    have hscImpl := scaleRootsInProof (uniformPointsIffValuationSubring l) N2 (hW1Impl l).2.1 hn
    have hle : G^[9] (s + 1) + G^[10] (s + 1) ≤ G^[40] s :=
      fin (k := 11) (by norm_num) (hG.add_memInProof (hG.up le_rfl (by norm_num)) le_rfl)
    exact boundedDegree_35 hle (renameToRingHom_2 _ hscImpl)
  · exact ((Polynomial.monic_scaleRoots_iff _).mpr (hW1Impl l).1).map _
  · simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algebraMapInProof_152]
    rw [mul_assoc, hc l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [evalIdentity_193]
    have h := Polynomial.scaleRoots_eval₂_eq_zero (aeval (cardInProof_68 E)).toRingHom (s := C (N2 : ℤ)) (hW1Impl l).2.2
    have e : ((submoduleMatrix * N2 : ℕ) : E.K) * x l = (aeval (cardInProof_68 E)).toRingHom (C (N2 : ℤ)) * ((submoduleMatrix : E.K) * x l) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show (algebraMap ℤ E.K) (N2 : ℤ) = (N2 : E.K) by simp]
      push_cast
      ring
    rw [e]
    exact h

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2
