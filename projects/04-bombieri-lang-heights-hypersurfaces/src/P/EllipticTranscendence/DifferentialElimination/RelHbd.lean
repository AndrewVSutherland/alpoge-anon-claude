import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.LamHcong
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.ModelSpecCondition
import P.EllipticTranscendence.DifferentialElimination.Submodule2
import P.EllipticTranscendence.DifferentialElimination.MvPolynomial
import P.EllipticTranscendence.DifferentialElimination.LamEqFactorial
import P.EllipticTranscendence.DifferentialElimination.NonnegativeNotForallNotGt
import P.EllipticTranscendence.DifferentialElimination.PolynomialMvPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

theorem bindMvPolynomial_4 (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (hZBound_6 : z ≤ 10) (hD1LePow : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (hPowBound_136 : T' ≤ δ ^ 673) (j2Impl w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (hc2Impl : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    EncArrTopEncData (bind₁ (mvPolynomialInProof_72 w c1) (bind₁ (mvPolynomialInProof_72 j2Impl c2) (∑ ι, v ι • monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ))))
      (AddSubmonoidIsFormCondition δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set relInProof_20 : MvPolynomialCarrier_2 := ∑ ι, v ι • monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ) with hHasSumEqHasSumSubtypeIffOfSupport
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) hD1LePow
      _ = δ ^ 674 := by rw [← pow_succ']
  have hNatDegreeIdentity_3 : relInProof_20.totalDegree ≤ δ ^ 674 := (monomialLeMul z D1 v).trans hD0
  have hCardEqGcongr : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 hZBound_6
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left hD1LePow 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have hNu : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hAddEqBy : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl hPowBound_136
        _ = δ ^ 736 := by rw [← pow_add]
    have c3Impl : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have ofNatCond : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) hPowBound_136
        _ = δ ^ 674 := by rw [← pow_succ']
    have ofNatCond_2 : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul ofNatCond (Nat.pow_le_pow_left c3Impl 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add hCardEqGcongr ofNatCond_2).trans (powBoundInProof_434 h2 (by norm_num) (by norm_num))
  set cardInProof_159 := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with cardInProof_156
  have hE : cardInProof_159 * (2 * δ ^ 1534 + cardInProof_159) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + cardInProof_159 ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this hNu).trans (powBoundInProof_434 h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul hNu this
      _ = δ ^ 16091 := by rw [← pow_add]
  have hPadicValIntIdentity_3 : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (cardInProof_159 * (2 * δ ^ 1534 + cardInProof_159)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have hPowIdentity_137 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (powBoundInProof_434 h2 (by norm_num) (by norm_num))
  have depInProof_131 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (powBoundInProof_434 h2 (by norm_num) (by norm_num))
  have hF1Impl : l1InProof_2 relInProof_20 ≤ 2 ^ δ ^ 16092 :=
    (monomialLePow z D1 v _ hPadicValIntIdentity_3).trans (transcendentalAlgebraMap h2 (xLePow_25 hCardEqGcongr) le_rfl (by norm_num) (by norm_num))
  have hMap_2 : l1InProof_2 (bind₁ (mvPolynomialInProof_72 j2Impl c2) relInProof_20) ≤ 2 ^ δ ^ 16093 :=
    (bindLeTotalDegree_3 j2Impl c2 _ hc2Impl relInProof_20).trans (transcendentalAlgebraMap h2 hF1Impl (powBoundInProof_80 h1 (xLePow_25 hPowIdentity_137) hNatDegreeIdentity_3 (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have hBindEqBy : (bind₁ (mvPolynomialInProof_72 j2Impl c2) relInProof_20).totalDegree ≤ δ ^ 674 := by
    rw [bindEqTotalDegree j2Impl c2 _ hc2Impl]; exact hNatDegreeIdentity_3
  refine ⟨?_, ?_⟩
  · rw [bindEqTotalDegree w c1 _ hc1]
    refine hBindEqBy.trans ?_
    unfold AddSubmonoidIsFormCondition; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (bindLeTotalDegree_3 w c1 _ hc1 _).trans ((transcendentalAlgebraMap h2 hMap_2 (powBoundInProof_80 h1 (xLePow_25 depInProof_131) hBindEqBy
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold AddSubmonoidIsFormCondition; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem lamInlInr_4 : NumberFieldLamCondition_6 := by
  intro F _ _ y q z δ K ξ lam mu m hK hSqrtIdentity_2 hS w hw c1 hc1 c N PpImpl α β' hc inlInr hNdImpl hNi hPv hNatDegreeLeN hSumMemRange
    hValuationEqExp hWittVectorEqEval hMvPolynomialIdentity_22 hSqrtBound_3 hPowBound_88 hPowBound_87 hbv hb0Impl hbdImpl hEvalIdentity_39
  obtain ⟨hZBound_6, hLP, hRel_5, hTypeInProof_8, hAevalNeMapZero_2⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans hSqrtIdentity_2
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨hPowBound_136, hsum, -, hD1LePow⟩ := sqrtBound δ K hδ hK1 hSqrtIdentity_2
  set b' := α * N.coeff 0 + β' * PpImpl.leadingCoeff with hb'
  have hRel : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at hb0Impl; exact lt_irrefl _ hb0Impl
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : univFilter_4 (z - 1) = ∅ := by ext i; simp [univFilter_4]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at hb0Impl; exact lt_irrefl _ hb0Impl
  set j2Impl : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have hLtDefIdentity : j2Impl < w := by rw [Fin.lt_def]; simp only [j2Impl]; omega
  have hbel : b'.vars ⊆ finitePlaceEqFinrank j2Impl := hbv.trans (by
    intro i; simp only [univFilter_4, finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j2Impl]; omega)
  obtain ⟨c2, hSubalgebraEqBy_3, -, -, hInlOneNeZero⟩ := ringHomKer_3 10 j2Impl b' hRel hbel ℚ 1 0 (Or.inl one_ne_zero)
  have hc2Impl : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (hSubalgebraEqBy_3 i).trans (by omega)
  set S2Impl : MvPolynomialCarrier_2 →+* MvPolynomialCarrier_2 := (bind₁ (mvPolynomialDvdAeval j2Impl c2) : MvPolynomialCarrier_2 →ₐ[ℤ] MvPolynomialCarrier_2).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := relInProof δ with hμ
  set k := PpImpl.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (hNatDegreeLeN k le_rfl)
  have hPW : ∀ n, (PpImpl.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (hNatDegreeLeN n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hLamLeOne : ∀ i, (lam i).totalDegree ≤ 1 := fun i => totalDegreeLeOne_2 _ (hLP.1 i).1
  have hbd' : ∀ p : MvPolynomialCarrier_2, (((bind₁ lam : MvPolynomialCarrier_2 →ₐ[ℤ] MvPolynomialCarrier_2) : MvPolynomialCarrier_2 →+* MvPolynomialCarrier_2) p).totalDegree ≤ p.totalDegree :=
    fun p => (lamBind _ _ p lam).2 hLamLeOne
  have hX1 : submoduleInProof_6 (Polynomial.X * (polynomialInProof_16 μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    submoduleInProof_366 (submoduleInProof_448 (submoduleInProof_432 (submodulePolynomial_10 2) (submoduleInProof_309 _ hbd' (submodulePolynomial_6 μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have hClosedBallMembership : submoduleInProof_6 (Polynomial.X * (polynomialInProof_16 μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    submoduleInProof_432 (submodulePolynomial_10 0) (submoduleInProof_309 _ hbd' (submodulePolynomial_9 μ (T' + μ) c))
  have hNW : submoduleInProof_6 N (δ ^ 14) 0 := fun n => by simpa using (hNi n).2.1
  have hLamIdentity_52 := submodulePolynomial_7 lam μ T' c N PpImpl α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 hMvPolynomialIdentity_22 hSqrtBound_3 hNW hPW
  have hLamIdentity_71 := submodulePolynomial_7 lam μ T' c N PpImpl α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hClosedBallMembership hMvPolynomialIdentity_22 hSqrtBound_3 hNW hPW
  have hT := maxBound δ T' hδ hPowBound_136

  have hPowEqPowSucc_11 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hPowEqBy_92 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a4Impl : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have lamInProof_112 : ∀ i, l1InProof_2 (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have idealAbsNorm_16 := lamLePow_5 δ T' c hδ hPowBound_136 hc lam lamInProof_112 N PpImpl α β' hNdImpl (fun i => (hNi i).2.2) hk hSumMemRange hPowBound_88 hPowBound_87
  have hN := powBoundInProof_668 δ hδ N hNdImpl (fun i => (hNi i).2.2)
  have hPowIdentity_137 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (powBoundInProof_434 h2 (by norm_num) (by norm_num))
  have hTotalDegreeIdentity_15 : ∀ p : MvPolynomialCarrier_2, (S2Impl p).totalDegree = p.totalDegree := fun p => natDegreeLeTotalDegree_3 j2Impl c2 _ hc2Impl p
  have hTotalDegreeIdentity_19 : ∀ p : MvPolynomialCarrier_2, l1InProof_2 (S2Impl p) ≤ l1InProof_2 p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => existsFilterExp j2Impl c2 _ hc2Impl p
  have hRel_3 : ∀ j', j2Impl < j' → ∀ H : MvPolynomialCarrier_2, TotalDegreeCondition_2 j' H → TotalDegreeCondition_2 j' (S2Impl H) :=
    fun j' h H hH => bindInProof_5 j2Impl c2 _ hc2Impl j' h H hH
  set base : Fin 10 → Polynomial MvPolynomialCarrier_2 := fun j =>
    if j = j2Impl then polynomialInProof_12 lam μ T' c N PpImpl α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial MvPolynomialCarrier_2 := fun j => (base j).map S2Impl with arithmeticAllDegreesForm
  have hcaseImpl : ∀ j : Fin 10, z - 2 ≤ j.val → j = j2Impl ∨ j = w ∨ (z ≤ j.val ∧ j ≠ j2Impl ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = j2Impl
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base j2Impl = polynomialInProof_12 lam μ T' c N PpImpl α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt hLtDefIdentity).symm]
  have hbo : ∀ j, j ≠ j2Impl → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have hFactorialDistinct_3 : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have hR0Impl : (Rel j2Impl).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (mvPolynomialDvdAeval j2Impl c2) b' := by
    show (Polynomial.map S2Impl (base j2Impl)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, lamEqFactorial, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have hi'0InProof : ∀ j : Fin 10, z - 2 ≤ j.val → TotalDegreeCondition_2 j ((Rel j).coeff 0) := by
    intro j hj
    rcases hcaseImpl j hj with h | h | ⟨iooCarrier_5, a, b⟩
    · rw [h, hR0Impl]; exact varsCMulCoeffCMul j2Impl _ hFactorialDistinct_3 _ ⟨hInlOneNeZero, by rw [natDegreeLeTotalDegree_3 j2Impl c2 _ hc2Impl]; exact hb0Impl⟩
    · rw [h]; show TotalDegreeCondition_2 w ((Polynomial.map S2Impl (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact hRel_3 w hLtDefIdentity _ inlInr
    · show TotalDegreeCondition_2 j ((Polynomial.map S2Impl (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact hRel_3 j (by rw [Fin.lt_def]; simp only [j2Impl]; omega) _ (hTypeInProof_8 j iooCarrier_5).1
  have hAb : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a4Impl : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have ackBound_2 : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have hdegImpl : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map S2Impl (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases hcaseImpl j hj with h | h | ⟨iooCarrier_5, a, b⟩
    · rw [h, hb2, hTotalDegreeIdentity_15]
      refine (hLamIdentity_52 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ hAb
    · rw [h, hbw, hTotalDegreeIdentity_15]
      refine (hNi i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have hSubBound_3 : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, l1InProof_2 ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show existsIsUnitFactorial_2 (Polynomial.map S2Impl (base j)) ≤ _
    rcases hcaseImpl j hj with h | h | ⟨iooCarrier_5, a, b⟩
    · rw [h, hb2]
      exact (bindLePow_2 j2Impl c2 _ hc2Impl _ (δ ^ 720) (submoduleInProof_366 hLamIdentity_71 hPowEqBy_92 le_rfl)).trans
        (transcendentalAlgebraMap h2 idealAbsNorm_16 (powBoundInProof_80 h1 (xLePow_25 hPowIdentity_137) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (bindLePow_2 j2Impl c2 _ hc2Impl _ (δ ^ 14) hNW).trans (xLePow_31 h1 (transcendentalAlgebraMap (e := 315) h2 hN
        (powBoundInProof_80 h1 (xLePow_25 hPowIdentity_137) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (polynomialBound_30 _).trans ((hTotalDegreeIdentity_19 (m j)).trans (xLePow_31 h1 (transcendentalAlgebraMap (e := 65) h2 (hTypeInProof_8 j iooCarrier_5).2.2
        (powBoundInProof_80 h1 (xLePow_25 hPowIdentity_137) ((hTypeInProof_8 j iooCarrier_5).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ univFilter_8 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have hupImpl : univFilter_8 (n := 10) (z - 2) = insert j2Impl (insert w (univFilter_8 z)) := by
      ext j; simp only [univFilter_8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j2Impl, Fin.ext_iff]
      omega
    have hn1 : j2Impl ∉ insert w (univFilter_8 (n := 10) z) := by
      simp only [univFilter_8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j2Impl, Fin.ext_iff]; omega
    have hn2 : w ∉ univFilter_8 (n := 10) z := by
      simp only [univFilter_8, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hupImpl, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel j2Impl).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [hR0Impl, totalDegreeIdentity_9 _ hFactorialDistinct_3, natDegreeLeTotalDegree_3 j2Impl c2 _ hc2Impl]; exact hbdImpl
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map S2Impl (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, hTotalDegreeIdentity_15]; exact (hNi 0).2.1
    have hcard : (univFilter_8 (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [univFilter_8, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          univFilter_8 (n := 10) z ⊆ univFilter_8 (n := 10) 2)).trans (by decide)
    have e3Impl : ∏ j ∈ univFilter_8 (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have iooCarrier_5 : z ≤ j.val := by simpa [univFilter_8] using hj
      have a : j ≠ j2Impl := fun h => by rw [h] at iooCarrier_5; simp only [j2Impl] at iooCarrier_5; omega
      have b : j ≠ w := fun h => by rw [h] at iooCarrier_5; omega
      show ((Polynomial.map S2Impl (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, hTotalDegreeIdentity_15]; exact (hTypeInProof_8 j iooCarrier_5).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 e3Impl)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have hcountImpl : T' * (∏ j ∈ univFilter_8 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact powStrictBound_39 δ K z _ hδ hK1 hSqrtIdentity_2 hz2 hZBound_6 hρ
  obtain ⟨v, hv0Impl, hvb, castAddInProof_2, -, -, hcong⟩ := relHcard_3 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ)) hi'0InProof hdegImpl (fun ι => monomialLeMul_2 z D1 ι)
    (fun ι => (monomialLeOne _).trans Nat.one_le_two_pow) hSubBound_3 hcountImpl

  beta_reduce at hcong
  set relInProof_20 : MvPolynomialCarrier_2 := ∑ ι, v ι • monomial (nonnegativeNotForallNotGt z D1 ι) (1 : ℤ) with hHasSumEqHasSumSubtypeIffOfSupport
  refine ⟨T', 10 * D1, by omega, rfl, hPowBound_136, bind₁ (mvPolynomialInProof_72 j2Impl c2) relInProof_20, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨dualNumber_37, hAlgebraMapNeRoot⟩ := Function.ne_iff.1 hv0Impl
    have e := bindEqH j2Impl c2 _ hc2Impl relInProof_20
    rw [h0, map_zero] at e
    have := monomialIdentity_41 z D1 hZBound_6 v dualNumber_37
    rw [← hHasSumEqHasSumSubtypeIffOfSupport, ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact hAlgebraMapNeRoot this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (mvPolynomialInclusion j2Impl c2 i).trans ?_)
    have hi' := monomialSubsetUnivFilter z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [univFilter_4, Finset.mem_filter, Finset.mem_univ, true_and, j2Impl]; omega
  · rw [bindEqTotalDegree j2Impl c2 _ hc2Impl]; exact monomialLeMul z D1 v
  · exact bindMvPolynomial_4 δ z D1 T' hδ hZBound_6 hD1LePow (by omega) hPowBound_136 j2Impl w c1 c2 hc1 hc2Impl v hvb
  · intro p hp hR
    have hCoreIdentity_3 : ∀ i, Core.numberFieldHeightOneSpectrum p (ξ i) ≤ 1 := fun i => coreLeOne p _ (hp i)
    have coreInProof_98 : ∀ i, Core.numberFieldHeightOneSpectrum p ((fun i => aeval ξ (mvPolynomialInProof_72 j2Impl c2 i)) i) ≤ 1 :=
      fun i => coreLeOne_2 p ξ hCoreIdentity_3 _
    have hxa : ∀ i, Core.numberFieldHeightOneSpectrum p (appendInProof y q i) ≤ 1 := fun i => by
      rw [← hRel_5 i]; exact coreLeOne_2 p ξ hCoreIdentity_3 _
    have ht : Core.numberFieldHeightOneSpectrum p (q 0 - y 0) ≤ 1 := by rw [← aevalEqSub_2 y q]; exact coreLeOne_2 p _ hxa _
    rw [aeval_bind₁]
    refine coreBound p _ coreInProof_98 _ ht T' relInProof_20 Rel castAddInProof_2 (univFilter_8 (z - 2)) hcong ?_
    have logHeightLeFinrank : ∀ P : Polynomial MvPolynomialCarrier_2, ((P.map S2Impl).map (ev fun i => aeval ξ (mvPolynomialInProof_72 j2Impl c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, bindIdentity_6 _ ξ (mvPolynomialDvdAeval j2Impl c2) (aevalIdentity_296 j2Impl c2 _ hc2Impl ξ)]
    intro j hj
    show Core.numberFieldHeightOneSpectrum p (((Polynomial.map S2Impl (base j)).map _).eval _) ≤ _
    rw [logHeightLeFinrank]
    have hpos : 0 ≤ Core.numberFieldHeightOneSpectrum p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [univFilter_8] using hj
    rcases hcaseImpl j hj' with h | h | ⟨iooCarrier_5, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, hEvalIdentity_39]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.numberFieldHeightOneSpectrum p (aeval ξ (m j)) ≤ _
      rw [(hAevalNeMapZero_2 j iooCarrier_5).1]; simpa using hpos

end
end IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory

namespace IsogenyEstimates.X

theorem relInProof_10 : IsogenyEstimates.X.NumberFieldLamCondition_6 := IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory.lamInlInr_4

end IsogenyEstimates.X
