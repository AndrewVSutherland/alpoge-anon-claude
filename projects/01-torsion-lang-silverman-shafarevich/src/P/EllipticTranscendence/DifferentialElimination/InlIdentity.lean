import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.CardEqT

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.IsRelPrimeZeroRightOfPredSubsetOfTheory

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

abbrev MvPolynomialCarrier_3 : Type := MvPolynomial (Fin 10) ℚ

abbrev idealSpan_2 : MvPolynomialCarrier_2 →+* MvPolynomialCarrier_3 := map (Int.castRingHom ℚ)

theorem injectiveCastRingHom_4 : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem injectiveIdealSpan : Function.Injective idealSpan_2 := map_injective _ injectiveCastRingHom_4

theorem idealSpanEqTotalDegree (p : MvPolynomialCarrier_2) : (idealSpan_2 p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ injectiveCastRingHom_4]

theorem idealSpanEqVars (p : MvPolynomialCarrier_2) : (idealSpan_2 p).vars = p.vars := vars_map_of_injective _ injectiveCastRingHom_4

theorem idealSpan_43 {w : Fin 10} {N : MvPolynomialCarrier_2} (h : TotalDegreeCondition_2 w N) : TotalDegreeCondition_2 w (idealSpan_2 N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [idealSpanEqVars]; exact h.1.1
  · rw [idealSpanEqTotalDegree, coeff_map]; exact fun h' => h.1.2 (injectiveCastRingHom_4 (by simpa using h'))
  · rw [idealSpanEqTotalDegree]; exact h.2

theorem totalDegreeBound_47 (p q : MvPolynomialCarrier_3) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem isUnitInProof_7 (w : Fin 10) (N R d : MvPolynomialCarrier_3) (hN : TotalDegreeCondition_2 w N) (hR : R ≠ 0)
    (hValueEqZero_16 : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have inlInr : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact inlInr he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact inlInr he
  have rEqZero : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have hDegreeLeMul : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (hValueEqZero_16 m hm).le)
  have hDistBound_9 : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd rEqZero] at hDegreeLeMul; omega
  have complexInProof_7 : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have hdegImpl := totalDegree_mul_of_isDomain hd he0
  rw [← he] at hdegImpl
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, hDistBound_9, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have hd0Impl : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hd0Impl
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hd0Impl; exact hd hd0Impl
  rw [hd0Impl]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem isRelPrimeIdealSpan (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (inlInr_2 b0Impl : MvPolynomialCarrier_2) (hN : TotalDegreeCondition_2 w inlInr_2)
    (hc : VarsUnivFilterCondition z inlInr_2 b0Impl) : IsRelPrime (idealSpan_2 inlInr_2) (idealSpan_2 b0Impl) := by
  obtain ⟨A, B, -, -, hNeInProof, hvImpl⟩ := hc
  intro d h1 h2
  refine isUnitInProof_7 w (idealSpan_2 inlInr_2) (idealSpan_2 (A * inlInr_2 + B * b0Impl)) d (idealSpan_43 hN) ?_ ?_ h1 ?_
  · exact fun h => hNeInProof (injectiveIdealSpan (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ injectiveCastRingHom_4] at hm
    by_contra hmw
    have hw : w ∈ (A * inlInr_2 + B * b0Impl).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := hvImpl hw
    simp [univFilter_4] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def maxLeRange (w : Fin 10) : MvPolynomialCarrier_3 →ₐ[ℚ] MvPolynomialCarrier_3 := bind₁ (fun i => if i ≤ w then (X i : MvPolynomialCarrier_3) else 0)

theorem pIdentity_61 (w : Fin 10) (p : MvPolynomialCarrier_3) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : maxLeRange w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (maxLeRange w).toRingHom) (f₂ := RingHom.id MvPolynomialCarrier_3)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [maxLeRange]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [maxLeRange, this]

theorem supportedMembership_8 (w : Fin 10) (p : MvPolynomialCarrier_3) : maxLeRange w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : MvPolynomialCarrier_3) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with hValuationLeOne_2
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact hValuationLeOne_2
  · simp at hj

theorem ofPredSubsetOfPredLeOfLtSubset (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem pNeSupported (relInProof_21 : RelPolynomialCondition) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (inlInr_2 b0Impl : MvPolynomialCarrier_2) (hN : TotalDegreeCondition_2 w inlInr_2)
    (hNdImpl : inlInr_2.totalDegree ≤ δ ^ 14) (hbs : idealSpan_2 b0Impl ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (hbdImpl : b0Impl.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (idealSpan_2 inlInr_2) (idealSpan_2 b0Impl)) :
    ∃ α β P : MvPolynomialCarrier_3, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * idealSpan_2 inlInr_2 + β * idealSpan_2 b0Impl := by
  classical
  obtain ⟨hNlt, hNpos⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, inlInr_2.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ hNpos
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have ha1Impl : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hIsLtIdentity_4 : w.val ≤ 9 := by have := w.isLt; omega
  have hNsImpl : idealSpan_2 inlInr_2 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, idealSpanEqVars]; intro i hi
    have := hNlt.1 (Finset.mem_coe.mp hi); simpa [finitePlaceEqFinrank] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have hInjectiveEqEquivFin_2 : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → MvPolynomialCarrier_3 := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have hMdImpl : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → MvPolynomialCarrier_3 := fun ι => M ι.2 * idealSpan_2 b0Impl ^ (ι.1 : ℕ)
  have hIcoIdentity_3 : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := hMdImpl ι.2
    have h2 : (idealSpan_2 b0Impl ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [idealSpanEqTotalDegree]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) hbdImpl).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial MvPolynomialCarrier_3 := fun j => Polynomial.C (if j = w then idealSpan_2 inlInr_2 else X j)
  have hi'0InProof : ∀ j : Fin 10, w.val ≤ j.val → TotalDegreeCondition_2 j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with hValuationLeOne_2
    · subst hValuationLeOne_2; exact idealSpan_43 ⟨hNlt, hNpos⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [finitePlaceEqFinrank]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have hDegreeOfIdentity : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ univFilter_8 (n := 10) w.val := by simp [univFilter_8]
  have hprodImpl : ∏ j ∈ univFilter_8 (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, idealSpanEqTotalDegree, hD]
    · intro j _ hValuationLeOne_2; simp [Rel, hValuationLeOne_2, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have hcountImpl : 1 * (∏ j ∈ univFilter_8 (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [hprodImpl, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hIsLtIdentity_4)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, hv0Impl, A, -, hA⟩ := relInProof_21 10 w.val 1 0 (11 * a) Rel I Ψ hi'0InProof hDegreeOfIdentity hIcoIdentity_3 hcountImpl
  have hA0Impl := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at hA0Impl
  have hSMembership_2 : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (ofPredSubsetOfPredLeOfLtSubset w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = maxLeRange w ((A w).coeff 0) * idealSpan_2 inlInr_2 := by
    have h1 := congrArg (maxLeRange w) (sub_eq_zero.mp hA0Impl)
    rw [pIdentity_61 w _ hSMembership_2, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [pIdentity_61 w _ hNsImpl]
    · intro j hj hValuationLeOne_2
      have hj' : ¬ j ≤ w := by
        intro hle; apply hValuationLeOne_2; simp [univFilter_8] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [hValuationLeOne_2, maxLeRange, hj']
    · intro h; exact absurd hwu h
  let addSubmonoidInProof : Polynomial MvPolynomialCarrier_3 := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have hAddSubmonoidEqSum : addSubmonoidInProof.eval (idealSpan_2 b0Impl) = ∑ ι, v ι • Ψ ι := by
    simp only [addSubmonoidInProof, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have hAddSubmonoidEqSum_2 : ∀ j, addSubmonoidInProof.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [addSubmonoidInProof, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hAddSubmonoidEqBy_3 : ∀ j, addSubmonoidInProof.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [hAddSubmonoidEqSum_2]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have hAddSubmonoidEqBy : ∀ j, (addSubmonoidInProof.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [hAddSubmonoidEqSum_2]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (hMdImpl _)
    · simp
  have hAddSubmonoidDistinct : addSubmonoidInProof ≠ 0 := by
    obtain ⟨dualNumber_37, hAlgebraMapNeRoot⟩ := Function.ne_iff.mp hv0Impl
    intro hP
    have h1 : (addSubmonoidInProof.coeff (dualNumber_37.1 : ℕ)).coeff (e dualNumber_37.2) = v dualNumber_37 := by
      rw [hAddSubmonoidEqSum_2, coeff_sum, Finset.sum_eq_single dualNumber_37]
      · simp [M, coeff_monomial]
      · intro ι _ hNeInProof
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro he2Impl; exact hNeInProof (Prod.ext (Fin.ext h) (hInjectiveEqEquivFin_2 he2Impl))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact hAlgebraMapNeRoot h1.symm
  obtain ⟨Q, hQ, hQLeX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd addSubmonoidInProof hAddSubmonoidDistinct 0
  simp only [map_zero, sub_zero] at hQ hQLeX
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 addSubmonoidInProof = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have hQc : ∀ j, Q.coeff j = addSubmonoidInProof.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => hQLeX (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [hQc]; exact hAddSubmonoidEqBy_3 _
  have hNatDegreeLeN : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [hQc]; exact hAddSubmonoidEqBy _
  have hYE : Q.eval (idealSpan_2 b0Impl) = Q.divX.eval (idealSpan_2 b0Impl) * idealSpan_2 b0Impl + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (idealSpan_2 b0Impl)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have hSYImpl : (∑ ι, v ι • Ψ ι) = idealSpan_2 b0Impl ^ r * Q.eval (idealSpan_2 b0Impl) := by
    rw [← hAddSubmonoidEqSum, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hIdealSpanDistinct : idealSpan_2 inlInr_2 ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [idealSpanEqTotalDegree, totalDegree_zero] at this; omega
  have hIdealSpanDistinct_2 : idealSpan_2 b0Impl ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain hIdealSpanDistinct hu0
    rw [hu', totalDegree_one, idealSpanEqTotalDegree] at this
    omega
  have hdvd : idealSpan_2 inlInr_2 ∣ idealSpan_2 b0Impl ^ r * Q.eval (idealSpan_2 b0Impl) := ⟨maxLeRange w ((A w).coeff 0), by rw [← hSYImpl, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [hQc]; exact supported_mono (ofPredSubsetOfPredLeOfLtSubset w) (hAddSubmonoidEqBy_3 _)
  have hYLeS : Q.eval (idealSpan_2 b0Impl) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have submoduleSpanInProof_53 : Q.divX.eval (idealSpan_2 b0Impl) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have hSupportedEqBy_3 : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : idealSpan_2 inlInr_2 * maxLeRange w α0 = idealSpan_2 inlInr_2 * α0 := by
      have := congrArg (maxLeRange w) hα0
      rw [map_mul, pIdentity_61 w _ hNsImpl, pIdentity_61 w _ hYLeS] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ hIdealSpanDistinct h1]; exact supportedMembership_8 w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (hIcoIdentity_3 ι))
  have differentiableOnBall_3 : (Q.eval (idealSpan_2 b0Impl)).totalDegree ≤ 11 * a := by
    have := totalDegreeBound_47 (idealSpan_2 b0Impl ^ r) (Q.eval (idealSpan_2 b0Impl)) (pow_ne_zero _ hIdealSpanDistinct_2); rw [← hSYImpl] at this; omega
  have hTotalDegreeEqBy_19 : α0.totalDegree ≤ 11 * a := by
    have := totalDegreeBound_47 (idealSpan_2 inlInr_2) α0 hIdealSpanDistinct; rw [← hα0] at this; omega
  have detFinThree_13 : (Q.divX.eval (idealSpan_2 b0Impl)).totalDegree ≤ 11 * a := by
    have h1 := totalDegreeBound_47 (idealSpan_2 b0Impl) (Q.divX.eval (idealSpan_2 b0Impl)) hIdealSpanDistinct_2
    have h2 : idealSpan_2 b0Impl * Q.divX.eval (idealSpan_2 b0Impl) = Q.eval (idealSpan_2 b0Impl) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le differentiableOnBall_3 (by omega)))
  have hPowEqOneLePow : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have hDd : D ≤ δ ^ 14 := hD ▸ hNdImpl
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ hDd)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (idealSpan_2 b0Impl), Q.coeff 0, hP0, hPs, hSupportedEqBy_3, neg_mem submoduleSpanInProof_53, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def inlIdentity (f : MvPolynomialCarrier_2) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem inlIdentityEqZMod (f : MvPolynomialCarrier_2) (m : Fin 10 →₀ ℕ) : inlIdentity f m = f.coeff m := rfl

theorem inlIdentityIdentity_18 (f : MvPolynomialCarrier_2) : supportNatAbs (inlIdentity f) = l1InProof_2 f := by
  classical
  unfold supportNatAbs l1InProof_2
  have : (inlIdentity f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, inlIdentityEqZMod, mem_support_iff]
  rw [this]; rfl

theorem cardDistinct_6 {T : Type} [Fintype T] (Φ : T → MvPolynomialCarrier_2) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, l1InProof_2 (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • idealSpan_2 (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, hv0Impl, hvb, hHnormUnivCard⟩ := IsogenyEstimates.G.hnormUniv (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => inlIdentity (Φ (e i))) (e.symm t₀) (fun i => by rw [inlIdentityIdentity_18]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : MvPolynomialCarrier_3 => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [inlIdentityEqZMod] using this⟩
  refine ⟨fun t => v (e.symm t), hv0Impl, fun t => hvb _, ?_⟩
  ext x
  have := hHnormUnivCard x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [inlIdentityEqZMod] using this

theorem monomialSubsetS (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : MvPolynomialCarrier_2).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem monomialLeCard_3 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    l1InProof_2 (∑ m : s, monomial m.1 (g m) : MvPolynomialCarrier_2) ≤ s.card * B := by
  refine (MaxSynthPendingDepthMemZmultiplesTheory.sumBound_61 _ _).trans ?_
  simp only [MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem monomialIdentity_64 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : MvPolynomialCarrier_2).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem totalDegreeBound_24 (p : MvPolynomialCarrier_2) (q : MvPolynomialCarrier_3) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem varsInclusion_3 (p : MvPolynomialCarrier_2) (q : MvPolynomialCarrier_3) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, hidImpl⟩ := hi
  exact ⟨d, h hd, hidImpl⟩

theorem supportLeTotalDegree (p : MvPolynomialCarrier_3) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
  classical
  have := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin 10 => Finset.range (Dg + 1))
    (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ)) ?_ ?_
  · simpa [Fintype.card_piFinset] using this
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (monomial_le_degreeOf i (Finset.mem_coe.mp hm)).trans (degreeOf_le_totalDegree p i)
    show m i < Dg + 1
    omega
  · intro m _ m' _ h; exact DFunLike.coe_injective h

theorem supportEqP (p : MvPolynomialCarrier_3) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem piNeSupport (α β P : MvPolynomialCarrier_3) (inlInr_2 b0Impl : MvPolynomialCarrier_2) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * idealSpan_2 inlInr_2 + β * idealSpan_2 b0Impl) (hN : l1InProof_2 inlInr_2 ≤ 2 ^ h) (hb : l1InProof_2 b0Impl ≤ 2 ^ h) :
    ∃ αi βi Pi : MvPolynomialCarrier_2, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * inlInr_2 + βi * b0Impl ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        l1InProof_2 αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ l1InProof_2 βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        l1InProof_2 Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨valueNeZero_2, hμ0⟩ := ne_zero_iff.mp hP0
  have hSupportEqMemSupportIff : valueNeZero_2 ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → MvPolynomialCarrier_2 := Sum.elim (fun m => monomial m.1 1 * inlInr_2)
    (Sum.elim (fun m => monomial m.1 1 * b0Impl) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, l1InProof_2 (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _).trans (by rw [MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]; simpa using hN)
    · exact (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _).trans (by rw [MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : MvPolynomialCarrier_3) (f : MvPolynomialCarrier_2), ∑ m : p.support, p.coeff m.1 • idealSpan_2 (monomial m.1 1 * f) = p * idealSpan_2 f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, supportEqP]
  have e3Impl : ∑ m : P.support, P.coeff m.1 • idealSpan_2 (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [supportEqP]
  have hEvalIdentity_2 : ∑ t, c t • idealSpan_2 (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, e3Impl, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨valueNeZero_2, hSupportEqMemSupportIff⟩)
  obtain ⟨d, hd0Impl, hdb, hCardDistinct_3⟩ := cardDistinct_6 Φ c t₀ h hΦ hμ0 hEvalIdentity_2
  let αi : MvPolynomialCarrier_2 := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : MvPolynomialCarrier_2 := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : MvPolynomialCarrier_2 := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : MvPolynomialCarrier_2),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have f3Impl : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : MvPolynomialCarrier_2) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have hPiEqInlInr : Pi = αi * inlInr_2 + βi * b0Impl := by
    have := hCardDistinct_3
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, f3Impl] at this
    linear_combination -this
  have hUnivIdentity_18 : Pi ≠ 0 := by
    intro h0
    have := monomialIdentity_64 P.support (fun m => d (Sum.inr (Sum.inr m))) valueNeZero_2 hSupportEqMemSupportIff
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : MvPolynomialCarrier_2) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact hd0Impl this.symm
  refine ⟨αi, βi, Pi, hUnivIdentity_18, monomialSubsetS _ _, monomialSubsetS _ _, monomialSubsetS _ _, hPiEqInlInr, ?_⟩
  intro n hn
  have hcTImpl : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have hFinsuppEqCastLe : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [hcTImpl]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (monomialLeCard_3 _ _ _ fun m => hFinsuppEqCastLe _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (monomialLeCard_3 _ _ _ fun m => hFinsuppEqCastLe _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (monomialLeCard_3 _ _ _ fun m => hFinsuppEqCastLe _).trans (Nat.mul_le_mul_right _ (by omega))

theorem logNonneg_22 (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
    n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ (δ ^ 1530) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hN : n ≤ δ ^ 612 := by
    have h1 : δ ^ 61 + 1 ≤ 2 * δ ^ 61 := by have := Nat.one_le_pow 61 δ hδ1; omega
    have h2 : 3 * 2 ^ 10 ≤ δ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 2)
    calc n ≤ 3 * (2 * δ ^ 61) ^ 10 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 3 * 2 ^ 10 * δ ^ 610 := by ring
      _ ≤ δ ^ 2 * δ ^ 610 := Nat.mul_le_mul_right _ h2
      _ = δ ^ 612 := by ring
  have h3 : 2 * δ ^ 892 + n + 1 ≤ δ ^ 893 := by
    have a1 : δ ^ 612 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 := Nat.one_le_pow 892 δ hδ1
    have a3 : δ ^ 892 * 4 ≤ δ ^ 893 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 1530 :=
    calc n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 612 * δ ^ 893 := Nat.mul_le_mul hN h3
      _ = δ ^ 1505 := by ring
      _ ≤ δ ^ 1530 := Nat.pow_le_pow_right hδ1 (by norm_num)
  calc n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ n * 2 ^ (n * (2 * δ ^ 892 + n)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    _ = 2 ^ (n * (2 * δ ^ 892 + n + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (δ ^ 1530) := Nat.pow_le_pow_right (by norm_num) h4

theorem xLePow_51 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    x ≤ 2 ^ (δ ^ 892) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have h1 : δ ^ 14 + 2 ≤ 2 ^ (δ ^ 15) := by
    have a : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have := Nat.one_le_pow 14 δ hδ1
      have b : δ ^ 14 * 1024 ≤ δ ^ 15 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ
      omega
    exact a.trans (Nat.lt_two_pow_self (n := δ ^ 15)).le
  have h2 : (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ (δ ^ 29) := by
    calc (δ ^ 14 + 2) ^ (δ ^ 14) ≤ (2 ^ (δ ^ 15)) ^ (δ ^ 14) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (δ ^ 29) := by rw [← pow_mul, ← pow_add]
  have h3 : δ ^ 312 + δ ^ 29 ≤ δ ^ 892 := by
    have a1 : δ ^ 29 ≤ δ ^ 312 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 : δ ^ 313 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a3 : δ ^ 312 * 2 ≤ δ ^ 313 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc x ≤ 2 ^ (δ ^ 312) * 2 ^ (δ ^ 29) := hx.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (δ ^ 312 + δ ^ 29) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (δ ^ 892) := Nat.pow_le_pow_right (by norm_num) h3

end

end IsogenyEstimates.X.IsRelPrimeZeroRightOfPredSubsetOfTheory

namespace IsogenyEstimates.X

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E IsogenyEstimates.X.IsRelPrimeZeroRightOfPredSubsetOfTheory

theorem inlInrLeTrans (relInProof_21 : RelPolynomialCondition) : finitePlaceLeHeight := by
  intro z δ w hz hδ inlInr_2 b0Impl hN hNdImpl hNBound_4 hbv hbdImpl hbnImpl hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : idealSpan_2 b0Impl ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, idealSpanEqVars]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [univFilter_4] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, hAddIdentity_19, hSStrictBound, hMvPolynomialIdentity_22, hSqrtBound_3, hNatDegreeLeN, hrel⟩ :=
    pNeSupported relInProof_21 w δ hδ inlInr_2 b0Impl hN hNdImpl hbs hbdImpl (isRelPrimeIdealSpan w z hz inlInr_2 b0Impl hN hc)
  obtain ⟨αi, βi, Pi, hUnivIdentity_18, hHnorm_4, hHnorm_11, hBallIdentity_5, hPiEqInlInr, hnorm⟩ :=
    piNeSupport α β P inlInr_2 b0Impl (δ ^ 892) hP0 hrel (xLePow_51 δ hδ _ hNBound_4) hbnImpl
  have c1 := supportLeTotalDegree α _ hMvPolynomialIdentity_22
  have c2 := supportLeTotalDegree β _ hSqrtBound_3
  have c3Impl := supportLeTotalDegree P _ hNatDegreeLeN
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := logNonneg_22 δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have hLogIdentity_14 : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have hv2Impl : ∀ (p : MvPolynomialCarrier_2) (q : MvPolynomialCarrier_3), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ univFilter_4 z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (varsInclusion_3 p q hpq hi))
    have := Fin.le_def.mp this
    simp [univFilter_4]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← hPiEqInlInr]
  refine ⟨hv2Impl αi α hHnorm_4 hAddIdentity_19, hv2Impl βi β hHnorm_11 hSStrictBound, hUnivIdentity_18, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (varsInclusion_3 Pi P hBallIdentity_5 hi))
    have := Fin.lt_def.mp this
    simp [univFilter_4]; omega
  · exact (totalDegreeBound_24 αi α hHnorm_4).trans (hMvPolynomialIdentity_22.trans hLogIdentity_14)
  · exact (totalDegreeBound_24 βi β hHnorm_11).trans (hSqrtBound_3.trans hLogIdentity_14)
  · exact (totalDegreeBound_24 Pi P hBallIdentity_5).trans (hNatDegreeLeN.trans hLogIdentity_14)

end IsogenyEstimates.X
