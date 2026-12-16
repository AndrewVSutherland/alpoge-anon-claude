import P.CurvesOverFunctionFields.RepartitionDuality.Polynomial

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory

open Arithmetic.FunctionFieldCurves

private theorem iEqLt {i lt leCiSupBddAboveRangeLe : Fin 2} (hNeInProof : lt ≠ leCiSupBddAboveRangeLe) (hi : i ≠ leCiSupBddAboveRangeLe) : i = lt := by
  fin_cases i <;> fin_cases lt <;> fin_cases leCiSupBddAboveRangeLe <;> simp_all

private theorem polynomialEqMvPolynomial_13 {k A : Type} [Field k] [CommRing A] [Algebra k A] {lt leCiSupBddAboveRangeLe : Fin 2}
    (hNeInProof : lt ≠ leCiSupBddAboveRangeLe) (w : Fin 2 → A) (g : MvPolynomial (Fin 2) k) :
    (polynomialInProof_37 leCiSupBddAboveRangeLe g).eval₂ (Polynomial.aeval (w lt)).toRingHom (w leCiSupBddAboveRangeLe) = MvPolynomial.aeval w g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [polynomialInProof_37, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [polynomialInProof_37, map_add, Polynomial.eval₂_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [polynomialInProof_37, map_mul, Polynomial.eval₂_mul, MvPolynomial.aeval_X] at *
    rw [ih]
    congr 1
    by_cases hi : i = leCiSupBddAboveRangeLe
    · subst hi
      simp
    · have hilImpl := iEqLt hNeInProof hi
      subst hilImpl
      simp [hi]

private theorem polynomialIdentity_166 {k : Type} [Field k] (leCiSupBddAboveRangeLe : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (polynomialInProof_37 leCiSupBddAboveRangeLe g) = polynomialInProof_37 leCiSupBddAboveRangeLe (MvPolynomial.pderiv leCiSupBddAboveRangeLe g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [polynomialInProof_37, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [polynomialInProof_37, map_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [polynomialInProof_37, map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.aeval_X] at *
    rw [ih]
    by_cases hi : i = leCiSupBddAboveRangeLe
    · subst hi
      simp
    · simp [hi, MvPolynomial.pderiv_X]

private theorem mvPolynomialIdentity_3 {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]
    (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k K) {x : K} (hx : P.oneLeFinrank 0 x) (q : Polynomial k) :
    P.oneLeFinrank 0 (Polynomial.aeval x q) ∧ P.val (Polynomial.aeval x q) = q.eval (P.val x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    exact ⟨P.algebraMapInProof_4 hL.ratFunc c, P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 c⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add,
      P.addNePadicValRat hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 hp.1 hq.1, hp.2, hq.2]
    exact ⟨hL.addValuationWithTop k K P 0 _ _ hp.1 hq.1, rfl⟩
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      P.algebraMapInProof_2 hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 ih.1 hx, ih.2]
    exact ⟨by simpa using P.algebraMapInProof_3 hL.unfoldVAdd ih.1 hx, rfl⟩

theorem mvPolynomialIdentity_235 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) (lt leCiSupBddAboveRangeLe : Fin 2) (hNeInProof : lt ≠ leCiSupBddAboveRangeLe) (v : Fin 2 → F)
    (g : MvPolynomial (Fin 2) k) (hg : MvPolynomial.aeval v g = 0) (hmonImpl : (polynomialInProof_37 leCiSupBddAboveRangeLe g).Monic)
    (hdegImpl : ((polynomialInProof_37 leCiSupBddAboveRangeLe g).natDegree : ℤ) = (evalLePow k (v lt)).sumMax)
    (hgen : IntermediateField.adjoin k {v lt, v leCiSupBddAboveRangeLe} = ⊤)
    (hreg : ∀ Q : PlaceImpl k F, Q.oneLeFinrank 0 (v lt) → Q.oneLeFinrank 0 (v leCiSupBddAboveRangeLe))
    (hnc : ∀ c : k, v lt ≠ algebraMap k F c) (p : Fin 2 → k) (hp : MvPolynomial.eval p g = 0) :
    (∃ Q : PlaceImpl k F, ∀ i, Q.oneLeFinrank 1 (v i - algebraMap k F (p i))) ∧
    ∀ Q : PlaceImpl k F, (∀ i, Q.oneLeFinrank 1 (v i - algebraMap k F (p i))) →
      (∀ Q' : PlaceImpl k F, (∀ i, Q'.oneLeFinrank 1 (v i - algebraMap k F (p i))) → Q' = Q) →
      MvPolynomial.eval p (MvPolynomial.pderiv leCiSupBddAboveRangeLe g) = 0 →
      Q.oneLeFinrank 2 (v lt - algebraMap k F (p lt)) := by
  classical
  have hF0 : IntermediateField.adjoin k {v lt} ≠ ⊥ := by
    intro h
    have hmem : v lt ∈ IntermediateField.adjoin k {v lt} :=
      IntermediateField.mem_adjoin_simple_self k (v lt)
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnc c hc.symm
  obtain ⟨hRatFunc_16, hToAffineEqSubset⟩ := hL.ratFunc_19 k F _ hF0
  obtain ⟨-, hpd⟩ := hL.sumMax k F (v lt) hnc
  set subfieldInProof_4 : IntermediateField k F := IntermediateField.adjoin k {v lt} with subfieldIntermediateField
  have := hRatFunc_16
  have := hToAffineEqSubset
  obtain ⟨t0, ht0Impl⟩ : ∃ t0 : subfieldInProof_4, algebraMap subfieldInProof_4 F t0 = v lt :=
    ⟨_, IntermediateField.AdjoinSimple.algebraMap_gen k (v lt)⟩
  have hn : (polynomialInProof_37 leCiSupBddAboveRangeLe g).natDegree = Module.finrank subfieldInProof_4 F := by exact_mod_cast hdegImpl.trans hpd
  obtain ⟨H, hPInProof_3⟩ : ∃ H : Polynomial subfieldInProof_4, H = (polynomialInProof_37 leCiSupBddAboveRangeLe g).map (Polynomial.aeval (R := k) t0).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨h0, hEqOfMonicOfDvdOfNatDegreeLe⟩ :
      ∃ h0 : Polynomial k, h0 = (polynomialInProof_37 leCiSupBddAboveRangeLe g).map (Polynomial.aeval (p lt)).toRingHom := ⟨_, rfl⟩
  have hMonicIdentity_10 : H.Monic := hPInProof_3 ▸ hmonImpl.map _
  have coeffInProof_60 : H.natDegree = Module.finrank subfieldInProof_4 F := by rw [hPInProof_3, hmonImpl.natDegree_map, hn]
  have hcomp : (algebraMap subfieldInProof_4 F).comp (Polynomial.aeval (R := k) t0).toRingHom =
      (Polynomial.aeval (v lt)).toRingHom := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← ht0Impl]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k subfieldInProof_4 F) t0 q).symm
  have hHs : Polynomial.aeval (v leCiSupBddAboveRangeLe) H = 0 := by
    rw [hPInProof_3, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, polynomialEqMvPolynomial_13 hNeInProof v g, hg]
  have hFilterGtMvPolynomial : ∀ f : MvPolynomial (Fin 2) k, MvPolynomial.aeval p f = MvPolynomial.eval p f := by
    intro f
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have hEvalIdentity_63 : h0.eval (p leCiSupBddAboveRangeLe) = 0 := by
    rw [hEqOfMonicOfDvdOfNatDegreeLe, Polynomial.eval_map, polynomialEqMvPolynomial_13 hNeInProof p g, hFilterGtMvPolynomial, hp]
  have hMvPolynomialIdentity_124 : MvPolynomial.eval p (MvPolynomial.pderiv leCiSupBddAboveRangeLe g) = 0 →
      (Polynomial.derivative h0).eval (p leCiSupBddAboveRangeLe) = 0 := by
    intro hd
    rw [hEqOfMonicOfDvdOfNatDegreeLe, Polynomial.derivative_map, polynomialIdentity_166, Polynomial.eval_map,
      polynomialEqMvPolynomial_13 hNeInProof p, hFilterGtMvPolynomial, hd]
  have hint : IsIntegral subfieldInProof_4 (v leCiSupBddAboveRangeLe) := Algebra.IsIntegral.isIntegral _
  have htop : IntermediateField.adjoin subfieldInProof_4 {v leCiSupBddAboveRangeLe} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k {v lt, v leCiSupBddAboveRangeLe} := by rw [hgen]; trivial
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hx
    exact hx
  have hminImpl : (minpoly subfieldInProof_4 (v leCiSupBddAboveRangeLe)).natDegree = Module.finrank subfieldInProof_4 F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hHEqMinpoly : H = minpoly subfieldInProof_4 (v leCiSupBddAboveRangeLe) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hMonicIdentity_10
      (minpoly.dvd subfieldInProof_4 _ hHs) (by rw [coeffInProof_60, hminImpl])
  have hχs : Polynomial.aeval (v leCiSupBddAboveRangeLe) (LinearMap.mulLeft subfieldInProof_4 (v leCiSupBddAboveRangeLe)).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft subfieldInProof_4 (v leCiSupBddAboveRangeLe))
    have h2 := Polynomial.aeval_algHom_apply (Algebra.lmul subfieldInProof_4 F) (v leCiSupBddAboveRangeLe)
      (LinearMap.mulLeft subfieldInProof_4 (v leCiSupBddAboveRangeLe)).charpoly
    have h3 := congrArg (fun f : Module.End subfieldInProof_4 F => f 1) (h2.symm.trans h1)
    simpa using h3
  have hLinearMapIdentity_7 : (LinearMap.mulLeft subfieldInProof_4 (v leCiSupBddAboveRangeLe)).charpoly = H := by
    rw [hHEqMinpoly]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.dvd subfieldInProof_4 _ hχs)
      (by rw [LinearMap.charpoly_natDegree, hminImpl])
  obtain ⟨u0, hSubfieldAlgebraMap⟩ : ∃ u0 : subfieldInProof_4, u0 = t0 - algebraMap k subfieldInProof_4 (p lt) := ⟨_, rfl⟩
  have hAlgebraMapIdentity_231 : algebraMap subfieldInProof_4 F u0 = v lt - algebraMap k F (p lt) := by
    rw [hSubfieldAlgebraMap, map_sub, ht0Impl, ← IsScalarTower.algebraMap_apply]
  have hu : v lt - algebraMap k F (p lt) ≠ 0 := by
    intro h
    exact hnc (p lt) (sub_eq_zero.mp h)
  have hu0 : u0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hAlgebraMapIdentity_231
    exact hu hAlgebraMapIdentity_231.symm
  have hT0Distinct : t0 ≠ 0 := by
    intro h
    rw [h, map_zero] at ht0Impl
    exact hnc 0 (by rw [map_zero, ht0Impl])
  have hdownImpl : ∀ Q : PlaceImpl k F, Q.oneLeFinrank 1 (v lt - algebraMap k F (p lt)) → (Q.finitePlaceEqFinrank subfieldInProof_4).oneLeFinrank 1 u0 := by
    intro Q hQ
    have h1 := (Q.valuationIdentityIff hu).mp hQ
    rw [← hAlgebraMapIdentity_231, hL.ratFunc_28 k subfieldInProof_4 F Q u0 hu0] at h1
    refine Or.inr ?_
    by_contra hlt
    have ho : (Q.finitePlaceEqFinrank subfieldInProof_4).valuationIdentity u0 ≤ 0 := by omega
    nlinarith [(Nat.cast_nonneg (Q.hasDerivAtEqEta subfieldInProof_4) : (0 : ℤ) ≤ _)]
  have hupImpl : ∀ Q : PlaceImpl k F, (Q.finitePlaceEqFinrank subfieldInProof_4).oneLeFinrank 1 u0 → Q.hasDerivAtEqEta subfieldInProof_4 ≠ 0 →
      Q.oneLeFinrank 1 (v lt - algebraMap k F (p lt)) := by
    intro Q hP hr
    refine Or.inr ?_
    rw [← hAlgebraMapIdentity_231, hL.ratFunc_28 k subfieldInProof_4 F Q u0 hu0]
    have h1 := ((Q.finitePlaceEqFinrank subfieldInProof_4).valuationIdentityIff hu0).mp hP
    have h2 : (1 : ℤ) ≤ Q.hasDerivAtEqEta subfieldInProof_4 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith
  have hP0 : ∀ P0 : PlaceImpl k subfieldInProof_4, P0.oneLeFinrank 1 u0 → P0.oneLeFinrank 0 t0 ∧ P0.val t0 = p lt := by
    intro P0 h
    rw [hSubfieldAlgebraMap] at h
    refine ⟨?_, P0.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 h⟩
    have e : t0 = (t0 - algebraMap k subfieldInProof_4 (p lt)) + algebraMap k subfieldInProof_4 (p lt) := by ring
    rw [e]
    exact hL.addValuationWithTop k subfieldInProof_4 P0 0 _ _ (P0.leTransInProof (by norm_num) h) (P0.algebraMapInProof_4 hL.ratFunc _)
  have hreg0 : ∀ Q : PlaceImpl k F, (Q.finitePlaceEqFinrank subfieldInProof_4).oneLeFinrank 1 u0 → Q.oneLeFinrank 0 (v leCiSupBddAboveRangeLe) := by
    intro Q hP
    apply hreg
    have h1 := (((Q.finitePlaceEqFinrank subfieldInProof_4).valuationIdentityIff hT0Distinct).mp (hP0 _ hP).1)
    refine Or.inr ?_
    rw [← ht0Impl, hL.ratFunc_28 k subfieldInProof_4 F Q t0 hT0Distinct]
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have hLHS : ∀ P0 : PlaceImpl k subfieldInProof_4, P0.oneLeFinrank 1 u0 →
      ∑ i ∈ Finset.range (H.natDegree + 1),
        Polynomial.C (P0.val (H.coeff i)) * Polynomial.X ^ i = h0 := by
    intro P0 hP
    obtain ⟨hgeImpl, hvalImpl⟩ := hP0 P0 hP
    have hc : ∀ i, P0.val (H.coeff i) = h0.coeff i := by
      intro i
      have h1 := (mvPolynomialIdentity_3 hL P0 hgeImpl ((polynomialInProof_37 leCiSupBddAboveRangeLe g).coeff i)).2
      rw [hvalImpl] at h1
      rw [hPInProof_3, hEqOfMonicOfDvdOfNatDegreeLe, Polynomial.coeff_map, Polynomial.coeff_map]
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    simp_rw [hc, Polynomial.C_mul_X_pow_eq_monomial]
    refine (Polynomial.as_sum_range' h0 _ ?_).symm
    have : h0.natDegree ≤ H.natDegree := by
      rw [hEqOfMonicOfDvdOfNatDegreeLe, hPInProof_3, hmonImpl.natDegree_map, hmonImpl.natDegree_map]
    omega
  have eReal_13 : ∀ Q : PlaceImpl k F, Q.oneLeFinrank 1 (v lt - algebraMap k F (p lt)) →
      Q.oneLeFinrank 1 (v leCiSupBddAboveRangeLe - algebraMap k F (p leCiSupBddAboveRangeLe)) → ∀ i, Q.oneLeFinrank 1 (v i - algebraMap k F (p i)) := by
    intro Q h1 h2 i
    by_cases hi : i = leCiSupBddAboveRangeLe
    · subst hi
      exact h2
    · rw [iEqLt hNeInProof hi]
      exact h1
  have hfactImpl : ∀ P0 : PlaceImpl k subfieldInProof_4, P0.oneLeFinrank 1 u0 → ∃ S : Finset (PlaceImpl k F),
      (∀ Q, Q.finitePlaceEqFinrank subfieldInProof_4 = P0 ↔ Q ∈ S) ∧
      h0 = ∏ Q ∈ S, (Polynomial.X - Polynomial.C (Q.val (v leCiSupBddAboveRangeLe))) ^ Q.hasDerivAtEqEta subfieldInProof_4 := by
    intro P0 hP
    obtain ⟨S, hS, -, hprodImpl⟩ := hL.ratFunc_35 k subfieldInProof_4 F P0 (v leCiSupBddAboveRangeLe)
      (fun Q hQ => hreg0 Q (by rw [hQ]; exact hP))
    rw [hLinearMapIdentity_7, hLHS P0 hP] at hprodImpl
    exact ⟨S, hS, hprodImpl⟩
  refine ⟨?_, ?_⟩
  ·
    have hzeroImpl : ∃ Q : PlaceImpl k F, Q.oneLeFinrank 1 (v lt - algebraMap k F (p lt)) := by
      by_contra hno
      push Not at hno
      have hle : ∀ Q : PlaceImpl k F, Q.valuationIdentity (v lt - algebraMap k F (p lt)) ≤ 0 := by
        intro Q
        have h := hno Q
        simp only [PlaceImpl.oneLeFinrank, not_or, not_le] at h
        omega
      have valuationWithZero_4 : ∃ Q : PlaceImpl k F, Q.valuationIdentity (v lt - algebraMap k F (p lt)) < 0 := by
        by_contra h
        push Not at h
        obtain ⟨c, hc⟩ := hL.ratFunc_15 k F _ (fun Q => Or.inr (h Q))
        exact hnc (c + p lt) (by rw [map_add, ← hc]; ring)
      obtain ⟨LatticeSubmoduleCondition, hAevalGtElim⟩ := valuationWithZero_4
      have hDegreeOfIdentity := hL.arithmeticCondition_2 k F _ hu
      simp only [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum] at hDegreeOfIdentity
      have hmem : LatticeSubmoduleCondition ∈ (evalLePow k (v lt - algebraMap k F (p lt))).support := by
        rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 hL.ratFunc_4 hu LatticeSubmoduleCondition]
        omega
      rw [← Finset.add_sum_erase _ _ hmem, valuationIdentityIdentity_4 hL.ratFunc_4 hu LatticeSubmoduleCondition] at hDegreeOfIdentity
      have hrestImpl : ∑ x ∈ (evalLePow k (v lt - algebraMap k F (p lt))).support.erase LatticeSubmoduleCondition,
          (evalLePow k (v lt - algebraMap k F (p lt))) x ≤ 0 :=
        Finset.sum_nonpos fun Q _ => by rw [valuationIdentityIdentity_4 hL.ratFunc_4 hu Q]; exact hle Q
      omega
    obtain ⟨IsNoetherianRingIsAlgebraicCondition, hQ1Impl⟩ := hzeroImpl
    have hP := hdownImpl IsNoetherianRingIsAlgebraicCondition hQ1Impl
    obtain ⟨S, hS, hprodImpl⟩ := hfactImpl _ hP
    have h := congrArg (Polynomial.eval (p leCiSupBddAboveRangeLe)) hprodImpl
    rw [hEvalIdentity_63, Polynomial.eval_prod] at h
    obtain ⟨Q, hAddLeS, hQ⟩ := Finset.prod_eq_zero_iff.mp h.symm
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ
    have hr : Q.hasDerivAtEqEta subfieldInProof_4 ≠ 0 := by
      intro h'
      rw [h', pow_zero] at hQ
      exact one_ne_zero hQ
    have hvImpl : Q.val (v leCiSupBddAboveRangeLe) = p leCiSupBddAboveRangeLe := (sub_eq_zero.mp ((pow_eq_zero_iff hr).mp hQ)).symm
    have hPQ : (Q.finitePlaceEqFinrank subfieldInProof_4).oneLeFinrank 1 u0 := by rw [(hS Q).mpr hAddLeS]; exact hP
    refine ⟨Q, eReal_13 Q (hupImpl Q hPQ hr) ?_⟩
    have h2 := Q.algebraMapInProof_8 hL.ratFunc_2 (hreg0 Q hPQ)
    rwa [hvImpl] at h2
  ·
    intro Q hQ huniq hderImpl
    have hP := hdownImpl Q (hQ lt)
    obtain ⟨S, hS, hprodImpl⟩ := hfactImpl _ hP
    have hAddLeS : Q ∈ S := (hS Q).mp rfl
    have hValuationLtOne_3 : Q.val (v leCiSupBddAboveRangeLe) = p leCiSupBddAboveRangeLe :=
      Q.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (hQ leCiSupBddAboveRangeLe)
    rw [← Finset.mul_prod_erase S _ hAddLeS, hValuationLtOne_3] at hprodImpl
    have hR : (∏ Q' ∈ S.erase Q,
        (Polynomial.X - Polynomial.C (Q'.val (v leCiSupBddAboveRangeLe))) ^ Q'.hasDerivAtEqEta subfieldInProof_4).eval (p leCiSupBddAboveRangeLe) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro Q' hQ'
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hr : Q'.hasDerivAtEqEta subfieldInProof_4 = 0
      · rw [hr, pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      intro hvImpl
      have hv' : Q'.val (v leCiSupBddAboveRangeLe) = p leCiSupBddAboveRangeLe := (sub_eq_zero.mp hvImpl).symm
      obtain ⟨hne', hByIdentity_134⟩ := Finset.mem_erase.mp hQ'
      have hPQ : (Q'.finitePlaceEqFinrank subfieldInProof_4).oneLeFinrank 1 u0 := by rw [(hS Q').mpr hByIdentity_134]; exact hP
      have h2 := Q'.algebraMapInProof_8 hL.ratFunc_2 (hreg0 Q' hPQ)
      rw [hv'] at h2
      exact hne' (huniq Q' (eReal_13 Q' (hupImpl Q' hPQ hr) h2))
    have hr2Impl : 2 ≤ Q.hasDerivAtEqEta subfieldInProof_4 := by
      by_contra hlt
      have hcaseImpl : Q.hasDerivAtEqEta subfieldInProof_4 = 0 ∨ Q.hasDerivAtEqEta subfieldInProof_4 = 1 := by omega
      rcases hcaseImpl with h | h
      · rw [h, pow_zero, one_mul] at hprodImpl
        rw [hprodImpl] at hEvalIdentity_63
        exact hR hEvalIdentity_63
      · have hd := hMvPolynomialIdentity_124 hderImpl
        rw [hprodImpl, h, pow_one] at hd
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hd
        exact hR hd
    refine Or.inr ?_
    rw [← hAlgebraMapIdentity_231, hL.ratFunc_28 k subfieldInProof_4 F Q u0 hu0]
    have h1 := ((Q.finitePlaceEqFinrank subfieldInProof_4).valuationIdentityIff hu0).mp hP
    have h2 : (2 : ℤ) ≤ Q.hasDerivAtEqEta subfieldInProof_4 := by exact_mod_cast hr2Impl
    nlinarith

end Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory
