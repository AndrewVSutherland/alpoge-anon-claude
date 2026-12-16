module
public import P.EffectiveFunctionFields.PrimitiveElementModels.UnivImage
public import P.EffectiveFunctionFields.PrimitiveElementModels.ValueEqZero
public import P.EffectiveFunctionFields.PrimitiveElementModels.BoundedDegreeCard
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm

section PairFilterLogUpdateCommData
variable {σ : Type}

theorem boundedDegree_15 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 h hP

theorem boundedDegreeMvPolynomial_22 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m hm

theorem boundedDegree_25 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_28 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem boundedDegreeMembership_9 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) ∧ Bounded (s.card * g) (∏ i ∈ s, f i) :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem boundedDegree_35 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree_15 h (hq.2 k)⟩

end PairFilterLogUpdateCommData

theorem FieldCharZeroCharZeroQuotData.FamImpl.mono' {E : FieldCharZeroCharZeroQuotData} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.FamImpl g w) (h : g ≤ g') : E.FamImpl g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => algOfSize h (hw.2.2 l)⟩

theorem polynomialEqZero_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (hInt : SizeCalculus.Integral G)
    (quotInProof_4 : SizeCalculus.Quot G) (E : FieldCharZeroCharZeroQuotData) (s r : ℕ) (u : Fin r → E.K) (hu : E.FamImpl s u) {κ : Type}
    [Fintype κ] (x : κ → E.K) (hκ : Fintype.card κ ≤ s) (hx : ∀ l, AlgOfSize s E.y (x l))
    (hxi : ∀ l, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (x l)) :
    ∃ (N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin r) ℤ)), 0 < N ∧ N ≤ G^[9] s ∧
      ∀ l, (P l).Monic ∧ NatDegreeBoundedDegreeCondition (G^[9] s) (P l) ∧
        (P l).eval₂ (aeval u).toRingHom ((N : E.K) * x l) = 0 := by
  classical
  have hr : r ≤ s := by simpa using hu.2.1
  have hc : ∀ s', s ≤ s' → E.FamImpl s' (Empty.elim : Empty → E.K) :=
    fun s' h => ⟨hu.1.trans h, by simp, fun e => e.elim⟩
  have hW := fun l => hInt E s Empty (Fin r) Empty.elim u (x l) (hc s le_rfl) hu (hx l) (hxi l)
  choose W maximalIdealValuation_2 hWEqPolynomial hWcImpl hWr using hW
  have hs1 : s ≤ G s := (ValuationCondition.valuationStrictBound_2 hG s).le
  have hq : ∀ t : κ × ℕ × (Fin r →₀ ℕ), ∃ a b : ℤ, b ≠ 0 ∧
      (b : E.K) * (((W t.1).coeff t.2.1).coeff t.2.2 : E.K) = a ∧
      a.natAbs ≤ 2 ^ G (G s) ∧ b.natAbs ≤ 2 ^ G (G s) := fun t =>
    bNeNatAbs (quotInProof_4 E (G s) Empty Empty.elim _ (hc _ hs1)
      ((hWcImpl t.1 t.2.1).2 t.2.2) (((W t.1).coeff t.2.1).coeff t.2.2).2)
  choose matrixInProof_10 rNeEval matrixInProof_1011 hQEqNumDivDen hqa hqb using hq
  set S : Finset (κ × ℕ × (Fin r →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.range (G s + 1) ×ˢ univImage_15 r (G s)) with hS
  obtain ⟨N, inlInr, hNle, reflInProof_9⟩ := mvPolynomialEqAlgebraMap S
    (fun t => (((W t.1).coeff t.2.1).coeff t.2.2 : E.K)) matrixInProof_10 rNeEval (G (G s))
    (fun t _ => matrixInProof_1011 t) (fun t _ => hQEqNumDivDen t) (fun t _ => hqa t) (fun t _ => hqb t)
  set B := G (G s) * S.card with hB
  have hz : ∀ l k a, ∃ z : ℤ, (z : E.K) = N * algebraMap (gen (Empty.elim : Empty → E.K)) E.K
      (((W l).coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B := by
    intro l k a
    by_cases h : (l, k, a) ∈ S
    · exact reflInProof_9 _ h
    · have h0 : ((W l).coeff k).coeff a = 0 := by
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          not_and_or] at h
        rcases h with hk | ha
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hWEqPolynomial l; omega)]
          simp
        · exact MvPolynomial.notMem_support_iff.mp fun hm =>
            ha (supportSubsetUnivImage (hWcImpl l k).1 hm)
      exact ⟨0, by simp [h0], by simp⟩
  have hP := fun l => monicEqNatDegree_5 u (W l) (maximalIdealValuation_2 l) (x l) (hWr l) N (G s) B hNle
    (hWEqPolynomial l) (fun k => (hWcImpl l k).1) (hz l)
  choose P hSubringGtMvPolynomial hpqInProof_2 hPb primeInProof_32 using hP
  have wittVector_7 : 1 ≤ G^[1] s := by
    rw [Function.iterate_one]; have := ValuationCondition.addBound_4 hG s; omega
  have hPowEqValuationCondition_2 : G s + 1 ≤ G^[2] s := ValuationCondition.add_memInProof hG (i := 1) le_rfl wittVector_7
  have hcard : S.card ≤ G^[5] s := by
    have e2 : (G s + 1) ^ r ≤ G^[3] s := ValuationCondition.derivIdealSheafIterate_pow_le hG hPowEqValuationCondition_2 (hr.trans (ValuationCondition.bLePow hG 2 s))
    have e3Impl : (G s + 1) * (univImage_15 r (G s)).card ≤ G^[4] s :=
      ValuationCondition.mulLeMax hG (ValuationCondition.up hG hPowEqValuationCondition_2 (by norm_num)) ((univImageLePow_2 r (G s)).trans e2)
    have e4 : Fintype.card κ * ((G s + 1) * (univImage_15 r (G s)).card) ≤ G^[5] s :=
      ValuationCondition.mulLeMax hG (hκ.trans (ValuationCondition.bLePow hG 4 s)) e3Impl
    simpa [S, Finset.card_product] using e4
  have hMap_12 : B ≤ G^[6] s := ValuationCondition.mulLeMax hG (ValuationCondition.powLeSize hG (i := 2) (by norm_num) le_rfl) hcard
  have extInProof_21 : 2 ^ B ≤ G^[7] s := ValuationCondition.powLeExp hG hMap_12
  have hbdImpl : (r + B + 1) * (G s + 1) ≤ G^[9] s := by
    have e1 : r + B ≤ G^[7] s := ValuationCondition.add_memInProof hG (hr.trans (ValuationCondition.bLePow hG 6 s)) hMap_12
    have e2 : r + B + 1 ≤ G^[8] s := ValuationCondition.add_memInProof hG e1 ((Nat.one_le_two_pow).trans extInProof_21)
    have e3Impl : G s + 1 ≤ G^[8] s := ValuationCondition.up hG hPowEqValuationCondition_2 (by norm_num)
    exact ValuationCondition.mulLeMax hG e2 e3Impl
  refine ⟨N, P, inlInr, (hNle.trans extInProof_21).trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl), fun l =>
    ⟨hSubringGtMvPolynomial l, boundedDegree_35 hbdImpl (hPb l), primeInProof_32 l⟩⟩

theorem mvPolynomialEqAlgOfSize {G : ℕ → ℕ} (hG : ValuationCondition G) (spanInProof_20 : SizeCalculus.Span G) (quotInProof_4 : SizeCalculus.Quot G)
    (E : FieldCharZeroCharZeroQuotData) (s m : ℕ) (θ x : E.K) (hθ : E.FamImpl s fun j : Fin m => θ ^ (j : ℕ))
    (hy : E.FamImpl s E.y) (hx : AlgOfSize s E.y x)
    (hmem : x ∈ Submodule.span (gen E.y) (Set.range fun j : Fin m => θ ^ (j : ℕ))) :
    ∃ (a : Fin m → E.K) (p q : Fin m → MvPolynomial E.τ ℤ), x = ∑ j, a j * θ ^ (j : ℕ) ∧
      ∀ j, AlgOfSize (G s) E.y (a j) ∧ Bounded (G (G s)) (p j) ∧ Bounded (G (G s)) (q j) ∧
        aeval E.y (q j) ≠ 0 ∧ aeval E.y (q j) * a j = aeval E.y (p j) := by
  obtain ⟨a, ha, hxa⟩ := spanInProof_20 E s E.τ (Fin m) E.y _ x hy hθ hx hmem
  have hq : ∀ j, QuotOfSize (G (G s)) E.y (a j) := fun j =>
    quotInProof_4 E (G s) E.τ E.y (a j) (FieldCharZeroCharZeroQuotData.FamImpl.mono' hy (ValuationCondition.valuationStrictBound_2 hG s).le) (ha j).2 (ha j).1
  choose p q hp hq' hq0Impl hpq using hq
  exact ⟨a, p, q, hxa, fun j => ⟨(ha j).2, hp j, hq' j, hq0Impl j, hpq j⟩⟩

theorem finiteGenerator : ArithmeticCondition_22 := by
  intro G G' hL hS hNS hPL errInProof_14 E g ι _ w hw
  classical
  obtain ⟨⟨phiInProof_4, toSInProof, integralNormalizationInProof, -, quotInProof_4, spanInProof_20, -, -, -, -, hInt, -⟩, -⟩ := hS
  have hG : ValuationCondition G := hL.1
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have xLePow_2 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => ValuationCondition.powLeSize hG h le_rfl
  have subalgebraBound_2 : ∀ k, g ≤ G^[k] g := fun k => ValuationCondition.bLePow hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := ValuationCondition.addBound_4 hG (G^[k] g); omega
  have hc : ∀ s, g ≤ s → E.FamImpl s (Empty.elim : Empty → E.K) :=
    fun s h => ⟨hw.1.trans h, by simp, fun e => e.elim⟩
  obtain ⟨r, ℓ, hℓ, hFu, hind, hEmptyElim_4⟩ := hNS E g Empty ι Empty.elim w (hc g le_rfl) hw
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with starProjectionInProof
  have hu : AlgebraicIndependent ℚ u := algebraicIndependent_10 hind
  have hr : r ≤ G g := by simpa using hFu.2.1
  have hFamIdentity_20 : ∀ k, 1 ≤ k → E.FamImpl (G^[k] g) u := fun k hk =>
    FieldCharZeroCharZeroQuotData.FamImpl.mono' hFu (by simpa using xLePow_2 (i := 1) hk)
  have hw' : ∀ k, E.FamImpl (G^[k] g) w := fun k => FieldCharZeroCharZeroQuotData.FamImpl.mono' hw (subalgebraBound_2 k)
  obtain ⟨N, P, inlInr, hNle, hP⟩ := polynomialEqZero_4 hG hInt quotInProof_4 E (G g) r u hFu w
    (hw.2.1.trans (ValuationCondition.valuationStrictBound_2 hG g).le) (fun l => algOfSize (ValuationCondition.valuationStrictBound_2 hG g).le (hw.2.2 l)) hEmptyElim_4
  have hCardEqBy_26 : N ≤ G^[10] g := hNle
  obtain ⟨n, hn, hprim⟩ := hPL E (G g) (Fin r) ι u w hFu (FieldCharZeroCharZeroQuotData.FamImpl.mono' hw (ValuationCondition.valuationStrictBound_2 hG g).le)
    fun l => isAlgebraicGen_2 (hEmptyElim_4 l)
  set ϑ : E.K := ∑ i, (n i : E.K) * w i with hValuePos_4
  set θ : E.K := ∑ l, (n l : E.K) * ((N : E.K) * w l) with hpqInProof
  have hθ : θ = (N : E.K) * ϑ := by
    rw [hpqInProof, hValuePos_4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set prim : MvPolynomial ι ℤ := ∑ l, C ((N : ℤ) * n l) * X l with primMvPolynomial
  have hAevalIdentity_156 : aeval w prim = θ := by
    simp only [primMvPolynomial, hpqInProof, map_sum, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hBoundedDegreeEqBy_5 : Bounded (G^[13] g) prim := by
    have h1 : ∀ l, ((N : ℤ) * n l).natAbs ≤ 2 ^ G^[11] g := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (ValuationCondition.mulLeMax hG hCardEqBy_26 ((hn l).trans (xLePow_2 (i := 2) (by norm_num)))).trans
        (Nat.lt_two_pow_self).le
    refine boundedDegree_15 ?_ (boundedDegreeCard_9 _ _ h1)
    have e1 : G^[11] g + 1 ≤ G^[12] g := ValuationCondition.add_memInProof hG le_rfl (pos 10)
    exact ValuationCondition.add_memInProof hG e1 ((hw.2.1.trans (subalgebraBound_2 12)))
  obtain ⟨M, monicInProof_38, hM⟩ := degreeEqZero hu (fun l => (N : E.K) * w l) n P (fun l => (hP l).1)
    fun l => (hP l).2.2
  change ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q
    at hM
  have evalAeval_10 : M.eval₂ (aeval u).toRingHom θ = 0 := (hM M).2 dvd_rfl
  have hRangeEqBy_11 : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) θ := by
    refine IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (hEmptyElim_4 l))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((n l : ℤ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((N : ℕ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
  have hAlgOfSizeIdentity_36 : ∀ j, j ≤ G^[23] g → AlgOfSize (G^[25] g) E.y (θ ^ j) := fun j hj => by
    have hb : Bounded (G^[24] g) (prim ^ j) :=
      boundedDegree_15 (ValuationCondition.mulLeMax hG hj (xLePow_2 (i := 13) (j := 23) (by norm_num)))
        (boundedDegree_28 hBoundedDegreeEqBy_5 j)
    rw [← it]
    refine (toSInProof E (G^[24] g) ι).1 w _ (fun l => (hw' 24).2.2 l) ⟨prim ^ j, 1, hb, ?_, by simp, ?_⟩
    · simpa using boundedDegreeMvPolynomial_22 (σ := ι) (g := G^[24] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [hAevalIdentity_156]
  have hAevalEqAlgebraMap_6 : AlgOfSize (G^[14] g) E.y θ := by
    rw [← it]
    refine (toSInProof E (G^[13] g) ι).1 w θ (fun l => (hw' 13).2.2 l) ⟨prim, 1, hBoundedDegreeEqBy_5, ?_, by simp, ?_⟩
    · simpa using boundedDegreeMvPolynomial_22 (σ := ι) (g := G^[13] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [hAevalIdentity_156]
  obtain ⟨hHpq, adjoinIdentityRecElim, hHpq_2, -, evalAeval_8⟩ := polynomialEqZero_4 hG hInt quotInProof_4 E (G^[14] g) r u
    (hFamIdentity_20 14 (by norm_num)) (fun _ : Unit => θ) (by simpa using pos 13)
    (fun _ => hAevalEqAlgebraMap_6) fun _ => hRangeEqBy_11
  have hm : M.natDegree ≤ G^[23] g := by
    refine (natDegreeBound_9 u M θ hM (adjoinIdentityRecElim ()) (evalAeval_8 ()).1 hHpq hHpq_2.ne' (evalAeval_8 ()).2.2).trans ?_
    have := (evalAeval_8 ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have hDepPos_3 : ∀ x : E.K, AlgOfSize (G^[25] g) E.y x →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) x →
      AlgOfSize (G^[26] g) u x := fun x hx hxi => by
    rw [← it]
    refine integralNormalizationInProof E (G^[25] g) (Option (Fin r)) (fun o => o.elim x u) ⟨(hw' 25).1, ?_, ?_⟩
      (algebraicIndependentGtElim hxi)
    · simpa using ValuationCondition.add_memInProof hG (hr.trans (xLePow_2 (i := 1) (j := 24) (by norm_num))) (pos 23)
    · rintro (_ | k)
      · exact hx
      · exact (hFamIdentity_20 25 (by norm_num)).2.2 k
  let E' : FieldCharZeroCharZeroQuotData := { K := E.K, τ := Fin r, y := u, indep := hu }
  have hCardEqBy_182 : Fintype.card E'.τ ≤ G^[26] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (xLePow_2 (i := 1) (j := 26) (by norm_num))
  have hTopIdentity_9 : E'.FamImpl (G^[26] g) E'.y :=
    ⟨hCardEqBy_182, hCardEqBy_182, fun k => algOfSize (pos 25) (algOfSize_3 u k)⟩
  have hFamIdentity_22 : E'.FamImpl (G^[26] g) fun j : Fin M.natDegree => θ ^ (j : ℕ) :=
    ⟨hTopIdentity_9.1, by simpa using hm.trans (xLePow_2 (i := 23) (j := 26) (by norm_num)), fun j =>
      hDepPos_3 _ (hAlgOfSizeIdentity_36 j (by have := j.2; omega)) (hRangeEqBy_11.pow _)⟩
  have hIntermediateFieldAdjoin_3 : ∀ x ∈ IntermediateField.adjoin (gen u) {ϑ},
      x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) :=
    fun x hx => submoduleMembership_19 u M monicInProof_38 θ evalAeval_10 N inlInr.ne' ϑ hθ x hx
  have hMatrixIdentity_14 : θ ^ M.natDegree ∈ IntermediateField.adjoin (gen u) {ϑ} := by
    rw [hθ]
    exact pow_mem (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)) _
  obtain ⟨a, p, q, resInProof_20, hNatDegree_3⟩ := mvPolynomialEqAlgOfSize hG spanInProof_20 quotInProof_4 E' (G^[26] g) M.natDegree θ
    (θ ^ M.natDegree) hFamIdentity_22 hTopIdentity_9
    (hDepPos_3 _ (hAlgOfSizeIdentity_36 M.natDegree hm) (hRangeEqBy_11.pow _)) (hIntermediateFieldAdjoin_3 _ hMatrixIdentity_14)
  have ha : ∀ j, a j = -aeval u (M.coeff j) := by
    have h0 := valueEqZero_188 u M monicInProof_38 θ hM (fun j => a j + aeval u (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (hNatDegree_3 j).2.2.2.1)
      (fun j => by
        have h := (hNatDegree_3 j).2.2.2.2
        change aeval u (q j) * a j = aeval u (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← resInProof_20, natDegreeIdentity_8 u M monicInProof_38 θ evalAeval_10]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have hMc : ∀ j : Fin M.natDegree, Bounded (G^[29] g) (M.coeff j) := fun j => by
    have h1 : AlgOfSize (G^[28] g) E'.y (-a j) := by
      rw [← it]; exact (phiInProof_4 E' (G^[27] g) (a j) (a j) (by rw [← it]; exact (hNatDegree_3 j).1)
        (by rw [← it]; exact (hNatDegree_3 j).1)).2.2.1
    rw [← it]
    refine errInProof_14 E' (G^[28] g) (M.coeff j) (hCardEqBy_182.trans (xLePow_2 (by norm_num))) ?_
    simpa [E', ha] using h1
  have algebraMapInProof_149 : ∀ l, ∃ (a : Fin M.natDegree → E.K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ),
      w l = ∑ j, a j * θ ^ (j : ℕ) ∧ ∀ j, Bounded (G^[28] g) (p j) ∧ Bounded (G^[28] g) (q j) ∧
        aeval u (q j) ≠ 0 ∧ aeval u (q j) * a j = aeval u (p j) := fun l => by
    obtain ⟨a, p, q, hx, h⟩ := mvPolynomialEqAlgOfSize hG spanInProof_20 quotInProof_4 E' (G^[26] g) M.natDegree θ (w l) hFamIdentity_22
      hTopIdentity_9 (hDepPos_3 _ (algOfSize (subalgebraBound_2 25) (hw.2.2 l)) (hEmptyElim_4 l)) (hIntermediateFieldAdjoin_3 _ (hprim l))
    refine ⟨a, p, q, hx, fun j => ⟨?_, ?_, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩
    · rw [← it, ← it]; exact (h j).2.1
    · rw [← it, ← it]; exact (h j).2.2.1
  choose a' p' q' hWEqWittVector hpq' using algebraMapInProof_149
  set den : MvPolynomial (Fin r) ℤ := ∏ t : ι × Fin M.natDegree, q' t.1 t.2 with renameElim
  set num : ι → Polynomial (MvPolynomial (Fin r) ℤ) := fun l => ∑ j : Fin M.natDegree,
    Polynomial.C (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) * Polynomial.X ^ (j : ℕ)
    with denInProof_16
  set base : Fin r → MvPolynomial ι ℤ := fun k => ∑ i, C (ℓ k i) * X i with baseMvPolynomial_2
  have hAevalIdentity_78 : (aeval w).comp (aeval base) = (aeval u : MvPolynomial (Fin r) ℤ →ₐ[ℤ] E.K) :=
    MvPolynomial.algHom_ext fun k => by
      simp [baseMvPolynomial_2, starProjectionInProof, map_sum, map_mul, aeval_X]
  have hcomp : ∀ p, aeval w (aeval base p) = aeval u p := fun p => AlgHom.congr_fun hAevalIdentity_78 p
  have key : ∀ (P₀ : Polynomial (MvPolynomial (Fin r) ℤ)) (x : MvPolynomial ι ℤ),
      aeval w (P₀.eval₂ (aeval base).toRingHom x) = P₀.eval₂ (aeval u).toRingHom (aeval w x) := by
    intro P₀ x
    have h := Polynomial.hom_eval₂ P₀ (aeval base).toRingHom (aeval w).toRingHom x
    have h2 : (aeval w).toRingHom.comp (aeval base).toRingHom = (aeval u).toRingHom :=
      RingHom.ext hcomp
    rw [h2] at h
    exact h
  have hcardTImpl : Fintype.card (ι × Fin M.natDegree) ≤ G^[24] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact ValuationCondition.mulLeMax hG (hw.2.1.trans (subalgebraBound_2 23)) hm
  have hden : Bounded (G^[29] g) den :=
    boundedDegree_15 (ValuationCondition.mulLeMax hG (ValuationCondition.up hG hcardTImpl (by norm_num)) le_rfl)
      (boundedDegreeMembership_9 Finset.univ _ fun t _ => (hpq' t.1 t.2).2.1).2
  have hBoundedDegreeIdentity_13 : ∀ l j, Bounded (G^[30] g) (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) :=
    fun l j => by
      have h1 := (boundedDegreeMembership_9 (Finset.univ.erase (l, j)) (fun t => q' t.1 t.2)
        fun t _ => (hpq' t.1 t.2).2.1).2
      have h2 : (Finset.univ.erase (l, j)).card * G^[28] g ≤ G^[29] g :=
        ValuationCondition.mulLeMax hG (((Finset.card_erase_le).trans (by simp)).trans
          (ValuationCondition.up hG hcardTImpl (by norm_num))) le_rfl
      exact boundedDegree_15 (ValuationCondition.add_memInProof hG (xLePow_2 (by norm_num)) h2)
        (boundedDegree_25 (hpq' l j).1 h1)
  have hnum : ∀ l, NatDegreeBoundedDegreeCondition (G^[31] g) (num l) := fun l => by
    refine ⟨?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le).trans
        (hm.trans (xLePow_2 (by norm_num)))
    · simp only [denInProof_16, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h := (boundedDegreeMembership_9 (σ := Fin r) (g := G^[30] g) Finset.univ
        (fun j : Fin M.natDegree => if k = (j : ℕ) then
          p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2 else 0) fun j _ => by
            split_ifs
            · exact hBoundedDegreeIdentity_13 l j
            · exact (boundedDegree_2 (Fin r) (Fin r) (G^[30] g) 0 0 0).2.1).1
      refine boundedDegree_15 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact ValuationCondition.add_memInProof hG le_rfl (hm.trans (xLePow_2 (by norm_num)))
  have hMb : NatDegreeBoundedDegreeCondition (G^[29] g) M := by
    refine ⟨hm.trans (xLePow_2 (by norm_num)), fun k => ?_⟩
    rcases lt_trichotomy k M.natDegree with hk | hk | hk
    · exact hMc ⟨k, hk⟩
    · rw [hk, monicInProof_38.coeff_natDegree]
      exact boundedDegreeMvPolynomial_22 1 (Nat.one_le_two_pow)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact (boundedDegree_2 (Fin r) (Fin r) (G^[29] g) 0 0 0).2.1
  have hbase : ∀ k, Bounded (G^[3] g) (base k) := fun k => by
    refine boundedDegree_15 ?_
      (boundedDegreeCard_9 (ℓ k) (G g) fun i => (hℓ k i).trans Nat.lt_two_pow_self.le)
    exact ValuationCondition.add_memInProof hG (ValuationCondition.add_memInProof hG (i := 1) le_rfl (pos 0)) (hw.2.1.trans (subalgebraBound_2 2))
  have hLiftIdentity_9 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => Lift.le hL hx hi
  refine ⟨⟨r, base, prim, N, P, M, den, num,
    ⟨hLiftIdentity_9 (i := 1) hr (by norm_num), hLiftIdentity_9 hCardEqBy_26 (by norm_num),
      fun k => boundedDegree_15 (hLiftIdentity_9 le_rfl (by norm_num)) (hbase k),
      boundedDegree_15 (hLiftIdentity_9 le_rfl (by norm_num)) hBoundedDegreeEqBy_5,
      fun l => ⟨boundedDegree_35 (hLiftIdentity_9 (i := 10) le_rfl (by norm_num)) (hP l).2.1,
        boundedDegree_35 (hLiftIdentity_9 le_rfl (by norm_num)) (hnum l)⟩,
      boundedDegree_35 (hLiftIdentity_9 le_rfl (by norm_num)) hMb,
      boundedDegree_15 (hLiftIdentity_9 le_rfl (by norm_num)) hden⟩,
    ?_, inlInr, fun l => (hP l).1, ?_, monicInProof_38, ?_, ?_, ?_⟩⟩
  · convert hu using 1
    funext k
    simp [baseMvPolynomial_2, starProjectionInProof, map_sum, map_mul, aeval_X]
  · intro l
    rw [RingHom.mem_ker, key]
    have h : aeval w (N • (X l : MvPolynomial ι ℤ)) = (N : E.K) * w l := by
      simp [nsmul_eq_mul]
    rw [h]
    exact (hP l).2.2
  · intro q₀
    rw [RingHom.mem_ker, key, hAevalIdentity_156]
    exact hM q₀
  · intro h
    have h1 := congrArg (aeval u) h
    rw [renameElim, map_prod, map_zero] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun t _ => (hpq' t.1 t.2).2.2.1) h1
  · intro l
    rw [RingHom.mem_ker, map_sub, map_mul, hcomp, aeval_X, key, hAevalIdentity_156, sub_eq_zero,
      hWEqWittVector l, Finset.mul_sum]
    simp only [denInProof_16, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : aeval u den =
        aeval u (q' l j) * aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) := by
      rw [← map_mul, renameElim]
      exact congrArg _ (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin M.natDegree => q' t.1 t.2)
        (Finset.mem_univ (l, j))).symm
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    rw [hd, map_mul]
    linear_combination (aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2)) * θ ^ (j : ℕ) *
      (hpq' l j).2.2.2

end Arithmetic.EffectiveAlgebra
