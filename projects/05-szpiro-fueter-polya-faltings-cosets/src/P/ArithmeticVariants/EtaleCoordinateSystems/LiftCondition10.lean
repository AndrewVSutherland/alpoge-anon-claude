module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field MvPolynomial

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, he⟩

private theorem aevalEqOptionEquivLeft_6 {γ K : Type} [CommRing K] (c : Option γ → K) (P : MvPolynomial (Option γ) ℤ) :
    aeval c P = ((optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom).eval (c none) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem evalEqLeadingCoeff {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : Polynomial K) (x : K)
    (S : Finset K) (hS : p.roots.toFinset ⊆ S) :
    p.eval x = p.leadingCoeff * ∏ b ∈ S, (x - b) ^ p.roots.count b := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_multiset_map_count p.roots (fun b => x - b)]
  congr 1
  refine Finset.prod_subset hS fun b _ hb => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hb
  simp [hb]

theorem liftCondition_39 : LiftCondition_75 := by
  intro G G' hL hS hR E _ g γ _ c f hc hf rEqZero hfsImpl
  classical
  have hG := hL.1
  obtain ⟨phiInProof_4, toSInProof, -, -, hQ, -⟩ := hS
  obtain ⟨A, B, hA, hB, hBDistinct, hAB⟩ := hQ E g (Option γ) c f hc hfsImpl hf
  set L := gen (c ∘ some)
  let ψ : MvPolynomial γ ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun i => ⟨c (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hψ : ∀ q, algebraMap L E.K (ψ q) = aeval (c ∘ some) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C n => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ψ]
  have hw : ∀ l, AlgOfSize (G g) E.y ((c ∘ some) l) := fun l => algOfSize (hG.valuationStrictBound_2 g).le (hc.2.2 (some l))
  have key : ∀ P : MvPolynomial (Option γ) ℤ, Bounded (G g) P → aeval c P ≠ 0 →
      ∃ p : Polynomial E.K, p.eval (c none) = aeval c P ∧ p ≠ 0 ∧ p.natDegree ≤ G g ∧
        AlgOfSize (G (G g)) E.y p.leadingCoeff ∧ p.leadingCoeff ∈ L ∧
        ∀ b ∈ p.roots, AlgOfSize (G (G (G g))) E.y b ∧ IsAlgebraic L b := by
    intro P hP hP0
    have hPb := MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof hP
    set q := (optionEquivLeft ℤ γ P).map ψ
    have hmapImpl : q.map (algebraMap L E.K) = (optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext hψ
    have hcoeff : ∀ k, (q.map (algebraMap L E.K)).coeff k = aeval (c ∘ some) ((optionEquivLeft ℤ γ P).coeff k) := by
      intro k
      rw [hmapImpl, Polynomial.coeff_map]
      rfl
    have hsize : ∀ k, AlgOfSize (G (G g)) E.y ((q.map (algebraMap L E.K)).coeff k) := by
      intro k
      refine (toSInProof E (G g) γ).1 (c ∘ some) _ hw ⟨_, 1, hPb.2 k, ?_, by simp, by rw [hcoeff]; simp⟩
      simpa using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := γ) (g := G g) (m := 1) (by simp [Nat.one_le_two_pow])
    have logHeightLeFinrank : (q.map (algebraMap L E.K)).eval (c none) = aeval c P := by
      rw [hmapImpl, aevalEqOptionEquivLeft_6]
    have hp0 : q.map (algebraMap L E.K) ≠ 0 := fun h => hP0 (by rw [← logHeightLeFinrank, h, Polynomial.eval_zero])
    have hdegImpl : (q.map (algebraMap L E.K)).natDegree ≤ G g :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_map_le.trans hPb.1)
    refine ⟨q.map (algebraMap L E.K), logHeightLeFinrank, hp0, hdegImpl, hsize _, ?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
      exact (q.coeff _).2
    · have oneLeExpExp := (Polynomial.mem_roots hp0).1 hb
      exact hR E (G (G g)) _ b (hc.1.trans ((hG.valuationStrictBound_2 g).le.trans (hG.valuationStrictBound_2 _).le)) hp0
        (hdegImpl.trans (hG.valuationStrictBound_2 _).le) hsize oneLeExpExp
    · refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hp0).1 hb
  have hADistinct_2 : aeval c A ≠ 0 := by rw [← hAB]; exact mul_ne_zero hBDistinct rEqZero
  obtain ⟨pAImpl, mvPowerSeriesCoeff, hSubmoduleSubfieldKey, dA, submoduleSubfield_3, hSubmoduleSubfieldKey_2, submoduleValuationSubring⟩ := key A hA hADistinct_2
  obtain ⟨pB, polynomialAlgebraicNumbers, constantZeroInProof_6, dBImpl, linearIndependentInProof_56, hConstantZeroKey, arithmeticConstantTuple⟩ := key B hB hBDistinct
  set x := c none
  set R := pAImpl.roots.toFinset ∪ pB.roots.toFinset
  have hNeInProof : ∀ b ∈ R, x - b ≠ 0 := by
    intro b hb h
    rw [sub_eq_zero] at h
    rcases Finset.mem_union.1 hb with hb | hb
    · have oneLeExpExp := (Polynomial.mem_roots hSubmoduleSubfieldKey).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, mvPowerSeriesCoeff] at oneLeExpExp
      exact hADistinct_2 oneLeExpExp
    · have oneLeExpExp := (Polynomial.mem_roots constantZeroInProof_6).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, polynomialAlgebraicNumbers] at oneLeExpExp
      exact hBDistinct oneLeExpExp
  have hcountImpl : ∀ p : Polynomial E.K, p.natDegree ≤ G g → ∀ b, p.roots.count b ≤ G g := fun p hp b =>
    (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans hp)
  have hcard : ∀ p : Polynomial E.K, p.natDegree ≤ G g → p.roots.toFinset.card ≤ G g := fun p hp =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp)
  refine ⟨pAImpl.leadingCoeff * pB.leadingCoeff⁻¹, R, fun b => (pAImpl.roots.count b : ℤ) - pB.roots.count b, ?_,
    ⟨?_, fun b hb => ?_⟩, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have hf' : f = aeval c A / aeval c B := eq_div_of_mul_eq hBDistinct (by rw [mul_comm]; exact hAB)
    rw [hf', ← mvPowerSeriesCoeff, ← polynomialAlgebraicNumbers, evalEqLeadingCoeff pAImpl x R Finset.subset_union_left,
      evalEqLeadingCoeff pB x R Finset.subset_union_right, mul_div_mul_comm, div_eq_mul_inv pAImpl.leadingCoeff,
      ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [zpow_sub₀ (hNeInProof b hb), zpow_natCast, zpow_natCast]
  · calc R.card ≤ pAImpl.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ G g + G g := add_le_add (hcard pAImpl dA) (hcard pB dBImpl)
      _ ≤ G' g := hL.le (hG.add_memInProof (i := 1) le_rfl le_rfl) (by norm_num)
  · have heightLeFinrank : AlgOfSize (G (G (G g))) E.y b := by
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (submoduleValuationSubring b (Multiset.mem_toFinset.1 hb)).1
      · exact (arithmeticConstantTuple b (Multiset.mem_toFinset.1 hb)).1
    exact algOfSize (hL.le (i := 3) le_rfl (by norm_num)) heightLeFinrank
  · have hinv := (phiInProof_4 E _ _ _ linearIndependentInProof_56 linearIndependentInProof_56).2.2.2.1
    have hlead := algOfSize (hG.valuationStrictBound_2 _).le submoduleSubfield_3
    exact algOfSize (hL.le (i := 4) le_rfl (by norm_num)) (phiInProof_4 E _ _ _ hlead hinv).2.1
  · exact isAlgebraic_algebraMap (⟨_, mul_mem hSubmoduleSubfieldKey_2 (inv_mem hConstantZeroKey)⟩ : L)
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact (submoduleValuationSubring b (Multiset.mem_toFinset.1 hb)).2
    · exact (arithmeticConstantTuple b (Multiset.mem_toFinset.1 hb)).2
  · have h1 := hcountImpl pAImpl dA b
    have h2 := hcountImpl pB dBImpl b
    have h3 : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
    simp only
    omega

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
