import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree
import P.NumberFieldHouses.HouseAndTraceBounds.FinProdFinEquivDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset ProdFinsetSumIndexSdiffEmptyTheory

variable {r k : ℕ}

private def UnivFilterCondition_4 (I : Finset (Fin (r * k))) : Prop := univFilter_14 (k := k) (finProdFinEquivInProof I) = I

private instance : DecidablePred (UnivFilterCondition_4 (r := r) (k := k)) := fun _ => decEq _ _

private theorem UnivFilterCondition_4.eq {I I' : Finset (Fin (r * k))} (hI : UnivFilterCondition_4 I) (hI' : UnivFilterCondition_4 I')
    (h : finProdFinEquivInProof I = finProdFinEquivInProof I') : I = I' :=
  hI.symm.trans ((congrArg (univFilter_14 (k := k)) h).trans hI')

private theorem kBound_21 {m : ℕ} (hm : m ≤ k) (I : CardCarrier_2 m (r * k)) (i : Fin r) :
    finProdFinEquivInProof I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (finProdFinEquivInProof I.1)
  rw [degreeEqCard] at h1
  have := I.2.2
  omega

private theorem cardDegree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (univFilter_14 (k := k) μ).card = μ.degree := by
  rw [← degreeEqCard, univFilter_13 hμ]

private def matrixInProof_436 {R : Type} [CommRing R] (m : ℕ) :
    Matrix (CardCarrier_2 m (r * k)) (CardCarrier_2 m (r * k)) R := fun I I' =>
  if UnivFilterCondition_4 I.1 then (if finProdFinEquivInProof I'.1 = finProdFinEquivInProof I.1 then 1 else 0) else if I' = I then 1 else 0

private theorem matrixInProof_899 {R : Type} [CommRing R] (m : ℕ) :
    (matrixInProof_436 (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : CardCarrier_2 m (r * k), ¬UnivFilterCondition_4 I.1 → ∀ I' : CardCarrier_2 m (r * k), UnivFilterCondition_4 I'.1 →
      matrixInProof_436 (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold matrixInProof_436
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => UnivFilterCondition_4 I.1) hz]
  have h1 : Matrix.toSquareBlockProp (matrixInProof_436 (R := R) (r := r) (k := k) m)
      (fun I => UnivFilterCondition_4 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixInProof_436
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (UnivFilterCondition_4.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (matrixInProof_436 (R := R) (r := r) (k := k) m)
      (fun I => ¬UnivFilterCondition_4 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixInProof_436
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]

private def cardInProof_113 (m : ℕ) (I : CardCarrier_2 m (r * k)) : ℕ :=
  (if UnivFilterCondition_4 I.1 then m else 0) + I.1.card

private def cardEquivFin (m : ℕ) (I : CardCarrier_2 m (r * k)) : ℕ :=
  (Fintype.equivFin (CardCarrier_2 m (r * k)) I : ℕ) + Fintype.card (CardCarrier_2 m (r * k)) * cardInProof_113 m I

private theorem equivFinCardCarrierLt {m : ℕ} {I I' : CardCarrier_2 m (r * k)}
    (h : cardInProof_113 m I < cardInProof_113 m I') : cardEquivFin m I < cardEquivFin m I' := by
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (CardCarrier_2 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold cardEquivFin
  omega

private theorem cardBound_233 {m : ℕ} {I I' : CardCarrier_2 m (r * k)}
    (h : cardEquivFin m I < cardEquivFin m I') : cardInProof_113 m I ≤ cardInProof_113 m I' :=
  not_lt.1 fun hc => absurd h (not_lt.2 (equivFinCardCarrierLt hc).le)

private theorem injectiveInProof_71 {m : ℕ} :
    Function.Injective (cardEquivFin (r := r) (k := k) m) := by
  have hN : ∀ I : CardCarrier_2 m (r * k), cardEquivFin m I % Fintype.card (CardCarrier_2 m (r * k)) =
      (Fintype.equivFin (CardCarrier_2 m (r * k)) I : ℕ) := fun I => by
    rw [cardEquivFin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))

private theorem cardStrictBound_16 {m : ℕ} {I : CardCarrier_2 m (r * k)} (hI : ¬UnivFilterCondition_4 I.1) :
    cardEquivFin m I < Fintype.card (CardCarrier_2 m (r * k)) * m := by
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 : Fintype.card (CardCarrier_2 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (CardCarrier_2 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold cardEquivFin cardInProof_113
  rw [if_neg hI, zero_add]
  omega

private theorem cardBound_295 {m : ℕ} {I : CardCarrier_2 m (r * k)} (hI : UnivFilterCondition_4 I.1) :
    Fintype.card (CardCarrier_2 m (r * k)) * m ≤ cardEquivFin m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (CardCarrier_2 m (r * k))) (Nat.le_add_right m I.1.card)
  unfold cardEquivFin cardInProof_113
  rw [if_pos hI]
  omega

private theorem cardBound_307 {m : ℕ} {I I' : CardCarrier_2 m (r * k)} (hI : UnivFilterCondition_4 I.1)
    (h : cardEquivFin m I < cardEquivFin m I') : UnivFilterCondition_4 I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := cardBound_233 h
  unfold cardInProof_113 at hl
  rw [if_pos hI] at hl
  by_cases hI' : UnivFilterCondition_4 I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega

private theorem cardBound_131 {m : ℕ} {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilterCondition_4 I.1)
    (hI' : ¬UnivFilterCondition_4 I'.1) (h : cardEquivFin m I < cardEquivFin m I') : I.1.card ≤ I'.1.card := by
  have hl := cardBound_233 h
  unfold cardInProof_113 at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl

private theorem monomialIdentity_9 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (finProdFinEquivInProof J) (if J = a then x else 0) = if J = a then monomial (finProdFinEquivInProof a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def arithmeticAllDegreesForm_46 (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)

private theorem valueEqZero_406 {I I₀ : Finset (Fin (r * k))} (h : finProdFinEquivInProof I₀ = finProdFinEquivInProof I) :
    mvPolynomialInProof_114 (arithmeticAllDegreesForm_46 I I₀) = 0 := by
  simp only [mvPolynomialInProof_114, arithmeticAllDegreesForm_46, map_sub, sum_sub_distrib, monomialIdentity_9, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem phaseIdentity {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) :
    mvPolynomialInProof_106 s (arithmeticAllDegreesForm_46 I I₀) I' =
      phaseInProof (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        phaseInProof (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [mvPolynomialInProof_106, arithmeticAllDegreesForm_46, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem mvPolynomialEqPhase {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) :
    mvPolynomialInProof_106 s (fun J => if J = I then 1 else 0) I' =
      phaseInProof (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [mvPolynomialInProof_106, apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem phaseEqOne_3 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : phaseInProof x I I = 1 := by
  simp [phaseInProof]

private theorem phaseEqZero {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : phaseInProof x I J = 0 := by
  simp [phaseInProof, h]

private def supportCoeff_20 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = univFilter_14 α then P.coeff α else 0

private theorem supportCoeff_14 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    mvPolynomialInProof_114 (supportCoeff_20 (k := k) P) = P := by
  simp only [mvPolynomialInProof_114, supportCoeff_20, map_sum, monomialIdentity_9]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [univFilter_13 (hP α hα)]

private theorem supportCoeff_18 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    ExpCardCondition ℓ (supportCoeff_20 (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = univFilter_14 α
  · obtain ⟨α, hα, rfl⟩ := h
    have hvalImpl : supportCoeff_20 (k := k) P (univFilter_14 α) = P.coeff α := by
      rw [supportCoeff_20, sum_eq_single α]
      · simp
      · intro β hβ hNeInProof
        rw [ite_eq_right]
        intro heq
        apply hNeInProof
        rw [← univFilter_13 (k := k) (hP β hβ), ← heq, univFilter_13 (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [hvalImpl, cardDegree (hP α hα)]
    exact hle α
  · have hvalImpl : supportCoeff_20 (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [hvalImpl, Int.cast_zero, abs_zero, zero_mul]
    exact hB

private theorem constantCoeffEqAeval {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (mvPolynomialInProof_25 s P) = aeval s P := by
  unfold mvPolynomialInProof_25
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

section SubgroupCoreConditionCondition
variable {F : Type} [Field F]

private theorem phaseEqCardCarrier {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : UnivFilterCondition_4 I.1) :
    phaseInProof_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixInProof_436 m) I c =
      ∑ I' : CardCarrier_2 m (r * k), if finProdFinEquivInProof I'.1 = finProdFinEquivInProof I.1 then mvPolynomialInProof_106 s c I'.1 else 0 := by
  unfold phaseInProof_6 matrixInProof_436
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl

private theorem finProdFinEquivEqAeval {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : UnivFilterCondition_4 I.1) :
    phaseInProof_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixInProof_436 m) I c =
      (mvPolynomialInProof_25 s (mvPolynomialInProof_114 c)).coeff (finProdFinEquivInProof I.1) := by
  rw [phaseEqCardCarrier s c hI, mvPolynomialEqMonomial, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if finProdFinEquivInProof I'.1 = finProdFinEquivInProof I.1 then mvPolynomialInProof_106 s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := degreeEqCard (k := k) I'.1
    rw [h, degreeEqCard] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]

private theorem finProdFinEquivIdentity_3 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : ¬UnivFilterCondition_4 I.1) :
    phaseInProof_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixInProof_436 m) I c =
      mvPolynomialInProof_106 s c I.1 := by
  unfold phaseInProof_6 matrixInProof_436
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem phaseIdentity_5 {m : ℕ} (s : Fin r → 𝓞 F) {I I' : CardCarrier_2 m (r * k)}
    (hI : UnivFilterCondition_4 I.1) (hI' : UnivFilterCondition_4 I'.1) (hc : I.1.card ≤ I'.1.card) :
    phaseInProof_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixInProof_436 m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [phaseEqCardCarrier s _ hI', sum_eq_single I]
  · simp only [mvPolynomialEqPhase, phaseEqOne_3]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : CardCarrier_2 m (r * k) => finProdFinEquivInProof I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (UnivFilterCondition_4.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : finProdFinEquivInProof b.1 = finProdFinEquivInProof I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, mvPolynomialEqPhase, phaseEqZero]
    intro hs
    have h1 := degreeEqCard (k := k) b.1
    rw [ht, degreeEqCard] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h

end SubgroupCoreConditionCondition

theorem hkConstantCoeff : NumberFieldFinProdFinEquivCondition := by
  intro F _ _ r m k s ℓ H T hm hmkImpl hflatImpl
  refine ⟨{
    g := matrixInProof_436 m
    unit := by rw [matrixInProof_899]; exact isUnit_one
    adapted := ?_
    rank := cardEquivFin m
    rank_inj := injectiveInProof_71
    cut := Fintype.card (CardCarrier_2 m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold matrixInProof_436 at h
    by_cases hI : UnivFilterCondition_4 I.1
    · rw [if_pos hI] at h
      by_cases ht : finProdFinEquivInProof I'.1 = finProdFinEquivInProof I.1
      · rw [← degreeEqCard (k := k) I'.1, ht, degreeEqCard]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : UnivFilterCondition_4 I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0,
        fun h => absurd h (not_lt.2 (cardBound_295 hI)), ?_, ?_, ?_⟩
      · rw [phaseIdentity_5 s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := cardBound_307 hI hlt
        rw [phaseIdentity_5 s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases hJImpl : J = I.1
        · rw [if_pos hJImpl, if_pos (congrArg Finset.card hJImpl)]
          simp
        · rw [if_neg hJImpl, abs_zero]
          split_ifs <;> norm_num
    · have placeInProof_30 : finProdFinEquivInProof (univFilter_14 (k := k) (finProdFinEquivInProof I.1)) = finProdFinEquivInProof I.1 :=
        univFilter_13 (kBound_21 hmkImpl I)
      have hNeInProof : I.1 ≠ univFilter_14 (finProdFinEquivInProof I.1) := fun h => hI h.symm
      have hcard : (univFilter_14 (k := k) (finProdFinEquivInProof I.1)).card = I.1.card := by
        rw [← degreeEqCard, placeInProof_30, degreeEqCard]
      have hUnivFilterEqBy : UnivFilterCondition_4 (univFilter_14 (k := k) (finProdFinEquivInProof I.1)) := by
        unfold UnivFilterCondition_4
        rw [placeInProof_30]
      have hvalImpl : valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (arithmeticAllDegreesForm_46 I.1 (univFilter_14 (finProdFinEquivInProof I.1))) = 0 := by
        rw [valueEqAeval_2, valueEqZero_406 placeInProof_30, map_zero]
      refine ⟨arithmeticAllDegreesForm_46 I.1 (univFilter_14 (finProdFinEquivInProof I.1)), fun _ => hvalImpl, ?_, ?_, ?_⟩
      · rw [finProdFinEquivIdentity_3 s _ hI, phaseIdentity, phaseEqOne_3,
          phaseEqZero _ (fun hs => hNeInProof (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : UnivFilterCondition_4 I'.1
        · rw [finProdFinEquivEqAeval s _ hI', valueEqZero_406 placeInProof_30]
          simp [mvPolynomialInProof_25]
        · have hc := cardBound_131 hI hI' hlt
          rw [finProdFinEquivIdentity_3 s _ hI', phaseIdentity, phaseEqZero,
            phaseEqZero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hUnivFilterEqBy)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [arithmeticAllDegreesForm_46, if_pos rfl, if_neg hNeInProof, if_pos rfl]
          norm_num
        · by_cases h2 : J = univFilter_14 (finProdFinEquivInProof I.1)
          · subst h2
            rw [arithmeticAllDegreesForm_46, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [arithmeticAllDegreesForm_46, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := hflatImpl x hx
    have coneInProof_46 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := supportCoeff_14 coneInProof_46
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨supportCoeff_20 P, ?_, ?_, supportCoeff_18 coneInProof_46 hB hle.2⟩
    · rw [valueEqAeval_2, hdiag, ← constantCoeffEqAeval, constantCoeff_eq,
        hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I hCutEqMin
      have hI : UnivFilterCondition_4 I.1 := by
        by_contra h
        exact absurd hCutEqMin (not_le.2 (cardStrictBound_16 h))
      rw [finProdFinEquivEqAeval s _ hI, hdiag, hP _ (by rw [degreeEqCard]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := degreeEqCard (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega

theorem germInProof_2 : NumberFieldFinProdFinEquivCondition := hkConstantCoeff

end Arithmetic.AllDegreesForm
