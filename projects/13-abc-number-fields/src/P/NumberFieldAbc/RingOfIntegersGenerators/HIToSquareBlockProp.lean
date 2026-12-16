import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree
import P.NumberFieldAbc.RingOfIntegersGenerators.FinProdFinEquivDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset ProdFinsetSumIndexSdiffEmptyTheory

variable {r k : ℕ}

private def UnivFilterCondition_4 (I : Finset (Fin (r * k))) : Prop := univFilter_14 (k := k) (finProdFinEquivInProof I) = I

private instance : DecidablePred (UnivFilterCondition_4 (r := r) (k := k)) := fun _ => decEq _ _

private theorem kBound_12 {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ addSubmonoidIffCoeff r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (degreeIff_2.1 h).2).le.trans hm

private theorem cardDegree {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (univFilter_14 (k := k) μ).card = μ.degree := by
  rw [← degreeEqCard, univFilter_13 hμ]

private theorem unfoldInProof_21 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    UnivFilterCondition_4 (univFilter_14 (k := k) μ) := by
  unfold UnivFilterCondition_4
  rw [univFilter_13 hμ]

private def toFunInvFun_13 {m : ℕ} (hm : m ≤ k) :
    {I : CardCarrier_2 m (r * k) // UnivFilterCondition_4 I.1} ≃ {μ // μ ∈ addSubmonoidIffCoeff r m} where
  toFun I := ⟨finProdFinEquivInProof I.1.1, degreeIffMem I.1⟩
  invFun μ := ⟨⟨univFilter_14 μ.1, by
    rw [cardDegree (kBound_12 hm μ.2)]
    exact degreeIff_2.1 μ.2⟩, unfoldInProof_21 (kBound_12 hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (univFilter_13 (kBound_12 hm μ.2))

private def matrixInProof_436 {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (CardCarrier_2 m (r * k)) (CardCarrier_2 m (r * k)) R := fun I I' =>
  if UnivFilterCondition_4 I.1 then aevalMonomial Φ (finProdFinEquivInProof I.1) (finProdFinEquivInProof I'.1) else if I' = I then 1 else 0

private theorem isUnitMatrix_10 {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : ConstantCoeffMvPolynomialCondition m Φ G) :
    IsUnit (matrixInProof_436 (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => UnivFilterCondition_4 I.1) (fun I hI I' hI' => by
    simp only [matrixInProof_436, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (matrixInProof_436 (k := k) m Φ) (fun I => ¬UnivFilterCondition_4 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixInProof_436
    rw [ite_eq_right I.2]
    by_cases hIooIdentity : I = I'
    · subst hIooIdentity
      simp
    · rw [ite_eq_right hIooIdentity, ite_eq_right (fun h => hIooIdentity (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ addSubmonoidIffCoeff r m} {μ // μ ∈ addSubmonoidIffCoeff r m} R := fun μ ν =>
    aevalMonomial Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ addSubmonoidIffCoeff r m} {μ // μ ∈ addSubmonoidIffCoeff r m} R := fun μ ν =>
    aevalMonomial G μ.1 ν.1
  have hOneBound_24 : Matrix.toSquareBlockProp (matrixInProof_436 (k := k) m Φ) (fun I => UnivFilterCondition_4 I.1) =
      A.submatrix (toFunInvFun_13 hm) (toFunInvFun_13 hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold matrixInProof_436
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact degreeAeval hG ν.1 0 (by
        rw [map_zero]
        exact (degreeIff_2.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (degreeIff_2.1 μ.2).2
    rw [aevalEqCoeff_6 hΦ hT (degreeIff_2.1 μ.2).2, coeff_monomial, ← sum_coe_sort (addSubmonoidIffCoeff r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ addSubmonoidIffCoeff r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * aevalMonomial Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, hOneBound_24, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def cardEquivFin {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : CardCarrier_2 m (r * k)) : ℕ :=
  if UnivFilterCondition_4 I.1 then m * Fintype.card (CardCarrier_2 m (r * k)) + ρ (finProdFinEquivInProof I.1)
  else
    (Fintype.equivFin (CardCarrier_2 m (r * k)) I : ℕ) + Fintype.card (CardCarrier_2 m (r * k)) * I.1.card

private theorem cardStrictBound_9 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardCarrier_2 m (r * k)}
    (hI : ¬UnivFilterCondition_4 I.1) : cardEquivFin ρ I < m * Fintype.card (CardCarrier_2 m (r * k)) := by
  simp only [cardEquivFin, ite_eq_right hI]
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 : Fintype.card (CardCarrier_2 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (CardCarrier_2 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem cardBound_154 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardCarrier_2 m (r * k)}
    (hI : UnivFilterCondition_4 I.1) : m * Fintype.card (CardCarrier_2 m (r * k)) ≤ cardEquivFin ρ I := by
  simp only [cardEquivFin, ite_eq_left hI]
  omega

private theorem iteEqRightHILt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilterCondition_4 I.1) (hI' : ¬UnivFilterCondition_4 I'.1)
    (h : I.1.card < I'.1.card) :
    cardEquivFin ρ I < cardEquivFin ρ I' := by
  simp only [cardEquivFin, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (CardCarrier_2 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (CardCarrier_2 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem cardBound_131 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardCarrier_2 m (r * k)} (hI : ¬UnivFilterCondition_4 I.1) (hI' : ¬UnivFilterCondition_4 I'.1)
    (h : cardEquivFin ρ I < cardEquivFin ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (iteEqRightHILt ρ hI' hI hc).le)

private theorem injectiveInProof_71 {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (addSubmonoidIffCoeff r m)) :
    Function.Injective (cardEquivFin (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : UnivFilterCondition_4 I.1 <;> by_cases hI' : UnivFilterCondition_4 I'.1
  · simp only [cardEquivFin, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (degreeIffMem I) (degreeIffMem I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg univFilter_14 this).trans hI'))
  · have := cardStrictBound_9 ρ hI'
    have := cardBound_154 ρ hI
    omega
  · have := cardStrictBound_9 ρ hI
    have := cardBound_154 ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (iteEqRightHILt ρ hI hI' hc).ne
    · simp only [cardEquivFin, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (iteEqRightHILt ρ hI' hI hc).ne'

private theorem monomialIdentity_9 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (finProdFinEquivInProof J) (if J = a then x else 0) = if J = a then monomial (finProdFinEquivInProof a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def arithmeticAllDegreesForm_46 (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem valueEqZero_406 (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : finProdFinEquivInProof I₀ = finProdFinEquivInProof I) :
    mvPolynomialInProof_114 (arithmeticAllDegreesForm_46 N I I₀) = 0 := by
  simp only [mvPolynomialInProof_114, arithmeticAllDegreesForm_46, map_sub, sum_sub_distrib, monomialIdentity_9, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem phaseIdentity {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    mvPolynomialInProof_106 s (arithmeticAllDegreesForm_46 N I I₀) I' =
      N * phaseInProof (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * phaseInProof (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [mvPolynomialInProof_106, arithmeticAllDegreesForm_46, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem phaseEqOne_3 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    phaseInProof x I I = 1 := by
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

section SubgroupCoreConditionCondition
variable {F : Type} [Field F]

private theorem finProdFinEquivEqAeval {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : CardCarrier_2 m (r * k)} (hI : UnivFilterCondition_4 I.1) :
    phaseInProof_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixInProof_436 m Φ) I c =
      (aeval Φ (mvPolynomialInProof_25 s (mvPolynomialInProof_114 c))).coeff (finProdFinEquivInProof I.1) := by
  rw [aevalEqAevalMonomial s hΦ c hc (by rw [degreeEqCard]; exact I.2.2)]
  unfold phaseInProof_6 matrixInProof_436
  simp only [hI, ite_true]
  rfl

private theorem finProdFinEquivIdentity_3 {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardCarrier_2 m (r * k)} (hI : ¬UnivFilterCondition_4 I.1) :
    phaseInProof_6 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixInProof_436 m Φ) I c =
      mvPolynomialInProof_106 s c I.1 := by
  unfold phaseInProof_6 matrixInProof_436
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end SubgroupCoreConditionCondition

theorem hkConstantCoeff : NumberFieldFinProdFinEquivCondition := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨submoduleSubmodule_2⟩
  obtain ⟨G, hG⟩ := submoduleSubmodule_2.inv
  have hΦ : ∀ i, constantCoeff (submoduleSubmodule_2.Φ i) = 0 := fun i => (hG.1 i).1
  have hH0 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : CardCarrier_2 m (r * k), ∀ i, finProdFinEquivInProof I.1 i ≤ k :=
    fun I => kBound_12 hm (degreeIffMem I)
  have hwt : ∀ I : CardCarrier_2 m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := matrixInProof_436 m submoduleSubmodule_2.Φ
    unit := isUnitMatrix_10 hm hG
    adapted := ?_
    rank := cardEquivFin submoduleSubmodule_2.rank
    rank_inj := injectiveInProof_71 submoduleSubmodule_2.rank_inj
    step := fun I => if UnivFilterCondition_4 I.1 then submoduleSubmodule_2.step (finProdFinEquivInProof I.1) else 1
    finsuppDistinct := ?_
    wt := fun I => if UnivFilterCondition_4 I.1 then submoduleSubmodule_2.wt (finProdFinEquivInProof I.1) else ℓ * I.1.card
    eNNRealLeMul := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold matrixInProof_436 at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (aevalMonomialEqZero hΦ (by rw [degreeEqCard, degreeEqCard]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact submoduleSubmodule_2.finsuppDistinct _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp hH0
  · intro I
    split_ifs
    · exact submoduleSubmodule_2.eNNRealLeMul _ (degreeIffMem I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : UnivFilterCondition_4 I.1
    · obtain ⟨P, hP, hcoImpl, hzeroImpl, hle⟩ := submoduleSubmodule_2.shift (finProdFinEquivInProof I.1) (degreeIffMem I) N
      have coneInProof_46 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := supportCoeff_14 coneInProof_46
      have hvalImpl : valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (supportCoeff_20 P) = 0 := by
        rw [valueEqAeval_2, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨supportCoeff_20 P, hvalImpl, ?_, ?_, ?_⟩
      · rw [finProdFinEquivEqAeval s hΦ _ hvalImpl hI, hdiag, hcoImpl]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : UnivFilterCondition_4 I'.1
        · rw [finProdFinEquivEqAeval s hΦ _ hvalImpl hI', hdiag]
          refine hzeroImpl _ (degreeIffMem I') ?_
          simp only [cardEquivFin, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((cardStrictBound_9 _ hI').le.trans (cardBound_154 _ hI)))
      · refine supportCoeff_18 coneInProof_46 (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have placeInProof_30 : finProdFinEquivInProof (univFilter_14 (k := k) (finProdFinEquivInProof I.1)) = finProdFinEquivInProof I.1 :=
        univFilter_13 (hbound I)
      have hNeInProof : I.1 ≠ univFilter_14 (finProdFinEquivInProof I.1) := fun h => hI h.symm
      have hcard : (univFilter_14 (k := k) (finProdFinEquivInProof I.1)).card = I.1.card := by
        rw [← degreeEqCard, placeInProof_30, degreeEqCard]
      have hUnivFilterEqBy : UnivFilterCondition_4 (univFilter_14 (k := k) (finProdFinEquivInProof I.1)) := by
        unfold UnivFilterCondition_4
        rw [placeInProof_30]
      have hvalImpl : valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (arithmeticAllDegreesForm_46 N I.1 (univFilter_14 (finProdFinEquivInProof I.1))) = 0 := by
        rw [valueEqAeval_2, valueEqZero_406 N placeInProof_30, map_zero]
      refine ⟨arithmeticAllDegreesForm_46 N I.1 (univFilter_14 (finProdFinEquivInProof I.1)), hvalImpl, ?_, ?_, ?_⟩
      · rw [finProdFinEquivIdentity_3 s submoduleSubmodule_2.Φ _ hI, phaseIdentity, phaseEqOne_3,
          phaseEqZero _ (fun hs => hNeInProof (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : UnivFilterCondition_4 I'.1
        · rw [finProdFinEquivEqAeval s hΦ _ hvalImpl hI', valueEqZero_406 N placeInProof_30]
          simp [mvPolynomialInProof_25]
        · have hc := cardBound_131 submoduleSubmodule_2.rank hI hI' hlt
          rw [finProdFinEquivIdentity_3 s submoduleSubmodule_2.Φ _ hI', phaseIdentity, phaseEqZero,
            phaseEqZero, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hUnivFilterEqBy)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [arithmeticAllDegreesForm_46, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right hNeInProof, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = univFilter_14 (finProdFinEquivInProof I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : CardCarrier_2 m (r * k) => UnivFilterCondition_4 I.1)]
    have hoff : ∑ I : {I : CardCarrier_2 m (r * k) // ¬UnivFilterCondition_4 I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if UnivFilterCondition_4 I.1.1 then submoduleSubmodule_2.wt (finProdFinEquivInProof I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (toFunInvFun_13 hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ submoduleSubmodule_2.total
    rw [← sum_coe_sort (addSubmonoidIffCoeff r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := kBound_12 hm μ.2
    simp [toFunInvFun_13, unfoldInProof_21 hμ, univFilter_13 hμ, cardDegree hμ]

theorem germInProof_2 : NumberFieldFinProdFinEquivCondition := hkConstantCoeff

end Arithmetic.AllDegreesForm
