import P.BombieriLangHeights.GeneralTypeModels.ValuationBound
import P.BombieriLangHeights.GeneralTypeModels.DerivationIntermediateField
import P.BombieriLangHeights.GeneralTypeModels.HfHU

noncomputable section

namespace Arithmetic.LogarithmicHeights

open IntermediateField MvPolynomial HeightTransfer ProjectiveHeights

variable {M r : ℕ} (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

open Classical in
def finInf (O : ValuationSubring X.K) : ℕ :=
  if (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, AevalCondition X O b ∧ subalgebraMvPolynomial X B O b then 1 else 0

theorem finInfEqOne {O : ValuationSubring X.K}
    (h : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, AevalCondition X O b ∧ subalgebraMvPolynomial X B O b) : finInf X B O = 1 := by
  unfold finInf
  split_ifs
  rfl

theorem finInfEqZero_2 {O : ValuationSubring X.K}
    (h : ¬((∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, AevalCondition X O b ∧ subalgebraMvPolynomial X B O b)) : finInf X B O = 0 := by
  unfold finInf
  split_ifs
  rfl

theorem matrixIdentity_1084 {O : ValuationSubring X.K} (w : Fin X.n → O) :
    (Matrix.of fun i j => derivationIntermediateField X i (w j : X.K)).det = arithmeticEqMvPolynomial (fun j => X.D j) fun l => (w l : X.K) := by
  rw [← Matrix.det_transpose]
  rfl

theorem valuationEqOne_44 {K : Type} [Field K] {O : ValuationSubring K} {y : K} (hy : y ≠ 0)
    (h₁ : y ∈ O) (h₂ : y⁻¹ ∈ O) : O.valuation y = 1 := by
  have hNeInProof : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h₂' := (O.valuation_le_one_iff _).2 h₂
  rw [map_inv₀] at h₂'
  exact le_antisymm ((O.valuation_le_one_iff _).2 h₁) ((inv_le_one₀ (zero_lt_iff.2 hNeInProof)).1 h₂')

theorem exists_etaleChart {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O) :
    ∃ b, AevalCondition X O b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (X.x i))
    Finset.univ_nonempty
  have hb0Impl : O.valuation (X.x b) ≠ 0 := by
    intro h0
    have h1 := hb 0 (Finset.mem_univ _)
    rw [h0, X.one, map_one] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨b, hO, fun h => hb0Impl (by rw [h, map_zero]), fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 hb0Impl)).2 (hb i (Finset.mem_univ _))

theorem finInf_8 {m : ℕ} {f : X.K} (hf : ∀ O b, AevalCondition X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation f ≤ O.valuation (X.addLeCard u) ^ m ∧ (subalgebraMvPolynomial X B O b → ∀ l, O.valuation (u l) = 1)) :
    ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m f := by
  classical
  intro O _ hk π hπ
  have hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := fun q => by simpa using oMembership_12 X hk q
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, AevalCondition X O b ∧ subalgebraMvPolynomial X B O b
  · obtain ⟨b, hinImpl, hoff⟩ := hμ hO
    obtain ⟨u, -, hfu, hU⟩ := hf O b hinImpl
    have hvImpl : O.valuation (X.addLeCard u) = O.valuation (arithmeticEqMvPolynomial (fun j => X.D j) u) :=
      valuationIdentity_71 O _ (hU hoff)
    refine ⟨fun l => ⟨u l, (O.valuation_le_one_iff _).1 (hU hoff l).le⟩, ?_⟩
    rw [matrixIdentity_1084, finInfEqOne X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, ← hvImpl]
    exact hfu
  · obtain ⟨b, hinImpl⟩ := exists_etaleChart X hO
    obtain ⟨u, hu0, hfu, -⟩ := hf O b hinImpl
    obtain ⟨w, hw, hwv⟩ := valuationBound_69 O (fun j => X.D j) hπ hu0
    refine ⟨fun l => ⟨w l, hw l⟩, ?_⟩
    rw [matrixIdentity_1084, finInfEqZero_2 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow]
    calc O.valuation f * O.valuation (π : X.K) ^ m ≤ O.valuation (X.addLeCard u) ^ m * O.valuation (π : X.K) ^ m :=
          mul_le_mul_left hfu _
      _ = (O.valuation (π : X.K) * O.valuation (X.addLeCard u)) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left' hwv m

theorem isDiscreteValuationRingExists_4 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m g) : X.WittVectorMvPolynomialCondition B m 0 g := by
  classical
  intro O b hO hb hi
  have isDiscreteValuationRingComap_4 := isDiscreteValuationRingInProof_4 X hn hO
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hValueNeZero : (π : X.K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hq : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := hO.1
  obtain ⟨w, hw⟩ := h O isDiscreteValuationRingComap_4 (algebraMapMemO_6 X hq) π hπ
  rw [matrixIdentity_1084] at hw
  have hJImpl : arithmeticEqMvPolynomial (fun j => X.D j) (fun l => (w l : X.K)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hm.ne'] at hw
    apply hg
    have h1 : g * (π : X.K) ^ (m - m ⌈/⌉ finInf X B O) = 0 := (Valuation.zero_iff _).1 (le_antisymm hw zero_le)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hValueNeZero)
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, AevalCondition X O b ∧ subalgebraMvPolynomial X B O b
  · rw [finInfEqOne X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hunit : ∀ l, IsUnit (if IsUnit (w l) then w l else w l + 1) := by
      intro l
      split_ifs with h
      · exact h
      · have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (-w l)
        rw [IsUnit.neg_iff, sub_neg_eq_add, add_comm] at h1
        exact h1.resolve_left h
    let w' : Fin X.n → O := fun l => if IsUnit (w l) then w l else w l + 1
    have hv1 : ∀ l, O.valuation (w' l : X.K) = 1 := fun l => (O.valuation_eq_one_iff _).1 (hunit l)
    have hjacImpl : arithmeticEqMvPolynomial (fun j => X.D j) (fun l => (w' l : X.K)) = arithmeticEqMvPolynomial (fun j => X.D j) fun l => (w l : X.K) := by
      unfold arithmeticEqMvPolynomial
      congr 1
      ext i j
      by_cases h : IsUnit (w i) <;> simp [w', h]
    have hvol : O.valuation (X.addLeCard fun l => (w' l : X.K)) =
        O.valuation (arithmeticEqMvPolynomial (fun j => X.D j) fun l => (w l : X.K)) := by
      rw [← hjacImpl]
      exact valuationIdentity_71 O _ hv1
    have hMult : X.addLeCard (fun l => (w' l : X.K)) ≠ 0 := fun h0 => hJImpl (by
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvol
      exact hvol)
    refine ⟨fun l => (w' l : X.K), hMult, ?_, fun _ l => hv1 l⟩
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow, hvol]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hJImpl)))).2 hw
  · rw [finInfEqZero_2 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow] at hw
    obtain ⟨u, hu, hle⟩ := integralIdentityNeValuation O (fun j => X.D j) hq hO.2.1 X.basis hπ (fun l => (w l).2) hJImpl
    refine ⟨u, hu, ?_, fun hoff => ((not_imp.1 hμ).2 ⟨b, ⟨hq, hb, hi⟩, hoff⟩).elim⟩
    have hValuationEqZeroLtIff_4 : 0 < O.valuation (π : X.K) ^ m := zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hValueNeZero))
    have hvu : O.valuation (integralIdentity (fun j => X.D j) u) ≠ 0 := (Valuation.ne_zero_iff _).2 hu
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    refine (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))).2 ((mul_le_mul_iff_left₀ hValuationEqZeroLtIff_4).1 ?_)
    calc O.valuation g * O.valuation (π : X.K) ^ m ≤ O.valuation (arithmeticEqMvPolynomial (fun j => X.D j) fun l => (w l : X.K)) ^ m := hw
      _ ≤ (O.valuation (π : X.K) * O.valuation (integralIdentity (fun j => X.D j) u)) ^ m := pow_le_pow_left' hle m
      _ = O.valuation (X.addLeCard u) ^ m * O.valuation (π : X.K) ^ m := by rw [mul_pow, mul_comm]; rfl

theorem isAlgebraicInProof_10 {k K : Type} [Field k] [Field K] [Algebra k K] {L₁ L₂ : IntermediateField k K}
    (hle : L₁ ≤ L₂) [Algebra.IsAlgebraic L₁ K] : Algebra.IsAlgebraic L₂ K := by
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower L₁ L₂ K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := L₁) a).extendScalars
    (IntermediateField.inclusion_injective hle)⟩

theorem existsIsAlgebraicInsertDistinct (hL : AlgebraicIndependentSuccCondition X B) : ∃ l, Algebra.IsAlgebraic (insertDistinct_2 (derivationIntermediateField X) (finInf X B) l) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hL
  have hsecImpl : ∀ i, ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m (f i) := fun i => finInf_8 X B (hf i)
  set z : Fin X.n → X.K := fun i => f i.succ / f 0
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  have hzkImpl := isTranscendenceBasisIntermediate_2 X hz
  have hle : adjoin (intermediateFieldInProof_24 X) (Set.range z) ≤ insertDistinct_2 (derivationIntermediateField X) (finInf X B) m := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨f i.succ, f 0, hsecImpl _, hsecImpl _, rfl⟩
  have : Algebra.IsAlgebraic (adjoin (intermediateFieldInProof_24 X) (Set.range z)) X.K := hzkImpl.isAlgebraic_field
  exact ⟨m, isAlgebraicInProof_10 hle⟩

theorem multEqOne {j : Fin r} (hj : aeval X.x (B j) ≠ 0) (O : ValuationSubring X.K)
    (hO : ∀ t ∈ insert (aeval X.x (B j))⁻¹ (Set.range X.x), t ∈ O) : finInf X B O = 1 := by
  refine finInfEqOne X B fun hq => ⟨0, ⟨hq, by rw [X.one]; exact one_ne_zero, fun i => ?_⟩, j, ?_⟩
  · rw [X.one, div_one]
    exact hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · simp only [X.one, div_one]
    have hmem : aeval X.x (B j) ∈ O := by
      have hx : ∀ i, X.x i ∈ O := fun i => hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      induction B j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (hx i)
    exact valuationEqOne_44 hj hmem (hO _ (Set.mem_insert _ _))

theorem finInfGt {m : ℕ} (h : adjoin (intermediateFieldInProof_24 X) {a | ∃ g g', ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m g ∧
    ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m (g i)) ∧
      (∀ i, ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m g ∧ ValuationSubringSubalgebraCondition (derivationIntermediateField X) (finInf X B) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (intermediateFieldInProof_24 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (intermediateFieldInProof_24 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := intermediateFieldInProof_24 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (isTranscendenceBasisIntermediate_2 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (intermediateFieldInProof_24 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => htsImpl (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind


theorem intermediateFieldBasis : IsCMConditionCoeffConditionCondition := by
  classical
  intro m₀ hm₀ hP M r X B e hn _ hB hL
  obtain ⟨j, hj⟩ := hB
  have hgen := hP X.n (intermediateFieldInProof_24 X) X.K (X.x ∘ X.T) (derivationIntermediateField X) (intermediateFieldIntermediateField_2 X) (aMemIntermediateField_3 X)
    (isTranscendenceBasisIntermediate_2 X X.basis) (matrixEqOne_57 X) (finInf X B)
    (insert (aeval X.x (B j))⁻¹ (Finset.univ.image X.x))
    (fun O hO => multEqOne X B hj O fun t ht => hO t (by simpa using ht)) (existsIsAlgebraicInsertDistinct X B hL)
  obtain ⟨g, g', hg, hg', hind⟩ := finInfGt X B hgen
  have hNeInProof : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, X.WittVectorMvPolynomialCondition B (m₀ X.n) 0 (g i) := fun i =>
    isDiscreteValuationRingExists_4 X B hn (hm₀ _) (hNeInProof i).1 (hg i)
  have hr' : ∀ i, X.WittVectorMvPolynomialCondition B (m₀ X.n) 0 (g' i) := fun i =>
    isDiscreteValuationRingExists_4 X B hn (hm₀ _) (hNeInProof i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, X.WittVectorMvPolynomialCondition B (m₀ X.n) 0 (a j)) →
      X.WittVectorMvPolynomialCondition B (X.n * m₀ X.n) 0 (∏ j, a j) := fun a ha => by
    simpa using WittVectorMvPolynomialCondition.inlMemInr (ha ⟨0, hn⟩) Finset.univ ha
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (hNeInProof j).2]
      · simp
    rw [this]
    exact hind

end Arithmetic.LogarithmicHeights
