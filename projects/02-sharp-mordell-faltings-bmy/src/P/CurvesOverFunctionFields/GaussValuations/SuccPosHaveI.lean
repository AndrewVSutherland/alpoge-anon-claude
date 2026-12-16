import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val.FinsumMulEqOfInfiniteEvalEqTheory

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aevalIdentity_820 (X : Frame k K) {s : ℕ} (b : Fin s → k) :
    aeval X.x (∏ j, (Polynomial.X - C (b j))) = endInProof_2 X b := by
  simp [endInProof_2, map_prod]

variable [IrreducibleSubmoduleCondition k K]

theorem frameInProof_80 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (y : PlaceImpl k K) :
    y.oneLeFinrank (-(2 * X.K y)) η := by
  have h := (hC.placeCondition k K _ η).mp hη y
  simpa [Frame.R] using h

theorem prodIdentity_186 (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl k K) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, y.oneLeFinrank 0 (f i)) : y.oneLeFinrank 0 (∏ i ∈ t, f i) ∧ y.val (∏ i ∈ t, f i) = ∏ i ∈ t, y.val (f i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using y.algebraMapInProof_4 hC.ratFunc (1 : k), by simpa using y.valuationEqOne hC⟩
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨by simpa using y.algebraMapInProof_3 hC.unfoldVAdd hj' ih1, ?_⟩
    rw [y.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hj' ih1, ih2]

theorem algebraMapInProof_93 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame k K) (y : PlaceImpl k K) (hy : y.oneLeFinrank 0 X.x) (a : k) :
    y.oneLeFinrank 0 (X.x - algebraMap k K a) :=
  y.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hy (y.algebraMapInProof_4 hC.ratFunc a)

theorem hyAlgebraMap (hC : CardInjectiveSupportMonomialPrimes) (hO : FiniteDimensionalSubalgebraCondition) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : AnalyticOnNhdSubfieldCondition X b) {η : K} (hη : η ∈ X.R 2 0) (y : PlaceImpl k K) (hy : y.oneLeFinrank 0 X.x) :
    y.oneLeFinrank 0 (η * endInProof_2 X b ^ 2) := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  have h1 : y.oneLeFinrank 1 (X.x - algebraMap k K (y.val X.x)) := y.algebraMapInProof_11 hC hy
  obtain ⟨-, -, hK, hValuationIdentity_8, -⟩ := (hy' y).2 (y.val X.x) h1
  have hFrameIdentity_24 := frameInProof_80 hC X hη y
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i, hi⟩ := hc
    have hsplit : endInProof_2 X b = (X.x - algebraMap k K (b i)) *
        ∏ j ∈ Finset.univ.erase i, (X.x - algebraMap k K (b j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have he : y.oneLeFinrank (y.valuationIdentity (X.x - algebraMap k K (b i))) (X.x - algebraMap k K (b i)) := Or.inr le_rfl
    have hrestImpl := (prodIdentity_186 hC y (Finset.univ.erase i) (fun j => X.x - algebraMap k K (b j))
      fun j _ => algebraMapInProof_93 hC X y hy (b j)).1
    have hdel := y.algebraMapInProof_3 hC.unfoldVAdd he hrestImpl
    rw [← hsplit] at hdel
    have hAlgebraMapIdentity_165 := y.algebraMapInProof_3 hC.unfoldVAdd hdel hdel
    rw [← pow_two] at hAlgebraMapIdentity_165
    have hallImpl := y.algebraMapInProof_3 hC.unfoldVAdd hFrameIdentity_24 hAlgebraMapIdentity_165
    rw [hK, ← hi] at hallImpl
    exact y.leTransInProof (by omega) hallImpl
  · have hK0 := hValuationIdentity_8 hc
    rw [hK0] at hFrameIdentity_24
    have hdel : y.oneLeFinrank 0 (endInProof_2 X b) := (prodIdentity_186 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
      fun j _ => algebraMapInProof_93 hC X y hy (b j)).1
    have hAlgebraMapIdentity_165 := y.algebraMapInProof_3 hC.unfoldVAdd hdel hdel
    rw [← pow_two] at hAlgebraMapIdentity_165
    simpa using y.algebraMapInProof_3 hC.unfoldVAdd hFrameIdentity_24 hAlgebraMapIdentity_165

theorem powEqProd_3 (hC : CardInjectiveSupportMonomialPrimes) (hO : FiniteDimensionalSubalgebraCondition) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : AnalyticOnNhdSubfieldCondition X b) {η : K} (hη : η ∈ X.R 2 0) {c : k} (hc : c ∉ Set.range b) (y : PlaceImpl k K)
    (hy : y.oneLeFinrank 1 (X.x - algebraMap k K c)) :
    y.val (η * endInProof_2 X b ^ 2) = y.val η * (∏ j, (c - b j)) ^ 2 := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  obtain ⟨hx, hxv, -, hValuationIdentity_8, -⟩ := (hy' y).2 c hy
  have hFrameIdentity_24 := frameInProof_80 hC X hη y
  rw [hValuationIdentity_8 hc] at hFrameIdentity_24
  have hValueNonneg_21 : y.oneLeFinrank 0 η := by simpa using hFrameIdentity_24
  obtain ⟨hd, hRangeNotMem⟩ : y.oneLeFinrank 0 (endInProof_2 X b) ∧ y.val (endInProof_2 X b) = ∏ j, y.val (X.x - algebraMap k K (b j)) :=
    prodIdentity_186 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
    fun j _ => algebraMapInProof_93 hC X y hx (b j)
  have hMapDvdIdentity : y.val (endInProof_2 X b) = ∏ j, (c - b j) := by
    rw [hRangeNotMem]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [y.valuationBound_11 hC hx (y.algebraMapInProof_4 hC.ratFunc (b j)), hxv,
      y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
  rw [y.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hValueNonneg_21 (y.powMem hC hd 2),
    y.valuationEqUnder hC hd, hMapDvdIdentity]

theorem sumEqUniv_5 {s : ℕ} (b r : Fin s → k) {c : k} (hc : c ∉ Set.range b) :
    (∑ i, r i / (c - b i)) * (∏ j, (c - b j)) ^ 2 =
      (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j)) * ∏ j, (c - b j) := by
  rw [pow_two, ← mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : c - b i ≠ 0 := sub_ne_zero.mpr fun h => hc ⟨i, h.symm⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp

theorem evalEqUniv_4 {s : ℕ} (b r : Fin s → k) (i : Fin s) :
    (mvPolynomialEqEval b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
  simp only [mvPolynomialEqEval, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hl h.symm, Finset.mem_univ i⟩) (sub_self _),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem rangeEqIdeal (hC : CardInjectiveSupportMonomialPrimes) (hO : FiniteDimensionalSubalgebraCondition) (hEqInProof_38 : FramePlaceCondition_10) (dvdRefl : FrameConditionPlaceCondition_2) (hRS : FrameConditionSubmoduleCondition)
    (X : Frame k K) {s : ℕ} (b : Fin s → k) (hB : AnalyticOnNhdSubfieldCondition X b) {η : K} (hη : η ∈ X.R 2 0) :
    AevalAdjoinSimpleCondition X (η * endInProof_2 X b) ∧
      algebraicIndependentEqZero X (η * endInProof_2 X b) = mvPolynomialEqEval b (fun i => submoduleInProof_2 X (b i) η) ∧
      algebraicIndependentEqZero X (η * endInProof_2 X b ^ 2) = mvPolynomialEqEval b (fun i => submoduleInProof_2 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
      ∀ u, evalEqZero X b u η = ∑ i, u i * submoduleInProof_2 X (b i) η := by
  have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (F := K)
  obtain ⟨hT, -, -, -, -⟩ := hO k K X s b hB
  set r : Fin s → k := fun i => submoduleInProof_2 X (b i) η with hr
  set P : k[X] := ∏ j, (Polynomial.X - C (b j)) with hP
  have hreg : ∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → y.oneLeFinrank 0 (η * endInProof_2 X b ^ 2) :=
    hyAlgebraMap hC hO X b hB hη
  have key : algebraicIndependentEqZero X (η * endInProof_2 X b ^ 2) = mvPolynomialEqEval b r * P := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_range b).infinite_compl
    intro c hc
    have hc' : c ∉ Set.range b := hc
    show (algebraicIndependentEqZero X (η * endInProof_2 X b ^ 2)).eval c = (mvPolynomialEqEval b r * P).eval c
    rw [dvdRefl k K X s b hB _ hreg c hc']
    have hfsImpl : (∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val (η * endInProof_2 X b ^ 2)) =
        ∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 :=
      finsum_congr fun y => finsum_congr fun hy => powEqProd_3 hC hO X b hB hη hc' y hy
    rw [hfsImpl]
    have hm : (∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val η) * (∏ j, (c - b j)) ^ 2 =
        ∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 := by
      rw [finsum_mul]
      refine finsum_congr fun y => ?_
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [← hm, ((hRS k K X s b hB η hη).2 c hc'), sumEqUniv_5 b r hc']
    simp [hP, mvPolynomialEqEval, eval_finsetSum, eval_prod]
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k X.x)) := by
    rw [← transcendental_iff_injective,
      ← transcendental_algebraMap_iff (algebraMap k⟮X.x⟯ K).injective, AdjoinSimple.algebraMap_gen]
    exact hT
  have hd : algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) = endInProof_2 X b := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hP, aevalIdentity_820]
  have hd0Impl : aeval (AdjoinSimple.gen k X.x) P ≠ 0 := by
    intro h
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)).ne_zero
    exact hP0 (hinj (h.trans (map_zero _).symm))
  have hPowIdentity_148 : AevalAdjoinSimpleCondition X (η * endInProof_2 X b ^ 2) := (hEqInProof_38 k K X _ hreg).1
  have hZModEqTrace : Algebra.trace k⟮X.x⟯ K (η * endInProof_2 X b ^ 2) =
      aeval (AdjoinSimple.gen k X.x) P * Algebra.trace k⟮X.x⟯ K (η * endInProof_2 X b) := by
    rw [← hd, show η * (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) ^ 2 =
      algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) *
        (η * algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) by ring,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hTrdegIdentity : Algebra.trace k⟮X.x⟯ K (η * endInProof_2 X b) = aeval (AdjoinSimple.gen k X.x) (mvPolynomialEqEval b r) := by
    have h := hPowIdentity_148
    rw [AevalAdjoinSimpleCondition, key, map_mul, hZModEqTrace] at h
    apply mul_left_cancel₀ hd0Impl
    rw [← h, mul_comm]
  have hMulEqEpsilonSpec : AevalAdjoinSimpleCondition X (η * endInProof_2 X b) := Classical.epsilon_spec (p := fun p =>
    aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K (η * endInProof_2 X b)) ⟨mvPolynomialEqEval b r, hTrdegIdentity.symm⟩
  have hMulIdentity_299 : algebraicIndependentEqZero X (η * endInProof_2 X b) = mvPolynomialEqEval b r := hinj (by rw [hMulEqEpsilonSpec, hTrdegIdentity])
  refine ⟨hMulEqEpsilonSpec, hMulIdentity_299, key, fun u => ?_⟩
  simp only [evalEqZero, hMulIdentity_299]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hB.inj h).symm
  rw [evalEqUniv_4, mul_div_assoc, mul_div_assoc, div_self hQ, mul_one]

end Arithmetic.Parshin.Val.FinsumMulEqOfInfiniteEvalEqTheory

namespace Arithmetic.Parshin.Val

theorem succPosHaveI : ArithmeticCondition_121 := by
  intro hC hO hEqInProof_38 dvdRefl hRS k K _ _ _ _ X s b hB η hη
  exact FinsumMulEqOfInfiniteEvalEqTheory.rangeEqIdeal hC hO hEqInProof_38 dvdRefl hRS X b hB hη

end Arithmetic.Parshin.Val
