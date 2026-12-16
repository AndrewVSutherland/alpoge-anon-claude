import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.ThetaValueHeights.MulLtMulOfPosLeft

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace UnitMulIntegralNormalizationEvalTheory_2

theorem hcIsIntegralNatCast {c : AlgebraicNumbers} {n : ℕ} (h : IsIntegralCondition_2 c n) (a : ℕ) : IsIntegralCondition_2 c (a * n) := by
  obtain ⟨c', hc', e⟩ := h
  exact ⟨a * c', (isIntegral_natCast a).mul hc', by rw [Nat.cast_mul, ← e]; ring⟩

theorem isIntegralNatCastCastMul [Algebra AlgebraicNumbers ℂ] {W ι : Type} [Add W] [Fintype ι] {p : W → ι → ℂ} {n : ℕ}
    (h : IsIntegralCondition_3 p n) (k : ℕ) : IsIntegralCondition_3 p (n * k) := by
  obtain ⟨S, T, hS, hT, h⟩ := h
  refine ⟨S, fun t a => k * T t a, hS, fun t a => (isIntegral_natCast k).mul (hT t a), fun b c => ?_⟩
  obtain ⟨y, h1, h2⟩ := h b c
  refine ⟨y, h1, fun t => ?_⟩
  rw [Nat.cast_mul, mul_comm (n : ℂ), mul_assoc, h2 t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem arithmeticAbelianHeights_293 [Algebra AlgebraicNumbers ℂ] {W ι : Type} {G : ℕ} {p : W → ι → ℂ} {f : Option (Fin G) → ι}
    {L : snocLast} {δ n : ℕ} {u₀ : Fin G → ℤ} {l : ι → MvPolynomial (Fin G) AlgebraicNumbers}
    {Φ : ι → (MvPolynomial (Fin G) AlgebraicNumbers)[X]}
    (h : Arithmetic.AbelianHeights.RelativeForm.EvalMvPolynomialCondition p f L δ n u₀ l Φ) (a : ℕ) :
    Arithmetic.AbelianHeights.RelativeForm.EvalMvPolynomialCondition p f L δ (a * n) u₀ l Φ := by
  intro i
  obtain ⟨⟨finsuppAntidiagIffDegree, de, isWeightedHomogeneousIffFilter, le, r, s, q, hrs, e, natDegreeBound⟩, ev⟩ := h i
  exact ⟨⟨finsuppAntidiagIffDegree, de, isWeightedHomogeneousIffFilter, hcIsIntegralNatCast le a, r, s, q, hrs, e, hcIsIntegralNatCast natDegreeBound a⟩, ev⟩

theorem valuationIdentityIdentity_74 {G M c : ℕ} (c₀ : 0 < c) (h : c * 4 = M) {Ω : Matrix (Fin G) (Fin G) ℂ} (mvPowerSeriesPderiv : Ω.IsSymm)
    (b : toLexInProof (Fin G) 4) : valuationIdentity_4 4 Ω 0 b = intermediateFieldInProof_3 M Ω (IndexLatticeConditionCondition.mulLtMulOfPosLeft c₀ h b) := by
  simp [intermediateFieldInProof_3, valuationIdentity_4, fieldIdentity, IndexLatticeConditionCondition.neCastMulEq, sym, intermediateFieldIdentity_3 mvPowerSeriesPderiv, SpanBoundArithmeticActionCondition.oneIdentity]

theorem cardEqPts (G : ℕ) : Fintype.card (toLexInProof (Fin G) 4) = 16 ^ G := by
  simp [Fintype.card_prod, ← mul_pow]

theorem aevalIdentity_49 (hC : AvoidsCenters) {L : snocLast} [NumberField L] {κ : Type} [Finite κ] (y : κ → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y) := by
  have := Fintype.ofFinite κ
  by_cases hy : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    simp only [hy, Pi.zero_apply, mul_zero]
    exact ⟨isIntegral_zero, by simp [house]⟩
  · exact (hC L κ y).1 hy

theorem mNeLog [Algebra AlgebraicNumbers ℂ] (hA : AlgebraicNumbersMatrixCondition) (hC : AvoidsCenters) {G M : ℕ} {L : snocLast} [NumberField L]
    (z : MatrixRootIntermediateFieldData G M L) (hz : z.i = algebraMapIdentity L) (hM : 4 ∣ M) (M₀ : M ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Real.log m ≤ 16 ^ G * (finrank ℚ L * (2 * logHeight z.y)) ∧
      IsIntegralCondition_3 (valuationIdentity_24 z.Ω) (4 ^ G * m ^ 2) := by
  obtain ⟨c, rfl⟩ := hM
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => M₀ (by rw [h])
  have e : c * 4 = 4 * c := mul_comm _ _
  obtain ⟨d, d₀, hd⟩ := aevalIdentity_49 hC z.y
  let y : toLexInProof (Fin G) 4 → L := fun b => d * z.y (IndexLatticeConditionCondition.mulLtMulOfPosLeft c₀ e b)
  have hy : ∀ b, IsIntegral ℤ (y b) ∧ house (y b) ≤ Real.exp (2 * logHeight z.y) := fun b => hd _
  obtain ⟨m, m₀, hm, hdivImpl⟩ := (hC L _ y).2 _ (by have := logHeight_nonneg z.y; positivity) hy
  refine ⟨m, m₀, by rw [cardEqPts] at hm; exact_mod_cast hm, hA G z.Ω (fun b => (y b : AlgebraicNumbers)) m z.pNeEval ?_ fun b =>
    ⟨by simpa using (hy b).1.algebraMap (B := AlgebraicNumbers), fun h => hdivImpl b fun h' => h (by simp [h'])⟩⟩
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := z.addSubgroupInProof_4
  refine ⟨κ / z.i d, div_ne_zero infinitePlaceInProof ((map_ne_zero z.i).2 d₀), funext fun b => ?_⟩
  rw [valuationIdentityIdentity_74 c₀ e z.pNeEval.1, hκ]
  have : z.i d ≠ 0 := (map_ne_zero z.i).2 d₀
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, y]
  rw [hz] at this ⊢
  simp only [algebraMapIdentity, RingHom.comp_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
    map_mul] at this ⊢
  field_simp

theorem mulEqAlgebraicNumbers {L : snocLast} {G δ : ℕ} (d : L) (v : (Fin δ → Option (Option (Fin G))) → L) :
    hNeBoundedDegree (fun m => d * v m) = .C (.C (d : AlgebraicNumbers)) * hNeBoundedDegree v := by
  simp only [hNeBoundedDegree, Finset.mul_sum, IntermediateField.coe_mul, map_mul, mul_assoc]

theorem mulGt_94 {L : snocLast} {G δ : ℕ} {d : L} (d₀ : d ≠ 0)
    {v : (Fin δ → Option (Option (Fin G))) → L}
    (h : NatDegreeAlgebraMapCondition (hNeBoundedDegree v)) : NatDegreeAlgebraMapCondition (hNeBoundedDegree fun m => d * v m) := by
  have c₀ : (MvPolynomial.C (d : AlgebraicNumbers) : MvPolynomial (Fin G) AlgebraicNumbers) ≠ 0 := by simpa using d₀
  rw [mulEqAlgebraicNumbers]
  refine ⟨by rw [Polynomial.natDegree_C_mul c₀]; exact h.1, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (Ne.isUnit ?_)) h.2
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c₀

theorem kNeLog [Algebra AlgebraicNumbers ℂ] (hC : AvoidsCenters) (hR : LogHeightFinrankCondition) (hM : NumberFieldCardCondition_15) {G M : ℕ}
    {L : snocLast} [NumberField L] (z : MatrixRootIntermediateFieldData G M L) (hz : z.i = algebraMapIdentity L) (M₀ : M ≠ 0)
    (hdvd : 4 * (denseInProof G 4).factorial ∣ M) {f : Option (Fin G) → toLexInProof (Fin G) 4} (hf : LinearIndependentCondition z.Ω f)
    {D : ℕ}
    (hD : finrank ℚ L ≤ D) : ∃ k : ℕ, k ≠ 0 ∧
      Real.log k ≤ ((G + denseInProof G 4 + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
        (1 + 2 * ((G + 2 : ℝ) ^ denseInProof G 4 *
          ((G + 2 : ℝ) ^ denseInProof G 4 * D + denseInProof G 4 * logHeight z.y))) ∧
      ∃ u₀ l Φ, Arithmetic.AbelianHeights.RelativeForm.EvalMvPolynomialCondition (valuationIdentity_24 z.Ω) f L (denseInProof G 4) k u₀ l Φ := by
  set δ := denseInProof G 4
  set A : ℝ := (G + 2 : ℝ) ^ δ
  set H : ℝ := 2 * (A * (A * D + δ * logHeight z.y))
  have h₀ := logHeight_nonneg z.y
  have A₀ : 0 ≤ A := by positivity
  have hvImpl : ∀ i, ∃ v : (Fin δ → Option (Option (Fin G))) → L, NatDegreeAlgebraMapCondition (hNeBoundedDegree v) ∧
      (∀ m, IsIntegral ℤ (v m) ∧ house (v m) ≤ Real.exp H) ∧ ∀ b, valuationIdentity_24 z.Ω b (f none) ≠ 0 →
        (hNeBoundedDegree v).eval₂ (MvPolynomial.aeval (vEqAlgebraicIndependent (valuationIdentity_24 z.Ω) f b)).toRingHom
          (matrixIdentity_3 (valuationIdentity_24 z.Ω) f b i) = 0 := by
    intro i
    obtain ⟨v, sep, ht, ev⟩ := hR G M L z hz M₀ hdvd f i hf
    have v₀ : v ≠ 0 := by
      rintro rfl
      simp [hNeBoundedDegree, NatDegreeAlgebraMapCondition] at sep
    obtain ⟨d, d₀, hd⟩ := (hC L _ v).1 v₀
    refine ⟨fun m => d * v m, mulGt_94 d₀ sep, fun m => ⟨(hd m).1, (hd m).2.trans ?_⟩, fun b hb => ?_⟩
    · have hF : (finrank ℚ L : ℝ) ≤ D := by exact_mod_cast hD
      simp only [H]
      gcongr
      calc logHeight v ≤ A * (A * finrank ℚ L + δ * logHeight z.y) := ht
        _ ≤ A * (A * D + δ * logHeight z.y) := by gcongr
    · rw [mulEqAlgebraicNumbers, Polynomial.eval₂_mul, ev b hb, mul_zero]
  choose v hvImpl using hvImpl
  obtain ⟨u₀, k, k₀, hk, heq⟩ := hM L (toLexInProof (Fin G) 4) G δ (G + δ + 16 ^ G + D) H v
    (by rw [cardEqPts]; linarith) (by positivity) fun i => ⟨(hvImpl i).1, (hvImpl i).2.1⟩
  refine ⟨k, k₀, by exact_mod_cast hk, u₀, fun i => (hNeBoundedDegree (v i)).leadingCoeff,
    fun i => (hNeBoundedDegree (v i)).integralNormalization, fun i => ⟨heq i, fun b hb => ?_⟩⟩
  rw [show MvPolynomial.aeval (vEqAlgebraicIndependent (valuationIdentity_24 z.Ω) f b) (hNeBoundedDegree (v i)).leadingCoeff =
      (MvPolynomial.aeval (vEqAlgebraicIndependent (valuationIdentity_24 z.Ω) f b)).toRingHom (hNeBoundedDegree (v i)).leadingCoeff from rfl,
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul (hvImpl i).1.1, (hvImpl i).2.2 b hb, mul_zero]

theorem logLePow_101 {G D δ : ℕ} {F h lm prodEqZero : ℝ} (hF : F ≤ D) (hF0 : 0 ≤ F) (h₀ : 0 ≤ h)
    (hm : lm ≤ 16 ^ G * (F * (2 * h)))
    (hk : prodEqZero ≤ ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
      (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))) :
    G * Real.log 4 + 2 * lm + prodEqZero ≤
      ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ (2 * (G + δ + 16 ^ G + D) + 14) * (1 + h) := by
  set t := G + δ + 16 ^ G + D with ht
  set T : ℝ := (t : ℝ) + 2 with hT
  have aevalIff_5 : (t : ℝ) ≤ T := by linarith
  have T2Impl : 2 ≤ T := by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
  have powerSeries : 0 ≤ T := by linarith
  have evalRingHomInProof_6 : (G : ℝ) ≤ t := by exact_mod_cast (le_add_right (le_add_right (le_add_right le_rfl)) : G ≤ t)
  have hG : (G : ℝ) ≤ T := evalRingHomInProof_6.trans aevalIff_5
  have hD : (D : ℝ) ≤ T := le_trans (by exact_mod_cast (le_add_left le_rfl : D ≤ t)) aevalIff_5
  have hLeAddRightIdentity_2 : δ ≤ t := le_add_right (le_add_right (le_add_left le_rfl))
  have hδ : (δ : ℝ) ≤ T := le_trans (by exact_mod_cast hLeAddRightIdentity_2) aevalIff_5
  have expInProof_148 : (16 : ℝ) ^ G ≤ T := le_trans (by exact_mod_cast (le_add_right (le_add_left le_rfl) : 16 ^ G ≤ t)) aevalIff_5
  have ArithmeticActionSpanBoundCondition : 4 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) T2Impl 2
    norm_num at this
    exact this
  set X : ℝ := 1 + h with hX
  have injectiveNeSubmatrix : 1 ≤ X := by linarith
  set P : ℝ := T ^ t with hP
  have colIdentityMemValuationSubring : 1 ≤ P := one_le_pow₀ (by linarith)
  have BinaryPolynomialImpl : 1 ≤ P ^ 2 := one_le_pow₀ colIdentityMemValuationSubring
  have hA : (G + 2 : ℝ) ^ δ ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) δ).trans (pow_le_pow_right₀ (by linarith) hLeAddRightIdentity_2)
  have hA0Impl : 0 ≤ (G + 2 : ℝ) ^ δ := by positivity
  have D0Impl : (0 : ℝ) ≤ D := D.cast_nonneg
  have hinImpl : (G + 2 : ℝ) ^ δ * D + δ * h ≤ P * T * X := by
    have e1 : (G + 2 : ℝ) ^ δ * D ≤ P * T := mul_le_mul hA hD D0Impl (by linarith)
    have e2 : (δ : ℝ) * h ≤ P * T * h := by
      have : (δ : ℝ) ≤ P * T := hδ.trans (le_mul_of_one_le_left powerSeries colIdentityMemValuationSubring)
      exact mul_le_mul_of_nonneg_right this h₀
    have e3Impl : P * T * X = P * T + P * T * h := by rw [hX]; ring
    linarith
  have hH : 1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)) ≤ T ^ 3 * P ^ 2 * X := by
    have e1 : (G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h) ≤ P * (P * T * X) :=
      mul_le_mul hA hinImpl (by positivity) (by linarith)
    have e2 : (1 : ℝ) ≤ P ^ 2 * (T * X) := by
      have : (1 : ℝ) ≤ T * X := by
        have := mul_le_mul T2Impl injectiveNeSubmatrix zero_le_one powerSeries
        linarith
      have := mul_le_mul BinaryPolynomialImpl this zero_le_one (by positivity)
      linarith
    have e3Impl : 3 * T ≤ T ^ 3 := by
      have := mul_le_mul_of_nonneg_left ArithmeticActionSpanBoundCondition powerSeries
      have e : T ^ 3 = T * T ^ 2 := by ring
      linarith
    have e4 := mul_le_mul_of_nonneg_right e3Impl (by positivity : (0 : ℝ) ≤ P ^ 2 * X)
    have e5 : P * (P * T * X) = P ^ 2 * (T * X) := by ring
    have e6 : 3 * T * (P ^ 2 * X) = 3 * (P ^ 2 * (T * X)) := by ring
    have e7Impl : T ^ 3 * (P ^ 2 * X) = T ^ 3 * P ^ 2 * X := by ring
    linarith
  have hlk : prodEqZero ≤ T ^ 12 * P ^ 2 * X := by
    refine hk.trans ?_
    calc T ^ 9 * (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))
        ≤ T ^ 9 * (T ^ 3 * P ^ 2 * X) := by gcongr
      _ = T ^ 12 * P ^ 2 * X := by ring
  have hlm : 2 * lm ≤ 4 * T ^ 2 * X := by
    have e1 : (16 : ℝ) ^ G * (F * (2 * h)) ≤ T * (T * (2 * h)) := by
      gcongr
      exact hF.trans hD
    have e2 : 4 * T ^ 2 * h ≤ 4 * T ^ 2 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3Impl : T * (T * (2 * h)) = 2 * T ^ 2 * h := by ring
    linarith
  have hltInProof : G * Real.log 4 ≤ 3 * T ^ 2 * X := by
    have e1 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e2 : (G : ℝ) * Real.log 4 ≤ T * 3 := mul_le_mul hG e1 (Real.log_nonneg (by norm_num)) powerSeries
    have e3Impl : T ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T) powerSeries
      have e : T ^ 2 = T * T := by ring
      linarith
    have e4 : 3 * T ^ 2 ≤ 3 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) injectiveNeSubmatrix
    linarith
  have key : 7 * T ^ 2 ≤ T ^ 12 * P ^ 2 := by
    have a2 : (7 : ℝ) ≤ T ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) T2Impl 10)
    calc 7 * T ^ 2 ≤ T ^ 10 * T ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ T ^ 10 * T ^ 2 * P ^ 2 := le_mul_of_one_le_right (by positivity) BinaryPolynomialImpl
      _ = T ^ 12 * P ^ 2 := by ring
  have b1Impl : 2 * (T ^ 12 * P ^ 2) ≤ T ^ 14 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ T ^ 2)
      (by positivity : (0 : ℝ) ≤ T ^ 12 * P ^ 2)
    have e : T ^ 14 * P ^ 2 = T ^ 2 * (T ^ 12 * P ^ 2) := by ring
    linarith
  have fin : T ^ (2 * t + 14) = T ^ 14 * P ^ 2 := by rw [pow_add, pow_mul', ← hP, mul_comm]
  rw [fin]
  have k1Impl := mul_le_mul_of_nonneg_right key (by linarith : (0 : ℝ) ≤ X)
  have k2Impl := mul_le_mul_of_nonneg_right b1Impl (by linarith : (0 : ℝ) ≤ X)
  have e1 : 3 * T ^ 2 * X + 4 * T ^ 2 * X = 7 * T ^ 2 * X := by ring
  have e2 : 2 * (T ^ 12 * P ^ 2) * X = 2 * (T ^ 12 * P ^ 2 * X) := by ring
  linarith

end UnitMulIntegralNormalizationEvalTheory_2

open UnitMulIntegralNormalizationEvalTheory_2 in
theorem polynomialMvPolynomial_5 : AlgebraicNumbersMatrixCondition → AvoidsCenters → LogHeightFinrankCondition → NumberFieldCardCondition_15 → AlgebraicNumbersGenusCondition := by
  intro hA hC hR hM _ G M L _ z hz M₀ hdvd f D hf hD
  obtain ⟨m, m₀, hm, haddImpl⟩ := mNeLog hA hC z hz (dvd_trans (dvd_mul_right 4 _) hdvd) M₀
  obtain ⟨k, k₀, hk, u₀, l, Φ, heq⟩ := kNeLog hC hR hM z hz M₀ hdvd hf hD
  refine ⟨4 ^ G * m ^ 2 * k, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m₀)) k₀, ?_,
    isIntegralNatCastCastMul haddImpl k, u₀, l, Φ, arithmeticAbelianHeights_293 heq _⟩
  have e : Real.log ((4 ^ G * m ^ 2 * k : ℕ) : ℝ) = G * Real.log 4 + 2 * Real.log m + Real.log k := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast k₀), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key := logLePow_101 (δ := denseInProof G 4) (by exact_mod_cast hD) (Nat.cast_nonneg _)
    (logHeight_nonneg z.y) hm hk
  rw [e, relativeForm]
  push_cast at key ⊢
  exact key

end ExplicitAbelianVarieties.RelativeFormImpl
