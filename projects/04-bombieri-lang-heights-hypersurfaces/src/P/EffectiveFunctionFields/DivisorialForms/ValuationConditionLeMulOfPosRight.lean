import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace valuationConditionLeMulOfPosRight

theorem algOfSize {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (boundedDegree_2 _ Empty g g' P P).1 h hb, h0⟩

theorem aevalBound {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end valuationConditionLeMulOfPosRight

theorem valuationConditionLeMulOfPosRight : LiftCutOutInWeightCondition_3 := by
  intro hPL G G' liftInProof_39 logHeightInProof_12 existsMemOfMeasureNeZeroOfAe argumentInProof_10 g d m X hy hm
  obtain ⟨H, hH0, boundedDegree_138, hRangeEqBy_9⟩ := existsMemOfMeasureNeZeroOfAe g d X hy
  have hG : ValuationCondition G := liftInProof_39.1
  have hg₁ : g ≤ g * G g := Nat.le_mul_of_pos_right g (by have := hG.valuationStrictBound_2 g; omega)
  have hy₁ : X.FamImpl (g * G g) X.y :=
    ⟨hy.1.trans hg₁, fun i => valuationConditionLeMulOfPosRight.algOfSize hg₁ (hy.2 i)⟩
  obtain ⟨N, e, he, hspanImpl⟩ := argumentInProof_10 (g * G g) d X hy₁
  have inlInProof_57 : ∀ i, X.τ i ≠ 0 := fun i => X.basis.1.ne_zero i
  have hc : aeval X.τ H ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply hH0
    have := (injective_iff_map_eq_zero _).1 X.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have key : ∀ f, X.IsFormImpl m f → ∀ l O, UpdateCondition_2 X.τ l O →
      aeval X.τ H ^ m * f / X.τ l ^ (g * G g) ∈ O := by
    intro f hf l O hO
    obtain ⟨hdivImpl, differentiableOnEqExp⟩ := (hPL d X O).2 l hO
    obtain ⟨u, -, hu⟩ := hf O hdivImpl
    have hf1 : O.valuation f ≤ 1 :=
      hu.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (differentiableOnEqExp u)) m)
    obtain ⟨⟨-, hz⟩, hzlImpl, -⟩ := hO 0
    have hFixingSubgroupEqMemFixingSubgroup : ∀ k, k ≠ l → X.τ k ∈ O := fun k hk => by
      simpa [Function.update_of_ne hk] using hz k
    have hValuationIdentity_34 : O.valuation (X.τ l)⁻¹ < 1 := by simpa using hzlImpl
    have hl : 1 ≤ O.valuation (X.τ l) := le_of_lt ((Valuation.one_lt_val_iff _ (inlInProof_57 l)).2 hValuationIdentity_34)
    have hH := valuationConditionLeMulOfPosRight.aevalBound O X.τ l hFixingSubgroupEqMemFixingSubgroup hl H
    have hdegImpl : H.totalDegree * m ≤ g * G g := by
      rw [Nat.mul_comm g]; exact Nat.mul_le_mul boundedDegree_138.1 hm
    have hle : O.valuation (aeval X.τ H) ^ m * O.valuation f ≤
        O.valuation (X.τ l) ^ (g * G g) :=
      calc _ ≤ (O.valuation (X.τ l) ^ H.totalDegree) ^ m * 1 :=
            mul_le_mul' (pow_le_pow_left' hH m) hf1
        _ = O.valuation (X.τ l) ^ (H.totalDegree * m) := by rw [mul_one, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hl hdegImpl
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]
    have hpos : 0 < O.valuation (X.τ l) ^ (g * G g) :=
      lt_of_lt_of_le zero_lt_one (one_le_pow₀ hl)
    exact (div_le_one₀ hpos).2 hle
  set c := aeval X.τ H ^ m with hCEqAdd
  have hc' : c ≠ 0 := pow_ne_zero _ hc
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (K := X.K) (τ := Fin X.n) X.τ X.basis.1
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := logHeightInProof_12.1
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := logHeightInProof_12.2.1
  have tendstoAtTop_25 : ∀ k, AlgOfSize (G (g * G g)) X.τ (X.τ k) := fun k =>
    (phiInProof_4 E (g * G g) (X.y 0) (X.y 0) (hy₁.2 0) (hy₁.2 0)).2.2.2.2.1 k
  have b1Impl : G g ≤ G^[1] g := le_rfl
  have b0Impl : g ≤ G^[1] g := hG.bLePow 1 g
  have b2Impl : g * G g ≤ G^[2] g := hG.mulLeMax b0Impl b1Impl
  have b3Impl : G (g * G g) ≤ G^[3] g := hG.powBoundInProof_4 b2Impl
  have b4Impl : G (G (g * G g)) ≤ G^[4] g := hG.powBoundInProof_4 b3Impl
  have hMatrixBound_2 : Bounded (G (g * G g)) (H ^ m) := by
    have := (boundedDegree_2 _ Empty (G g) 0 H H).2.2.2.2.2.2.2.1 boundedDegree_138 m
    refine (boundedDegree_2 _ Empty _ _ (H ^ m) (H ^ m)).1 ?_ this
    calc m * G g ≤ g * G g := Nat.mul_le_mul_right _ hm
      _ ≤ G (g * G g) := (hG.valuationStrictBound_2 _).le
  refine ⟨N, fun i => e i * c⁻¹,
    ⟨he.1.trans ((hG.bLePow 0 _).trans ?_), fun i => ?_⟩, ?_⟩
  · exact liftInProof_39.le (i := 3) b3Impl (by norm_num)
  · let w : Option (Fin X.n) → X.K := fun o => o.elim (e i) X.τ
    have hw : ∀ o, AlgOfSize (G (g * G g)) E.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact tendstoAtTop_25 k
    have hq : QuotOfSize (G (g * G g)) w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some (H ^ m), ?_, 
        (boundedDegree_2 (Fin X.n) (Option (Fin X.n)) (G (g * G g)) 0 (H ^ m)
          (H ^ m)).2.2.2.2.2.2.2.2.2.1
          hMatrixBound_2 some,
        ?_, ?_⟩
      · have h1 := (boundedDegree_2 (Option (Fin X.n)) Empty 0 0 0 0).2.2.1 none
        exact (boundedDegree_2 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.valuationStrictBound_2 (g * G g); omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, hCEqAdd] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) (H ^ m) = c := by simp [w, Function.comp_def, hCEqAdd]
        rw [this]; simp [w]; field_simp
    have := (toSInProof E (G (g * G g)) (Option (Fin X.n))).1 w (e i * c⁻¹) hw hq
    exact valuationConditionLeMulOfPosRight.algOfSize (liftInProof_39.le (i := 4) b4Impl (by norm_num)) this
  · intro f hf
    have hx := hspanImpl (c * f) (hRangeEqBy_9 m f hf) (key f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end Arithmetic.MilnorWood.TupleHeightInequality
