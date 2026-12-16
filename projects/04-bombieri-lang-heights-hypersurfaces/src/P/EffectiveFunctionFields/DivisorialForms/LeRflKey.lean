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

namespace leRflKey

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem algOfSize {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  unfold AlgOfSize Exceptional at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

theorem famInProof_5 {d : ℕ} (X : LocMeasureCondition d) {s s' N : ℕ} {e : Fin N → X.K} (h : s ≤ s') (he : X.FamImpl s e) :
    X.FamImpl s' e := by
  unfold LocMeasureCondition.FamImpl at *
  exact ⟨he.1.trans h, fun i => algOfSize h (he.2 i)⟩

theorem unfoldInProof_7 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : ValuationFilterCondition_3 s τ O) : ValuationFilterCondition_3 s' τ O := by
  unfold ValuationFilterCondition_3 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => algOfSize h (hs i), hu⟩

theorem unfoldInProof_18 {d : ℕ} (X : LocMeasureCondition d) {s s' : ℕ} {b : X.K} {S : Set X.K} (h : s ≤ s')
    (hb : X.MvPolynomialTotalDegreeCondition_7 s b S) : X.MvPolynomialTotalDegreeCondition_7 s' b S := by
  unfold LocMeasureCondition.MvPolynomialTotalDegreeCondition_7 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, unfoldInProof_7 h hO, algOfSize h hl, hbl, hS⟩

theorem valueNeZero_635 {d : ℕ} (X : LocMeasureCondition d) (i : Fin X.n) : X.τ i ≠ 0 :=
  X.basis.1.ne_zero i

theorem addBound_6 {d : ℕ} (X : LocMeasureCondition d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  simpa using Fintype.card_le_of_injective X.T hT

theorem valuationEqOne_217 {d : ℕ} (X : LocMeasureCondition d) {O : ValuationSubring X.K} (hO : X.ValuationCondition O) (i : Fin X.n) :
    O.valuation (X.τ i) = 1 := by
  unfold LocMeasureCondition.ValuationCondition at hO
  have hT : X.T i ≠ 0 := by
    intro h
    apply valueNeZero_635 X i
    simp [LocMeasureCondition.τ, h, X.zero]
  have := hO.2 (X.T i) 0 hT
  rwa [X.zero, sub_zero] at this

theorem algOfSize_103 {d : ℕ} (X : LocMeasureCondition d) (i : Fin X.n) : AlgOfSize 2 X.τ (X.τ i) := by
  unfold AlgOfSize Exceptional
  refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  · have h1 := (boundedDegree_2 (Option (Fin X.n)) (Option (Fin X.n)) 0 0 0 0).2.2.1
    have hn := (boundedDegree_2 (Option (Fin X.n)) (Option (Fin X.n)) 1 0
      (MvPolynomial.X (some i)) 0).2.2.2.2.1 (h1 (some i))
    exact (boundedDegree_2 (Option (Fin X.n)) (Option (Fin X.n)) 1 0 (MvPolynomial.X none)
      (-MvPolynomial.X (some i)) ).2.2.2.2.2.1 (h1 none) hn
  · simp

theorem famInProof_39 {d s : ℕ} (X : LocMeasureCondition d) (hy : X.FamImpl s X.y) : X.FamImpl s X.τ := by
  unfold LocMeasureCondition.FamImpl at *
  exact ⟨(addBound_6 X).trans hy.1, fun i => algOfSize (by omega) (algOfSize_103 X i)⟩

theorem eNNRealEqProd_2 {d : ℕ} (X : LocMeasureCondition d) : eNNReal_2 X.D X.τ = ∏ i, (X.τ i)⁻¹ := by
  unfold eNNReal_2
  have : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) = Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, X.dual a i, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_diagonal]

theorem valuationEqOne_209 {d : ℕ} (X : LocMeasureCondition d) {O : ValuationSubring X.K} (hO : X.ValuationCondition O) :
    O.valuation (eNNReal_2 X.D X.τ) = 1 := by
  rw [eNNRealEqProd_2, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, valuationEqOne_217 X hO i, inv_one]

theorem valuationDistinct_13 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K} (hValueNeZero : π ≠ 0)
    (primrecSuccPolynomial : O.valuation π ≤ 1) (hValuationLtOne_4 : 0 < k → O.valuation π < 1) (hk : 1 ≤ O.valuation (π ^ k * a))
    (ha' : a' ≠ 0) (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, π' ≠ 0 ∧ O.valuation π' ≤ 1 ∧ O.valuation π' < 1 ∧
      1 ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hk
    exact absurd hk (not_le.mpr zero_lt_one)
  set ρ := a / a' with hρ
  have hMulEqMulNonneg_3 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have kInProof : ρ ≠ 0 := div_ne_zero ha ha'
  have algebraMapInProof_148 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [hMulEqMulNonneg_3, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := by gcongr
  rw [hMulEqMulNonneg_3, map_mul, map_mul, map_pow] at hk
  by_cases hc : k = 0 ∨ O.valuation π ≤ O.valuation ρ
  · refine ⟨ρ, kInProof, algebraMapInProof_148.le, algebraMapInProof_148, ?_⟩
    have hpowImpl : O.valuation π ^ k ≤ O.valuation ρ ^ k := by
      rcases hc with rfl | hc
      · simp
      · exact pow_le_pow_left' hc k
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation ρ ^ k * (O.valuation ρ * O.valuation a') := by gcongr
      _ = O.valuation ρ ^ k * O.valuation ρ * O.valuation a' := by rw [mul_assoc]
  · rw [not_or, not_le] at hc
    refine ⟨π, hValueNeZero, primrecSuccPolynomial, hValuationLtOne_4 (Nat.pos_of_ne_zero hc.1), ?_⟩
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation π ^ k * (O.valuation π * O.valuation a') := by gcongr; exact hc.2.le
      _ = O.valuation π ^ k * O.valuation π * O.valuation a' := by rw [mul_assoc]

end leRflKey

open leRflKey in
theorem leRflKey : LiftConditionLiftCondition_3 := by
  intro G G' hJImpl hR s d L m X b O hy hL hBaseChangeIdentity_2 hms hb hO
  have hG := hJImpl.1
  have hsG : ∀ k ≤ L, G^[k] s ≤ G' s := fun k hk =>
    (hG.powLeSize hk le_rfl).trans ((hG.powLeJump_2 (hBaseChangeIdentity_2.trans (hG.bLePow 99 s))).trans
      (by simpa using hJImpl.2 s))
  have key : ∀ k ≤ L, X.ValuationENNRealCondition O L m b ∨ X.MvPolynomialTotalDegreeCondition_7 (G' s) b {f | X.IsFormImpl m f} ∨
      ∃ u : Fin X.n → X.K, X.FamImpl (G^[k] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        eNNReal_2 X.D u ≠ 0 ∧ ∃ π : X.K, π ≠ 0 ∧ O.valuation π ≤ 1 ∧ (0 < k → O.valuation π < 1) ∧
          1 ≤ O.valuation (π ^ k * eNNReal_2 X.D u) := by
    intro k hk
    induction k with
    | zero =>
      have hvImpl := valuationEqOne_209 X hO
      refine Or.inr (Or.inr ⟨X.τ, famInProof_39 X hy, valuationEqOne_217 X hO, ?_, 1, one_ne_zero, by simp,
        by simp, by rw [pow_zero, one_mul, hvImpl]⟩)
      intro h
      rw [h, map_zero] at hvImpl
      exact zero_ne_one hvImpl
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, hu0, π, hValueNeZero, primrecSuccPolynomial, hValuationLtOne_4, hπ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k] s := hG.bLePow k s
      rcases hR (G^[k] s) d m X b O u (famInProof_5 X hsk hy) (hms.trans hsk) (algOfSize hsk hb)
          hO hu hu1 hu0 with hle | ⟨u', hu', hAlgOfSizeIdentity_2, hlt⟩ | hsep
      · left
        unfold LocMeasureCondition.ValuationENNRealCondition
        exact ⟨u, hu1, Or.inl hle⟩
      · have hCoeffEqHu : eNNReal_2 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact (not_lt.mpr zero_le) hlt
        obtain ⟨π', h0, h1, h2, h3⟩ := valuationDistinct_13 hValueNeZero primrecSuccPolynomial hValuationLtOne_4 hπ hCoeffEqHu hlt
        refine Or.inr (Or.inr ⟨u', ?_, hAlgOfSizeIdentity_2, hCoeffEqHu, π', h0, h1, fun _ => h2, h3⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (unfoldInProof_18 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G k s]
        exact hsG _ hk
  rcases key L le_rfl with h | h | ⟨u, -, hu1, -, π, hValueNeZero, -, hValuationLtOne_4, hπ⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    unfold LocMeasureCondition.ValuationENNRealCondition
    exact ⟨u, hu1, Or.inr ⟨π, hValueNeZero, hValuationLtOne_4 hL, hπ⟩⟩

end Arithmetic.MilnorWood.TupleHeightInequality
