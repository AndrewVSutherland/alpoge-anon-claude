import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic.V.EffectiveForm TupleHeightInequality CoversAndRothBounds

private theorem addLeMul_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem factorialBound_49 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b.factorial ≤ G b :=
  (Nat.factorial_le_pow b).trans ((Nat.pow_le_pow_left (by omega) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)))

private theorem matrixLeLift {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (s : ℕ) : G^[k] s ≤ G' s :=
  (hL.1.1.monotone_iterate_of_le_map (by have := addLeMul_28 hL.1 s; omega) hk).trans (hL.2 s)

private theorem algOfSize {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem filterCondition_2 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.FilterCondition z e') : X.FilterCondition z e :=
  fun f hf => hz f (algOfSize h hf)

private theorem famInProof_5 {n r : ℕ} {X : submoduleInProof_4 n} {s s' : ℕ} {e : Fin r → X.K} (h : s ≤ s') (he : X.FamImpl s e) :
    X.FamImpl s' e :=
  ⟨he.1.trans h, fun i => algOfSize h (he.2 i)⟩

private theorem overMonomial {n : ℕ} {X : submoduleInProof_4 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : FieldPointAbsoluteValueStrictData X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := hz
  exact ⟨hn.trans h, hτ, r, w, famInProof_5 h hw, hgen, hadj⟩

private theorem basisInProof_10 {n : ℕ} {X : submoduleInProof_4 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : FieldPointAbsoluteValueStrictData X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : IndexMatrixCondition s' X.τ := by
  obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hgen, -⟩ := hz
  exact ⟨X.basis.1, hn.trans h, r, hr.trans h, w, fun l => algOfSize h (hw l), hgen⟩

private theorem abcStatementRelativeInequalityAt_2 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] [NumberField E]
    {P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop} {val : X.K → E} {w : Place E} {s s' m : ℕ} {b : X.K}
    (h : s ≤ s') (hb : X.HasPlaceIntegralWitness P val w s m b) : X.HasPlaceIntegralWitness P val w s' m b := by
  obtain ⟨hb0Impl, hbs, r, t, ht, htwImpl, hP⟩ := hb
  exact ⟨hb0Impl, algOfSize h hbs, r, t, famInProof_5 h ht, htwImpl, hP⟩

private theorem hbFam {n : ℕ} {X : submoduleInProof_4 n} {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {z : FieldPointAbsoluteValueStrictData X.K E} {v : FinitePlace E} {s s' m : ℕ} {b : X.K} (h : s ≤ s') (hb : X.ElimIntDegreeCondition z F v s m b) :
    X.ElimIntDegreeCondition z F v s' m b := by
  obtain ⟨Y, ι, r, w, b', hι, hw, hgen, hValuationIff, hb', hat⟩ := hb
  exact ⟨Y, ι, r, w, b', hι, famInProof_5 h hw, hgen, hValuationIff, hb', abcStatementRelativeInequalityAt_2 h hat⟩

private theorem algOfSize_75 (hM : SubmoduleENNRealCondition) {n : ℕ} {X : submoduleInProof_4 n} {F E : Type} [Field F] [Field E]
    [NumberField E] [Algebra F E] {z : FieldPointAbsoluteValueStrictData X.K E} {v : FinitePlace E} {s m : ℕ} {b : X.K}
    (hb : X.ElimIntDegreeCondition z F v s m b) : AlgOfSize s X.τ b := by
  obtain ⟨Y, ι, -, -, b', hι, -, -, -, rfl, hat⟩ := hb
  exact (((hM n X).1 Y ι hι).2.2.1 s b').2 hat.2.1

private theorem algOfSizeGtAlgebraMap_3 {n : ℕ} (X : submoduleInProof_4 n) (l : Fin n) : AlgOfSize 2 X.τ (X.τ l) := by
  have hX : ∀ i, Bounded 1 (MvPolynomial.X i : MvPolynomial (Option (Fin n)) ℤ) :=
    (boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1
  have hneg := (boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
  have hsum := (boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
    (-MvPolynomial.X (some l))).2.2.2.2.2.1 (hX none) hneg
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, by rw [sub_eq_add_neg]; exact hsum, by simp⟩
  exact sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℤ)).ne (by simp))

private theorem normEqOne_13 {E : Type} [Field E] [NumberField E] (w : Place E) : w.norm 1 = 1 := by
  cases w <;> simp [Place.norm]

private theorem heightNonneg (hP : NumberFieldPlaceCondition) {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] [NumberField E]
    (z : FieldPointAbsoluteValueStrictData X.K E) : 0 ≤ X.heightImpl z := by
  have hx1 : (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  unfold submoduleInProof_4.heightImpl
  rw [(hP E).2.2.2.2 (Fin (n + 1)) _ hx1]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h0 : w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) 0) = 1 := by simp [normEqOne_13]
  exact h0 ▸ le_ciSup (f := fun i => w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) i))
    (Set.finite_range _).bddAbove 0

private theorem algebraMapMembership_11 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] [NumberField E] {z : FieldPointAbsoluteValueStrictData X.K E} {w : Place E}
    {m : ℕ} {b : X.K} {c : ℝ} (hc0 : 0 ≤ c) (hb : log (w.norm (z.val b)) ≤ c)
    (hτ : ∀ l, log (w.norm (z.val (X.τ l))) ≤ c) : 0 ≤ X.rangeMemNonunits z w m b ∧ X.rangeMemNonunits z w m b ≤ (1 + 2 * m * n) * c := by
  have hpos : ∀ x : ℝ, log x ≤ c → log⁺ x ≤ c := fun x hx => by
    rw [Real.posLog_def]
    exact max_le hc0 hx
  have h2 : ∑ l, log⁺ (w.norm (z.val (X.τ l))) ≤ n * c := by
    calc _ ≤ ∑ _l : Fin n, c := Finset.sum_le_sum fun l _ => hpos _ (hτ l)
      _ = n * c := by simp
  have h3 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (X.τ l))) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h1 := hpos _ hb
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  unfold submoduleInProof_4.rangeMemNonunits
  constructor
  · have := mul_nonneg hm h3
    linarith [Real.posLog_nonneg (x := w.norm (z.val b))]
  · have := mul_le_mul_of_nonneg_left h2 hm
    linarith

private theorem supportGt_7 {α : Type} {f : α → ℝ} (r : ℝ) (h : f.support.Finite) :
    (fun a => r * f a).support.Finite :=
  h.subset fun a ha h0 => ha (by simp only [h0, mul_zero])

private theorem elimEqSum_5 {α β : Type} {c : β → ℝ} (hc : c.support.Finite) :
    ∑ᶠ w : α ⊕ β, Sum.elim (fun _ => (0 : ℝ)) c w = ∑ᶠ v, c v := by
  rw [finsum_eq_sum c hc, finsum_eq_sum_of_support_subset _ (s := hc.toFinset.map Function.Embedding.inr) ?_]
  · rw [Finset.sum_map]
    rfl
  · rintro (a | v) h
    · simp at h
    · simpa using h

theorem liftCondition_173 : LiftCondition_207 := by
  intro hP hM hB G G' hL logHeightInProof_8 analyticAtInProof_74 errInProof_16 extInProof_4 s
  have hG := hL.1
  set s₁ := s + 2 with hs₁
  set s₂ := 2 * (1 + 2 * (s * s)) * G s₁ with hs₂
  set s₃ := G s₂ with hs₃
  have hb := addLeMul_28 hG
  set a₁ := G s with ha₁
  set a₂ := G a₁ with ha₂
  set a₃ := G a₂ with ha₃
  set a₄ := G a₃ with hHahnSeriesIdentity_3
  set a₅ := G a₄ with mulFinsum
  set a₆ := G a₅ with hHahnSeriesIdentity_4
  set a₇ := G a₆ with mulFinsum_2
  set a₈ := G a₇ with mulFinsum_3
  have h₀ := hb s
  have h₁ := hb a₁
  have h₂ := hb a₂
  have h₃ := hb a₃
  have h₆ := hb a₆
  have h₇ := hb a₇
  have h₈ := hb a₈
  have hA : s₁ + 2 ≤ G s₁ := by have := hb s₁; omega
  have e2 : G s₁ ≤ a₂ := hG.1 (by omega)
  have hk : 2 * (1 + 2 * (s * s)) ≤ a₃ := by omega
  have logLeMul : s₂ ≤ a₄ := (Nat.mul_le_mul hk (e2.trans (by omega))).trans h₃.2
  have addBound_3 : s₃ ≤ a₅ := hG.1 logLeMul
  have addLePow_2 : G s₃ ≤ a₆ := hG.1 addBound_3
  have hFactorialEqFactorialBound : (G s₂).factorial ≤ a₆ := (factorialBound_49 hG s₃).trans addLePow_2
  have hBC : s₂ + 2 ≤ s₃ := by have := hb s₂; omega
  have hAB : G s₁ ≤ s₂ := Nat.le_mul_of_pos_left _ (by positivity)
  have hsa : s ≤ a₆ := by
    have := hb a₄; have := hb a₅; omega
  have powerSeriesCardLe : s * G s₃ ≤ G a₆ := (Nat.mul_le_mul hsa addLePow_2).trans h₆.2
  have hMulEqMulLeMul_9 : s * s ≤ G a₆ := (Nat.mul_le_mul hsa hsa).trans h₆.2
  have argumentInProof_5 : s * s * ((G s₂).factorial + s) ≤ G a₇ := (Nat.mul_le_mul hMulEqMulLeMul_9 (by omega)).trans h₇.2
  have dimInProof_3 : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G a₈ := by omega
  have hC : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G' s := dimInProof_3.trans (matrixLeLift hL (k := 9) (by norm_num) s)
  have hPowIdentity_268 : G s₁ ≤ G' s := e2.trans (matrixLeLift hL (k := 2) (by norm_num) s)
  have hAddBoundIdentity_6 : G s₂ ≤ G' s := addBound_3.trans (matrixLeLift hL (k := 5) (by norm_num) s)
  have hMulFinsum : G s₃ ≤ G' s := addLePow_2.trans (matrixLeLift hL (k := 6) (by norm_num) s)
  refine ⟨(G s₂).factorial, Nat.factorial_dvd_factorial (by omega), ?_⟩
  intro n m X F E _ _ _ _ _ _ z S b hO hm0 hms hd hz hSfLeMul hbfin hinf hfin
  set N := (G s₂).factorial with hN
  have hn : n ≤ s := hO.1
  have hz₁ : X.FilterCondition z (G s₁) := filterCondition_2 hPowIdentity_268 hz
  have hz₂ : X.FilterCondition z (G s₂) := filterCondition_2 hAddBoundIdentity_6 hz
  have hAlgebraMapIdentity_36 : X.FilterCondition z (G s₃) := filterCondition_2 hMulFinsum hz
  have hSubmoduleIdentity_33 : IndexMatrixCondition s₂ X.τ := basisInProof_10 (by omega) hO
  have hBasisIdentity_4 : IndexMatrixCondition s₃ X.τ := basisInProof_10 (by omega) hO
  obtain ⟨c, hSupportGtLog, hc, logInProof_168⟩ := hB F E S N hSfLeMul (Nat.factorial_pos _)
  obtain ⟨countablePolynomial, hCountablePolynomial, hCountablePolynomial_4, hcP⟩ := logHeightInProof_8 s₁ n X E z (by omega) hz₁
  have hbs : ∀ w, AlgOfSize s X.τ (b w) := by
    rintro (v | v)
    · exact (hinf v).2.1
    · by_cases h : v ∈ aevalEqZero_3 E S ∨ v (N : E) ≠ 1
      · exact ((hfin v).1 h).2.1
      · push Not at h
        exact algOfSize_75 hM ((hfin v).2 h.1 h.2)
  let P : Place E → ℝ := fun w => X.rangeMemNonunits z w m (b w)
  let cc : Place E → ℝ := Sum.elim (fun _ => 0) c
  let ℓ : Place E → ℝ := fun w => (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w
  have hMvPolynomialEqZero_2 : ∀ w, 0 ≤ P w ∧ P w ≤ (1 + 2 * m * n) * countablePolynomial w := fun w =>
    algebraMapMembership_11 (hcP w).1 ((hcP w).2 _ (algOfSize (by omega) (hbs w)))
      (fun l => (hcP w).2 _ (algOfSize (by omega) (algOfSizeGtAlgebraMap_3 X l)))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have differentiableOnEqExp : ∀ w, X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val w s m (b w) → cc w = w.normFinrank →
      ∃ u, X.OrthonormalCondition s₃ u ∧ ℓ w ≤ X.logNormInProof z w u + log (w.bound (factorial s₃)) := by
    intro w hw algebraMapInProof_149
    obtain ⟨u, hu, hle⟩ := (analyticAtInProof_74 s₂ n m X (b w) E z w hSubmoduleIdentity_33 (by omega) hz₂).1 (abcStatementRelativeInequalityAt_2 (by omega) hw)
    refine ⟨u, hu, ?_⟩
    have hb0Impl : 0 ≤ log (w.bound (factorial s₃)) := Real.log_nonneg ((hP E).2.1 w _ 1).1
    have hmb : log (w.bound (factorial s₃)) ≤ m * log (w.bound (factorial s₃)) := le_mul_of_one_le_left hb0Impl hm1
    have hP0 : 0 ≤ P w / (s₂ + 1) := div_nonneg (hMvPolynomialEqZero_2 w).1 (by positivity)
    show (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w ≤ _
    rw [algebraMapInProof_149, sub_le_iff_le_add, div_le_iff₀ hmpos]
    linarith
  have hfr : ∀ w, ∃ u, X.OrthonormalCondition s₃ u ∧ ℓ w ≤ X.logNormInProof z w u + log (w.bound (factorial s₃)) := by
    rintro (v | v)
    · exact differentiableOnEqExp _ (hinf v) rfl
    · by_cases h : v ∈ aevalEqZero_3 E S ∨ v (N : E) ≠ 1
      · exact differentiableOnEqExp _ ((hfin v).1 h) ((hc v).1 h)
      · push Not at h
        obtain ⟨u, c', hu, hc', hle⟩ := errInProof_16 s₂ n m X (b (.inr v)) F E z v (overMonomial (by omega) hO) (by omega) hz₂
          h.2 (hbFam (by omega) ((hfin v).2 h.1 h.2))
        refine ⟨u, hu, ?_⟩
        have hcc : c' ≤ c v := by
          rcases hc' with ⟨rfl, hsvImpl⟩ | hMulLeMulOfNonnegLeftIdentity_2
          · exact (hc v).2.1 hsvImpl
          · exact (hc v).2.2 c' hMulLeMulOfNonnegLeftIdentity_2
        have hb0Impl : 0 ≤ log (Place.bound (.inr v : Place E) (factorial s₃)) := Real.log_nonneg ((hP E).2.1 _ _ 1).1
        have hmcImpl := mul_le_mul_of_nonneg_left hcc hmpos.le
        show (log (v (z.val (b (.inr v)))) - X.rangeMemNonunits z (.inr v) m (b (.inr v)) / (s₂ + 1)) / m - c v ≤ _
        rw [sub_le_iff_le_add, div_le_iff₀ hmpos]
        have := mul_nonneg hmpos.le hb0Impl
        linarith
  have hSupportEqImage : cc.support.Finite := (hSupportGtLog.image Sum.inr).subset (by
    rintro (a | v) h
    · simp [cc] at h
    · exact ⟨v, h, rfl⟩)
  have hFinitePlaceIdentity_5 : P.support.Finite := hCountablePolynomial.subset fun w hw h0 =>
    hw (le_antisymm (by simpa [h0] using (hMvPolynomialEqZero_2 w).2) (hMvPolynomialEqZero_2 w).1)
  have hPlaceIdentity_7 : (fun w : Place E => log (w.norm (z.val (b w)))).support.Finite :=
    hbfin.subset fun w hw h1 => hw (by simp only [h1, Real.log_one])
  have hSupportIdentity_11 : ℓ.support.Finite := by
    refine ((hPlaceIdentity_7.union hFinitePlaceIdentity_5).union hSupportEqImage).subset fun w hw => ?_
    by_contra hw'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hw'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
    exact hw (by simp [ℓ, h1, h2, h3])
  have hmainImpl := extInProof_4 s₃ n X E z hBasisIdentity_4 (by omega) hAlgebraMapIdentity_36 ℓ hSupportIdentity_11 hfr
  have hdec : (fun w : Place E => log (w.norm (z.val (b w)))) =
      fun w => (m : ℝ) * ℓ w + ((m : ℝ) * cc w + ((s₂ : ℝ) + 1)⁻¹ * P w) := by
    funext w
    simp only [ℓ]
    field_simp
    ring
  have hcc : ∑ᶠ w, cc w = ∑ᶠ v, c v := elimEqSum_5 hSupportGtLog
  have hsum : ∑ᶠ w : Place E, log (w.norm (z.val (b w))) =
      m * ∑ᶠ w, ℓ w + (m * ∑ᶠ v, c v + ((s₂ : ℝ) + 1)⁻¹ * ∑ᶠ w, P w) := by
    rw [hdec, finsum_add_distrib (supportGt_7 _ hSupportIdentity_11)
        (((supportGt_7 _ hSupportEqImage).union (supportGt_7 _ hFinitePlaceIdentity_5)).subset
          (Function.support_add _ _)),
      finsum_add_distrib (supportGt_7 _ hSupportEqImage) (supportGt_7 _ hFinitePlaceIdentity_5),
      ← mul_finsum, ← mul_finsum, ← mul_finsum, hcc]
  have hh := heightNonneg hP z
  have hAevalIdentity_9 : ∑ᶠ w, P w ≤ (1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.heightImpl z)) :=
    calc ∑ᶠ w, P w ≤ ∑ᶠ w, (1 + 2 * m * n : ℝ) * countablePolynomial w :=
          finsum_le_finsum hFinitePlaceIdentity_5 (supportGt_7 _ hCountablePolynomial) fun w => (hMvPolynomialEqZero_2 w).2
      _ = (1 + 2 * m * n) * ∑ᶠ w, countablePolynomial w := (mul_finsum _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hCountablePolynomial_4 (by positivity)
  have hdr : (finrank ℚ E : ℝ) ≤ s := by exact_mod_cast hd
  have hMLeR_2 : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hEF : (finrank F E : ℝ) ≤ finrank ℚ E := by
    have : finrank F E ≤ finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast this
  have f1 : (m : ℝ) * (X.heightImpl z / (s₃ + 1)) ≤ X.heightImpl z / 2 := by
    have h2 : 2 * G s₁ ≤ s₂ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by positivity))
    have h3 : (2 * s + 2 : ℝ) ≤ s₃ := by exact_mod_cast (by omega : 2 * s + 2 ≤ s₃)
    have h4 : (m : ℝ) / (s₃ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (X.heightImpl z / (s₃ + 1)) = X.heightImpl z * (m / (s₃ + 1)) := by ring
      _ ≤ X.heightImpl z * (1 / 2) := mul_le_mul_of_nonneg_left h4 hh
      _ = X.heightImpl z / 2 := by ring
  have f2 : ((s₂ : ℝ) + 1)⁻¹ * ((1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.heightImpl z))) ≤
      (finrank ℚ E + X.heightImpl z) / 2 := by
    have hk : (1 + 2 * m * n) * G s₁ * 2 ≤ s₂ := by
      have : m * n ≤ s * s := Nat.mul_le_mul hms hn
      calc (1 + 2 * m * n) * G s₁ * 2 = 2 * (1 + 2 * (m * n)) * G s₁ := by ring
        _ ≤ 2 * (1 + 2 * (s * s)) * G s₁ := Nat.mul_le_mul_right _ (by omega)
    have hk' : ((1 + 2 * m * n : ℝ)) * G s₁ * 2 ≤ s₂ + 1 := by
      have : (((1 + 2 * m * n) * G s₁ * 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast hk
      push_cast at this
      linarith
    have hDenLeH : (0 : ℝ) ≤ finrank ℚ E + X.heightImpl z := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk' hDenLeH
    linarith
  have f3Impl : (m : ℝ) * G s₃ ≤ s * G s₃ := mul_le_mul_of_nonneg_right hMLeR_2 (Nat.cast_nonneg _)
  have f4 : (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) ≤ s * s * (N + s) := by
    have hGLeLamIdentity : log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
    have hLogEqLogLeSelf_2 : log (finrank F E : ℝ) ≤ finrank F E := Real.log_le_self (Nat.cast_nonneg _)
    have hY : log (N : ℝ) + log (finrank F E) ≤ N + s := by linarith
    have hmdImpl : (m : ℝ) * finrank ℚ E ≤ s * s := mul_le_mul hMLeR_2 hdr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) = (m * finrank ℚ E) * (log N + log (finrank F E)) := by
          ring
      _ ≤ (m * finrank ℚ E) * (N + s) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (s * s) * (N + s) := mul_le_mul_of_nonneg_right hmdImpl (by positivity)
  have hCr : (s : ℝ) * G s₃ + s * s * (N + s) + s ≤ G' s := by exact_mod_cast hC
  have g1 := mul_le_mul_of_nonneg_left hmainImpl hmpos.le
  have g2 : (m : ℝ) * ∑ᶠ v, c v ≤ m * (finrank F E * (primeSum S + log |(discr F : ℝ)|) +
      finrank ℚ E * (log N + log (finrank F E)) - log |(discr E : ℝ)|) :=
    mul_le_mul_of_nonneg_left (by linarith) hmpos.le
  have continuousLinearMapInProof := mul_le_mul_of_nonneg_left hAevalIdentity_9 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s₂ + 1))
  rw [hsum]
  linarith

end Arithmetic.MilnorWood.Cone
