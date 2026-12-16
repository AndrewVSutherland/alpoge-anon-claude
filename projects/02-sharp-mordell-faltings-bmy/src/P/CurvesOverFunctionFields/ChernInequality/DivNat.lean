import P.CurvesOverFunctionFields.ChernInequality.ASubmodule

noncomputable section

namespace Arithmetic.Parshin.PowBoundAddBoundLamSqLeData

open Module

namespace divNatInProof

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

lemma comapSubmoduleIdentity_7 {X M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ η : ℝ, 0 < η → X ≤ M * (δ + η) ^ 2) : X ≤ 4 * M * δ ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have := h δ hδ
    nlinarith
  · subst hδ
    by_contra hX
    push Not at hX
    have hClosedBallMembership : 0 < X := by nlinarith
    have hValueNonneg_21 : 0 < min 1 (X / (M + 1)) := lt_min one_pos (div_pos hClosedBallMembership (by linarith))
    have hOneBound_22 : min 1 (X / (M + 1)) ≤ 1 := min_le_left _ _
    have hLe_52 : min 1 (X / (M + 1)) ≤ X / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at hLe_52
    have := h _ hValueNonneg_21
    nlinarith [mul_le_mul_of_nonneg_left hOneBound_22 (mul_nonneg hM hValueNonneg_21.le)]

lemma mulLeAdd_61 {ρ r1 t g d d1 δ η : ℝ} (hρ : 0 < ρ) (ht0Impl : 0 ≤ t) (ht1Impl : t ≤ r1)
    (hr1 : r1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : ρ * g - t * d ≤ δ)
    (h1 : δ - η ≤ ρ * d1 - r1 * d) : r1 * g ≤ t * d1 + (δ + η) := by
  have hCoeffIdentity_12 : 0 ≤ r1 := ht0Impl.trans ht1Impl
  have k : ρ * (r1 * g) ≤ ρ * (t * d1 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB hCoeffIdentity_12, mul_le_mul_of_nonneg_left h1 ht0Impl,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - r1 + t) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - t) hη]
  exact le_of_mul_le_mul_left k hρ

lemma mulLeAdd_55 {r1 r2 u g d1 d2 δ η : ℝ} (hr1 : 0 ≤ r1) (hr2Impl : 0 < r2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ r2) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hB : (r1 + r2) * (d1 + g) - (r1 + u) * (d1 + d2) ≤ δ)
    (h1 : δ - η ≤ (r1 + r2) * d1 - r1 * (d1 + d2)) : r2 * g ≤ u * d2 + (δ + η) := by
  have hρ : 0 < r1 + r2 := by linarith
  have k : (r1 + r2) * (r2 * g) ≤ (r1 + r2) * (u * d2 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB hr2Impl.le,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ r2 - u),
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + r2 - u) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + u) hη]
  exact le_of_mul_le_mul_left k hρ

lemma valDual {P P0 r1 r2 R C X d1 d2 matrixInProof_32 E : ℝ} (hP0 : 0 < P0) (logHeightInProof_11 : P0 ≤ P) (hr1 : 1 ≤ r1)
    (hr2Impl : 1 ≤ r2) (hR : r1 + r2 ≤ R) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hidImpl : r1 * r2 * X = (r1 + r2) * r2 * d1 + (r1 + r2) * r1 * d2 + matrixInProof_32)
    (h1 : P * d1 ≤ C * E) (h2 : P * d2 ≤ C * E) (h3 : P * matrixInProof_32 ≤ E) :
    P0 * X ≤ (2 * R ^ 2 * C + 1) * E := by
  have hR0Impl : 0 ≤ R := by linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC hE
  have hPowEqMulNonneg_26 : 0 ≤ R ^ 2 * (C * E) := mul_nonneg (sq_nonneg R) hCE
  rcases le_or_gt X 0 with hX | hX
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0.le, hX⟩)]
  · have hP : 0 < P := hP0.trans_le logHeightInProof_11
    have a1 : P0 * X ≤ P * X := mul_le_mul_of_nonneg_right logHeightInProof_11 hX.le
    have a2 : P * X ≤ P * (r1 * r2 * X) := by
      have h12 : 1 ≤ r1 * r2 := by nlinarith
      have : X ≤ r1 * r2 * X := by nlinarith
      exact mul_le_mul_of_nonneg_left this hP.le
    have a3 : P * (r1 * r2 * X) =
        (r1 + r2) * r2 * (P * d1) + (r1 + r2) * r1 * (P * d2) + P * matrixInProof_32 := by
      rw [hidImpl]; ring
    have b1Impl : (r1 + r2) * r2 ≤ R ^ 2 := by nlinarith
    have b2Impl : (r1 + r2) * r1 ≤ R ^ 2 := by nlinarith
    have c1 : (r1 + r2) * r2 * (P * d1) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right b1Impl hCE)
    have c2 : (r1 + r2) * r1 * (P * d2) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h2 (by nlinarith)).trans (mul_le_mul_of_nonneg_right b2Impl hCE)
    nlinarith

lemma finrankBound_2 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    (finrank K A : ℝ) ≤ finrank K B := by
  have := hf
  exact_mod_cast Submodule.finrank_mono h

lemma valueNonneg_36 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) : 0 ≤ finrankLeMinpoly A B := by
  unfold finrankLeMinpoly; linarith [finrankBound_2 hf h]

lemma hSLe (hf : Module.Finite K W) {A B C : Submodule K W} (h : B ≤ C) :
    finrankLeMinpoly A B ≤ finrankLeMinpoly A C := by
  unfold finrankLeMinpoly; linarith [finrankBound_2 hf h]

lemma finrankIdentity_58 (A B C : Submodule K W) : finrankLeMinpoly A C = finrankLeMinpoly A B + finrankLeMinpoly B C := by
  unfold finrankLeMinpoly; ring

lemma aIdentity_160 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    ∃ n : ℕ, finrankLeMinpoly A B = n ∧ (n = 0 → A = B) := by
  have := hf
  have hm : finrank K A ≤ finrank K B := Submodule.finrank_mono h
  refine ⟨finrank K B - finrank K A, ?_, fun h0 => Submodule.eq_of_le_of_finrank_eq h (by omega)⟩
  unfold finrankLeMinpoly; push_cast [hm]; ring

lemma addIdentity_952 (Z : NumberFieldLogHeightCondition K W N) (s : ℝ) (A B C : Submodule K W) :
    ringHomEqSupport Z s A C = ringHomEqSupport Z s A B + ringHomEqSupport Z s B C := by
  simp only [ringHomEqSupport, map_sub]; ring

lemma subEqPow_7 {Z : NumberFieldLogHeightCondition K W N} (hZImpl : Z.ModelCondition) (a b : ℚ) (x y : N) :
    Z.B (a • x - b • y) (a • x - b • y) =
      (a : ℝ) ^ 2 * Z.B x x - 2 * a * b * Z.B x y + (b : ℝ) ^ 2 * Z.B y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  rw [hZImpl.symm y x]; ring

lemma mulIdentity_740 (Z : NumberFieldLogHeightCondition K W N) (A B C : Submodule K W) (s : ℝ) (a b : ℚ) :
    Z.B Z.H (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) +
      s * Z.B Z.f (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) =
      a * ringHomEqSupport Z s A B - b * ringHomEqSupport Z s B C := by
  simp only [ringHomEqSupport, map_sub, map_smul, Rat.smul_def]; ring

lemma mulEqAdd_145 {Z : NumberFieldLogHeightCondition K W N} (hZImpl : Z.ModelCondition) (A B C : Submodule K W) (a b : ℚ)
    (ha : (a : ℝ) = finrankLeMinpoly B C) (hb : (b : ℝ) = finrankLeMinpoly A B) :
    finrankLeMinpoly A B * finrankLeMinpoly B C * metricStrictBound Z A C = (finrankLeMinpoly A B + finrankLeMinpoly B C) * finrankLeMinpoly B C * metricStrictBound Z A B +
      (finrankLeMinpoly A B + finrankLeMinpoly B C) * finrankLeMinpoly A B * metricStrictBound Z B C +
      Z.B (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B))
        (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) := by
  rw [subEqPow_7 hZImpl, ha, hb]
  have hc : Z.c C - Z.c A = (Z.c B - Z.c A) + (Z.c C - Z.c B) := by abel
  have hr : finrankLeMinpoly A C = finrankLeMinpoly A B + finrankLeMinpoly B C := finrankIdentity_58 A B C
  simp only [metricStrictBound, hc, hr, map_add, LinearMap.add_apply]
  rw [hZImpl.symm (Z.c C - Z.c B) (Z.c B - Z.c A)]
  ring


lemma addNonpos_5 (Z : NumberFieldLogHeightCondition K W N) (hZImpl : Z.ModelCondition) {s : ℝ} (hs : 0 ≤ s) {A A' : Submodule K W}
    (hIntegrableGtMul_2 : A ≤ A') (hallImpl : ∀ A'', A ≤ A'' → A'' ≤ A' →
      finrankLeMinpoly A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ finrankLeMinpoly A A'' * Z.B Z.f (Z.c A' - Z.c A)) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * metricStrictBound Z A A' ≤ 0 := by
  have hb := hZImpl.hABound A A' hIntegrableGtMul_2 hallImpl
  have hd : metricStrictBound Z A A' ≤ 0 := by unfold metricStrictBound; linarith
  have hP0 : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [hZImpl.mNePolynomial.1, hZImpl.mNePolynomial.2]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0, hd⟩)]

lemma polynomialIdentity_2 (Z : NumberFieldLogHeightCondition K W N) (hZImpl : Z.ModelCondition) (he : 0 < Z.B Z.f Z.H)
    (hidx : ∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤
      (Z.B Z.H D + s * Z.B Z.f D) ^ 2)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ih : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' → finrankLeMinpoly A A' ≤ (r : ℝ) →
      (∀ A'', A ≤ A'' → A'' ≤ A' → finrankLeMinpoly A A' * ringHomEqSupport Z s A A'' ≤ finrankLeMinpoly A A'' * ringHomEqSupport Z s A A' + δ) →
      (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * metricStrictBound Z A A' ≤ C * δ ^ 2)
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (A A' : Submodule K W) (hIntegrableGtMul_2 : A ≤ A')
    (hr : finrankLeMinpoly A A' ≤ ((r + 1 : ℕ) : ℝ))
    (hyp : ∀ A'', A ≤ A'' → A'' ≤ A' → finrankLeMinpoly A A' * ringHomEqSupport Z s A A'' ≤ finrankLeMinpoly A A'' * ringHomEqSupport Z s A A' + δ) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * metricStrictBound Z A A' ≤
      4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1) * δ ^ 2 := by
  have hf := hZImpl.fin
  push_cast at hr
  have hM : 0 ≤ 2 * ((r : ℝ) + 1) ^ 2 * C + 1 := by
    linarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]
  have kInProof : 0 ≤ finrankLeMinpoly A A' := valueNonneg_36 hf hIntegrableGtMul_2
  by_cases hallImpl : ∀ A'', A ≤ A'' → A'' ≤ A' →
      finrankLeMinpoly A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ finrankLeMinpoly A A'' * Z.B Z.f (Z.c A' - Z.c A)
  · have := addNonpos_5 Z hZImpl hs hIntegrableGtMul_2 hallImpl
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM) (sq_nonneg δ)]
  push Not at hallImpl
  obtain ⟨A0Impl, hNormNonnegIdentity, hMapEqZeroIffIdentity, hMulNeMulNeZero_4⟩ := hallImpl
  obtain ⟨e1, he1⟩ : ∃ e1 : Submodule K W → ℝ, ∀ B, e1 B =
      finrankLeMinpoly A A' * Z.B Z.f (Z.c B - Z.c A) - finrankLeMinpoly A B * Z.B Z.f (Z.c A' - Z.c A) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Submodule K W → ℝ, ∀ t B, x t B =
      finrankLeMinpoly A A' * ringHomEqSupport Z t A B - finrankLeMinpoly A B * ringHomEqSupport Z t A A' := ⟨_, fun _ _ => rfl⟩
  have hlinImpl : ∀ t B, x t B = x 0 B + t * e1 B := by
    intro t B; rw [hx, hx, he1]; simp only [ringHomEqSupport]; ring
  have hMulLeMulOfNonnegLeftIdentity_6 : 0 < e1 A0Impl := by rw [he1]; linarith
  obtain ⟨C0, hC0Impl⟩ := hZImpl.bound
  obtain ⟨affineHeightIdeal, hAddNonnegIdentity_3, hAddIdentity_11⟩ : ∃ affineHeightIdeal : ℝ, 0 ≤ affineHeightIdeal ∧ ∀ B, A ≤ B → B ≤ A' → e1 B ≤ affineHeightIdeal := by
    refine ⟨max (finrankLeMinpoly A A' * (C0 - Z.B Z.f (Z.c A)) + finrankLeMinpoly A A' * |Z.B Z.f (Z.c A' - Z.c A)|) 0,
      le_max_right _ _, fun B h1 h2 => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hsub : Z.B Z.f (Z.c B - Z.c A) = Z.B Z.f (Z.c B) - Z.B Z.f (Z.c A) := map_sub _ _ _
    have hr0 := valueNonneg_36 hf h1
    have hr1 : finrankLeMinpoly A B ≤ finrankLeMinpoly A A' := hSLe hf h2
    rw [he1, hsub]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (hC0Impl B) (Z.B Z.f (Z.c A))) kInProof,
      mul_le_mul_of_nonneg_left (neg_abs_le (Z.B Z.f (Z.c A' - Z.c A))) hr0,
      mul_le_mul_of_nonneg_right hr1 (abs_nonneg (Z.B Z.f (Z.c A' - Z.c A)))]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ :=
    ⟨{t | s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ}, fun _ => Iff.rfl⟩
  have hsS : s ∈ S := (hS s).2 ⟨le_rfl, fun B h1 h2 => by rw [hx]; linarith [hyp B h1 h2]⟩
  have hbdd : BddAbove S := by
    refine ⟨(δ - x 0 A0Impl) / e1 A0Impl, fun t ht => ?_⟩
    have := ((hS t).1 ht).2 A0Impl hNormNonnegIdentity hMapEqZeroIffIdentity
    rw [hlinImpl t A0Impl] at this
    rw [le_div_iff₀ hMulLeMulOfNonnegLeftIdentity_6]; linarith
  have hs1 : s ≤ sSup S := le_csSup hbdd hsS
  have hSSupEqBy : ∀ B, A ≤ B → B ≤ A' → x (sSup S) B ≤ δ := by
    intro B h1 h2
    rcases le_or_gt (e1 B) 0 with hb | hb
    · have := ((hS s).1 hsS).2 B h1 h2
      rw [hlinImpl s B] at this; rw [hlinImpl (sSup S) B]
      linarith [mul_le_mul_of_nonpos_right hs1 hb]
    · have : sSup S ≤ (δ - x 0 B) / e1 B := by
        refine csSup_le ⟨s, hsS⟩ fun t ht => ?_
        have := ((hS t).1 ht).2 B h1 h2
        rw [hlinImpl t B] at this
        rw [le_div_iff₀ hb]; linarith
      rw [le_div_iff₀ hb] at this; rw [hlinImpl (sSup S) B]; linarith
  have hs1' : 0 ≤ sSup S := hs.trans hs1
  refine comapSubmoduleIdentity_7 hM hδ fun η hη => ?_
  have ht : 0 < η / (affineHeightIdeal + 1) := div_pos hη (by linarith)
  have hValueEqZero_37 : η / (affineHeightIdeal + 1) * affineHeightIdeal ≤ η := by
    have : η / (affineHeightIdeal + 1) * (affineHeightIdeal + 1) = η := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnot : sSup S + η / (affineHeightIdeal + 1) ∉ S := fun h => by
    have := le_csSup hbdd h; linarith
  rw [hS] at hnot
  push Not at hnot
  obtain ⟨B, hB1, hB2, hordle⟩ := hnot (by linarith)
  have hlo : δ - η ≤ x (sSup S) B := by
    rw [hlinImpl (sSup S) B]; rw [hlinImpl _ B] at hordle
    linarith [mul_le_mul_of_nonneg_left (hAddIdentity_11 B hB1 hB2) ht.le]
  have hhi : x (sSup S) B ≤ δ := hSSupEqBy B hB1 hB2
  obtain ⟨n1, hn1, hMIdentity_6⟩ := aIdentity_160 hf hB1
  obtain ⟨n2Impl, hn2, hAIdentity_6⟩ := aIdentity_160 hf hB2
  have hr1 : 1 ≤ finrankLeMinpoly A B := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · exfalso
      have hAB := hMIdentity_6 h0
      subst hAB
      rw [hx] at hordle
      simp [ringHomEqSupport, finrankLeMinpoly] at hordle
      linarith
    · rw [hn1]; exact_mod_cast h0
  have hr2Impl : 1 ≤ finrankLeMinpoly B A' := by
    rcases Nat.eq_zero_or_pos n2Impl with h0 | h0
    · exfalso
      have hAB := hAIdentity_6 h0
      subst hAB
      rw [hx, sub_self] at hordle
      linarith
    · rw [hn2]; exact_mod_cast h0
  have hsplit : finrankLeMinpoly A A' = finrankLeMinpoly A B + finrankLeMinpoly B A' := finrankIdentity_58 A B A'
  have hSSupIdentity_3 : ringHomEqSupport Z (sSup S) A A' = ringHomEqSupport Z (sSup S) A B + ringHomEqSupport Z (sSup S) B A' :=
    addIdentity_952 Z _ A B A'
  have hScIdentity_5 := hlo
  rw [hx, hsplit, hSSupIdentity_3] at hScIdentity_5
  have hLtOfLtOfLeIdentity_2 := hhi
  rw [hx, hsplit, hSSupIdentity_3] at hLtOfLtOfLeIdentity_2
  have ih1 := ih (sSup S) (δ + η) hs1' (by linarith) A B hB1 (by linarith)
    (fun B' h1 h2 => by
      have := hSSupEqBy B' h1 (h2.trans hB2)
      rw [hx] at this
      have hl := hlo
      rw [hx] at hl
      exact mulLeAdd_61 (by linarith) (valueNonneg_36 hf h1) (hSLe hf h2) (by linarith) hδ hη.le
        this hl)
  have ih2 := ih (sSup S) (δ + η) hs1' (by linarith) B A' hB2 (by linarith)
    (fun B' h1 h2 => by
      have := hSSupEqBy B' (hB1.trans h1) h2
      rw [hx, hsplit, hSSupIdentity_3, addIdentity_952 Z _ A B B', finrankIdentity_58 A B B'] at this
      have hu1 : finrankLeMinpoly B B' ≤ finrankLeMinpoly B A' := hSLe hf h2
      exact mulLeAdd_55 (by linarith) (by linarith) (valueNonneg_36 hf h1) hu1 hδ hη.le this hScIdentity_5)
  have ha : ((n2Impl : ℚ) : ℝ) = finrankLeMinpoly B A' := by rw [hn2]; push_cast; rfl
  have hb : ((n1 : ℚ) : ℝ) = finrankLeMinpoly A B := by rw [hn1]; push_cast; rfl
  have hidImpl := mulEqAdd_145 hZImpl A B A' (n2Impl : ℚ) (n1 : ℚ) ha hb
  have hxi := hidx (sSup S) hs1' ((n2Impl : ℚ) • (Z.c B - Z.c A) - (n1 : ℚ) • (Z.c A' - Z.c B))
  rw [mulIdentity_740 Z A B A' (sSup S) (n2Impl : ℚ) (n1 : ℚ), ha, hb] at hxi
  have hsq : (finrankLeMinpoly B A' * ringHomEqSupport Z (sSup S) A B - finrankLeMinpoly A B * ringHomEqSupport Z (sSup S) B A') ^ 2 ≤ (δ + η) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine valDual (P := Z.B Z.H Z.H + 2 * sSup S * Z.B Z.f Z.H)
    (by linarith [hZImpl.mNePolynomial.1, mul_nonneg hs he.le])
    (by linarith [mul_le_mul_of_nonneg_right hs1 he.le]) hr1 hr2Impl (by linarith) hC (sq_nonneg _)
    ?_ ih1 ih2 (hxi.trans hsq)
  exact hidImpl

end divNatInProof

theorem divNatInProof : CardCarrierCondition_4 := by
  intro hI K W N _ _ _ _ _ Z hZImpl
  obtain ⟨he, hidx, -, -⟩ := hI K W N Z hZImpl
  intro r
  induction r with
  | zero =>
    refine ⟨0, le_refl _, fun s δ hs hδ A A' hIntegrableGtMul_2 hr _ => ?_⟩
    have hr0 : finrankLeMinpoly A A' = 0 :=
      le_antisymm (by exact_mod_cast hr) (divNatInProof.valueNonneg_36 hZImpl.fin hIntegrableGtMul_2)
    have := divNatInProof.addNonpos_5 Z hZImpl hs hIntegrableGtMul_2 (fun B h1 h2 => by
      have hB : finrankLeMinpoly A B = 0 :=
        le_antisymm (hr0 ▸ divNatInProof.hSLe hZImpl.fin h2) (divNatInProof.valueNonneg_36 hZImpl.fin h1)
      rw [hr0, hB]; simp)
    simpa using this
  | succ r ih =>
    obtain ⟨C, hC, hCr⟩ := ih
    refine ⟨4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1), ?_, fun s δ hs hδ A A' hIntegrableGtMul_2 hr hyp =>
      divNatInProof.polynomialIdentity_2 Z hZImpl he hidx r C hC hCr s δ hs hδ A A' hIntegrableGtMul_2 hr hyp⟩
    nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]

end Arithmetic.Parshin.PowBoundAddBoundLamSqLeData
