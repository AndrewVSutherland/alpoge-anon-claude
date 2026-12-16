module
public import P.EffectiveFunctionFields.BirationalPresentations.MvPolynomial
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

public section

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework NumberField Module AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations Arithmetic.V.DegreeOneTransfer MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (BallEtaleSizedIteratesData)
open DegreesCarrier DegreesCarrier_2
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

private lemma logBound_11 {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement.ht (x / y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  have h := Height.logHeight₁_mul_le x y⁻¹
  rw [Height.logHeight₁_inv, ← div_eq_mul_inv] at h
  unfold AbcStatement.ht
  rw [← add_div]
  gcongr

private lemma logBound_106 {x : ℝ} (hx : 1 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ 2 * x := by
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le (Nat.le_ceil _)
  rw [Real.log_le_iff_le_exp hpos]
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hlt := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private lemma addLePow_143 {G : ℕ → ℕ} (hG : ValuationCondition G) {g a b c : ℕ} (h : c + b + a ≤ g) :
    13 * a + 4 * a * b + c + 5 ≤ G (5 * g + 2) + 2 ∧ 2 * g + 2 * a + 6 ≤ G (5 * g + 2) + 2 ∧
      G (G (5 * g + 2) + 2) ≤ G^[99] g ∧
      2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) ≤ G^[99] g := by
  have hpowImpl := hG.2 (5 * g + 2)
  have hsq : (5 * g + 2 + 2) ^ 2 ≤ (5 * g + 2 + 2) ^ (5 * g + 2 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, h9Impl, -⟩ := iterateSuccPos G hG
  have up : ∀ {i j x}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij =>
    hx.trans (hmono _ _ g g hij le_rfl)
  have hg : ∀ i, g ≤ G^[i] g := fun i => up (i := 0) le_rfl (Nat.zero_le i)
  have hc : ∀ {m}, m ≤ 10 ^ 9 → ∀ i, 3 ≤ i → m ≤ G^[i] g := fun hm i hi => up (hm.trans (h9Impl g)) hi
  have hPowEqLeRfl_6 : 5 * g ≤ G^[4] g := (hHmonoArithmetic 3 g 5 g (hc (by norm_num) 3 le_rfl) (hg 3)).2.1
  have hgm : 5 * g + 2 ≤ G^[5] g := (hHmonoArithmetic 4 g _ 2 hPowEqLeRfl_6 (hc (by norm_num) 4 (by norm_num))).1
  have hX : G (5 * g + 2) ≤ G^[6] g := (hHmonoArithmetic 5 g _ _ hgm hgm).2.2.2.2.2
  have hg₁ : G (5 * g + 2) + 2 ≤ G^[7] g := (hHmonoArithmetic 6 g _ 2 hX (hc (by norm_num) 6 (by norm_num))).1
  have hPowEqIterateSuccApply : G (G (5 * g + 2) + 2) ≤ G^[8] g := (hHmonoArithmetic 7 g _ _ hg₁ hg₁).2.2.2.2.2
  have hg1 : g + 1 ≤ G^[7] g := (hHmonoArithmetic 6 g g 1 (hg 6) (hc (by norm_num) 6 (by norm_num))).1
  have h1 : (g + 1) * G (5 * g + 2) ≤ G^[8] g := (hHmonoArithmetic 7 g _ _ hg1 (up hX (by norm_num))).2.1
  have h4 : 4 * g ≤ G^[7] g := (hHmonoArithmetic 6 g 4 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1
  have hAckIdentity_2 : 4 * g * g ≤ G^[8] g := (hHmonoArithmetic 7 g _ _ h4 (hg 7)).2.1
  have hs : (g + 1) * G (5 * g + 2) + 4 * g * g ≤ G^[9] g := (hHmonoArithmetic 8 g _ _ h1 hAckIdentity_2).1
  have h2 : 2 * g ≤ G^[9] g :=
    up ((hHmonoArithmetic 6 g 2 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1) (by norm_num)
  exact ⟨by nlinarith, by nlinarith, up hPowEqIterateSuccApply (by norm_num),
    up (hHmonoArithmetic 9 g _ _ h2 hs).2.1 (by norm_num)⟩

private lemma addNeLogDiscr {G : ℕ → ℕ} (bGt : NumberFieldMaxCondition) (merge : CardNumberFieldCondition G) {ζ φ : Type}
    [Fintype ζ] [Fintype φ] {g : ℕ} (hcard : card ζ + card φ ≤ g) {F : Type} [Field F]
    [NumberField F] (hd : finrank ℚ F ≤ g) {J r : ℝ} {z : φ → ζ → F} {β : φ → F}
    {a : InfinitePlace F → φ} {b : FinitePlace F → φ} (hr : logDiscr F ≤ r) (hRLeJ_2 : r ≤ J)
    (hz : ∀ f i, AbcStatement.ht (z f i) ≤ g * J) (hβ : ∀ f, β f ≠ 0 ∧ AbcStatement.ht (β f) ≤ g * J)
    (hfin : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ Real.exp r) :
    ∃ N ≤ G (5 * g + 2), ∃ (n : φ × Bool → Bool → 𝓞 F) (w : φ × Bool → Bool → ζ → 𝓞 F)
      (y c : φ × Bool → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f.1 i ∧ varLocalHeight (w f s i) ≤ ν + 2 * r) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (c f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ varLocalHeight U ≤ N * J ∧
      M ≠ 0 ∧ varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 =
        U * (∑ f, (c f : F) * n f false ^ (2 * g) / β f.1 +
          μ * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1) ∧
      finrank ℚ F * (ν' + 2 * g * ν) + infinitePlaceMult_2 β a b ≤ intLogHeight (Algebra.norm ℤ U) + N * logDiscr F := by
  obtain ⟨hD1, hlh⟩ := bGt F
  have hr1 : 1 ≤ r := hD1.trans hr
  set q : ℕ := ⌈Real.exp r⌉₊
  have hq : Real.exp r ≤ q := Nat.le_ceil _
  have hq0Impl : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq
  have hMulEqBy_163 : varLocalHeight (q : 𝓞 F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := hlh 0 0
    have h := hint q
    rw [Int.cast_natCast] at h
    rw [h, Arithmetic.intLogHeight, Int.cast_natCast, abs_of_nonneg hq0Impl.le, max_eq_right (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact logBound_106 hr1
  have hLogIdentity_169 : AbcStatement.ht (q : F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, hFinrankIdentity, -⟩ := hlh (q : 𝓞 F) 0
    simpa using hFinrankIdentity.trans hMulEqBy_163
  let z' : φ × Bool → ζ → F := fun f i => if f.2 then z f.1 i / q else z f.1 i
  have hz' : ∀ f i, AbcStatement.ht (z' f i) ≤ ((g : ℝ) + 2) * J := by
    rintro ⟨f, _ | _⟩ i
    · simp only [z', Bool.false_eq_true, ↓reduceIte]
      nlinarith [hz f i]
    · simp only [z', ↓reduceIte]
      nlinarith [logBound_11 (z f i) q, hz f i]
  have ha' : ∀ (v : InfinitePlace F) i, v (z' (a v, true) i) ≤ 1 := by
    intro v i
    simp only [z', ↓reduceIte, map_div₀, InfinitePlace.map_natCast]
    exact (div_le_one hq0Impl).mpr ((hinf v i).trans hq)
  have hb' : ∀ (w : FinitePlace F) i, w (z' (b w, false) i) ≤ 1 := by
    simpa [z'] using hfin
  have hCardEqBy_19 : card ζ + card (φ × Bool) + finrank ℚ F + 2 * g ≤ 5 * g + 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have hValueNonneg_31 : (g : ℝ) + 2 ≤ ((5 * g + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨N, hNle, hN⟩ := merge ζ (φ × Bool) _ (2 * g) _ _ hCardEqBy_19 hValueNonneg_31
  obtain ⟨n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', -, hLLeU, hM, hMDivisibility_2, hMemFilterDistinct, hΘ, hrel, hordImpl⟩ :=
    hN F rfl J z' (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false))
      (hr.trans hRLeJ_2) hz' (fun f => ⟨(hβ f.1).1, (hβ f.1).2.trans (by nlinarith)⟩) hb' ha'
  let w' : φ × Bool → Bool → ζ → 𝓞 F := fun f s i => if f.2 then (q : 𝓞 F) * w f s i else w f s i
  have hw' : ∀ f s i, (w' f s i : F) = n f s * z f.1 i ∧ varLocalHeight (w' f s i) ≤ ν + 2 * r := by
    rintro ⟨f, _ | _⟩ s i
    · refine ⟨by simpa [w', z'] using ((hn (f, false) s).2.2 i).1, ?_⟩
      simp only [w', Bool.false_eq_true, ↓reduceIte]
      linarith [((hn (f, false) s).2.2 i).2]
    · have h : (w (f, true) s i : F) = n (f, true) s * (z f i / q) := ((hn (f, true) s).2.2 i).1
      have hq' : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hq0Impl.ne')
      refine ⟨?_, ?_⟩
      · calc ((w' (f, true) s i : 𝓞 F) : F) = (q : F) * (w (f, true) s i : F) := by
              simp only [w', ↓reduceIte]
              push_cast
              ring
          _ = _ := by rw [h]; field_simp
      · simp only [w', ↓reduceIte]
        linarith [(hlh (q : 𝓞 F) (w (f, true) s i)).1, ((hn (f, true) s).2.2 i).2]
  refine ⟨N, hNle, n, w', y, c, U, M, μ, ν, ν', fun f s => ⟨(hn f s).1, (hn f s).2.1,
    fun i => hw' f s i⟩, hyc, hν, hν', hLLeU, hM, hMDivisibility_2, hMemFilterDistinct, hΘ, hrel, ?_⟩
  have horder : Arithmetic.V.infinitePlaceMult_2 (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false)) =
      infinitePlaceMult_2 β a b := rfl
  rw [horder] at hordImpl
  push_cast at hordImpl
  exact hordImpl

private lemma mulLtJ {g d N X E J r L O P γ ν ν' g₁ : ℝ} (hg : 0 ≤ g) (hd : d ≤ g)
    (inlInr : 0 ≤ N) (hNX : N ≤ X) (hL1Impl : 1 ≤ L) (hLr : L ≤ r) (hMulEqJ : E * r = J)
    (hT : 2 * g * ((g + 1) * X + 4 * g * g) ≤ E) (hg₁ : 2 * g ≤ g₁) (hJ0Impl : 0 < J)
    (hMulEqAdd_23 : γ * J = N * L + ν' + 2 * g * (ν + 2 * r)) (hP : P < d * γ * J + J / g₁)
    (hordImpl : d * (ν' + 2 * g * ν) + O ≤ P + N * L) : g * O < J := by
  have hMulEqZero_11 : d * γ * J = d * (N * L + ν' + 2 * g * (ν + 2 * r)) := by rw [mul_assoc, hMulEqAdd_23]
  have hO : O < (d + 1) * N * L + 4 * d * g * r + J / g₁ := by linarith
  rcases hg.eq_or_lt with hg0 | hGPos
  · rw [← hg0, zero_mul]
    exact hJ0Impl
  have hPolynomialDistinct_7 : 0 < g₁ := by linarith
  have h1 : (d + 1) * N * L ≤ (g + 1) * X * r :=
    mul_le_mul (mul_le_mul (by linarith) hNX inlInr (by linarith)) hLr (by linarith) (by nlinarith)
  have h2 : 4 * d * g * r ≤ 4 * g * g * r := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h3 : g * (J / g₁) ≤ J / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hPolynomialDistinct_7 two_pos]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ r)
  rw [hMulEqJ] at h4
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hGPos.le
  calc g * O < g * ((d + 1) * N * L + 4 * d * g * r + J / g₁) := mul_lt_mul_of_pos_left hO hGPos
    _ ≤ J := by linarith

theorem bGtMerge_2 : LiftValuationConditionCondition_3 := by
  intro bGt hGGIndepHspanHsize G G' hL merge measureIntegrable ι ζ φ _ _ _ S z β g hcard hS idealSpan_48 F _ _ hd J t a b hJImpl
    hzeroImpl hz hβ hfin hinf
  obtain ⟨hsize, hnum, hPowEqIterateSuccApply, hPowLeJ_5⟩ := addLePow_143 hL.1 (a := card φ) (b := card ζ)
    (c := card ι) (by omega)
  obtain ⟨hD1, hlh⟩ := bGt F
  have hE1 : (1 : ℝ) ≤ G' g := by
    obtain ⟨hlt, -, -, hmono, -⟩ := iterateSuccPos G hL.1
    have h1 : G^[1] g ≤ G^[99] g := hmono 1 99 g g (by norm_num) le_rfl
    have h2 := hlt g
    simp only [Function.iterate_one] at h1
    exact_mod_cast (show 1 ≤ G' g by have := hL.2 g; omega)
  have hE0 : (0 : ℝ) < G' g := by linarith
  have hJ0Impl : 0 < J := by nlinarith
  obtain ⟨r, aevalCoeff_6⟩ : ∃ r : ℝ, r = J / G' g := ⟨_, rfl⟩
  have hMulEqJ : (G' g : ℝ) * r = J := by rw [aevalCoeff_6, mul_div_cancel₀ _ hE0.ne']
  have hr : logDiscr F ≤ r := by rw [aevalCoeff_6, le_div_iff₀ hE0]; linarith
  have hRLeJ_2 : r ≤ J := by nlinarith
  have hLogEqBy_8 : ∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp r := by
    intro v i
    by_cases h0 : v (t (z (a v) i)) = 0
    · rw [h0]
      exact (Real.exp_pos r).le
    · have differentiableOnEqExp : Real.log (v (t (z (a v) i))) ≤ r := by
        rw [aevalCoeff_6, le_div_iff₀ hE0]
        linarith [hinf v i]
      calc _ ≤ |v (t (z (a v) i))| := le_abs_self _
        _ = Real.exp (Real.log _) := (Real.exp_log_eq_abs h0).symm
        _ ≤ Real.exp r := Real.exp_le_exp.2 differentiableOnEqExp
  obtain ⟨N, hNle, n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', hLLeU, hM, hMDivisibility_2, hMemFilterDistinct, hΘ, hrel,
    hordImpl⟩ := addNeLogDiscr bGt merge (by omega) hd hr hRLeJ_2 hz hβ hfin hLogEqBy_8
  let x : DegreesCarrier ζ φ → 𝓞 F := Sum.elim (fun q => n q.1 q.2) <|
    Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]
  have hzero' := aevalConditionGtElim (S := S) (z := z) (A := 2 * g) hzeroImpl (fun f => (hβ f).1)
    (fun f s => (hn f s).1) (fun f s i => ((hn f s).2.2 i).1) hM rfl hΘ hrel
  have hNX : (N : ℝ) ≤ G (5 * g + 2) := by exact_mod_cast hNle
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hxs : ∀ l, varLocalHeight (x l) ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
    have hNLeJ : (N : ℝ) * logDiscr F ≤ N * J := mul_le_mul_of_nonneg_left (hr.trans hRLeJ_2) inlInr
    have hbig : (N : ℝ) * J + 2 * J ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith
    rintro (⟨f, s⟩ | ⟨f, s, i⟩ | f | f | j)
    · exact ((hn f s).2.1.trans hν).trans (by linarith)
    · exact ((hn f s).2.2 i).2.trans (by linarith)
    · exact ((hyc f).1.trans hν').trans (by linarith)
    · exact (hyc f).2.trans (by linarith)
    · fin_cases j
      · exact hLLeU.trans (by linarith)
      · exact hMDivisibility_2.trans (by linarith)
      · exact hMemFilterDistinct.trans (by linarith)
  let τ : DegreesCarrier ζ φ → ℝ := fun l => varLocalHeight (x l) / J
  set γ : ℝ := (N * logDiscr F + ν' + 2 * g * (ν + 2 * r)) / J with hγ
  have hmult := idealSpan_23 (S := S) (z := z) (β := β) (k' := G (5 * g + 2) + 2)
    (τ := τ) (s := (ν + 2 * r) / J) (γ := γ) hGGIndepHspanHsize idealSpan_48 (by omega) (fun f => ⟨?_, fun i => ?_⟩)
    (fun f => ?_)
  rotate_left
  · exact div_le_div_of_nonneg_right ((hn f true).2.1.trans (by linarith)) hJ0Impl.le
  · exact div_le_div_of_nonneg_right ((hn f true).2.2 i).2 hJ0Impl.le
  · have key : varLocalHeight M + varLocalHeight (y f) + 2 * g * (ν + 2 * r) ≤ N * logDiscr F + ν' + 2 * g * (ν + 2 * r) := by
      linarith [(hyc f).1]
    calc varLocalHeight M / J + varLocalHeight (y f) / J + 2 * (g : ℕ) * ((ν + 2 * r) / J)
        = (varLocalHeight M + varLocalHeight (y f) + 2 * g * (ν + 2 * r)) / J := by ring
      _ ≤ γ := div_le_div_of_nonneg_right key hJ0Impl.le
  obtain ⟨f₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
  have realInProof_32 : 0 ≤ ν := (hlh _ 0).2.2.2.1.trans (hn f₀ true).2.1
  have hPairIdentityIdentity : 0 ≤ ν' := (hlh _ 0).2.2.2.1.trans (hyc f₀).1
  have hValueNonneg_24 : 0 ≤ γ := by
    have : 0 ≤ (N : ℝ) * logDiscr F := mul_nonneg inlInr (by linarith)
    exact div_nonneg (add_nonneg (add_nonneg this hPairIdentityIdentity) (mul_nonneg (by positivity)
      (by linarith))) hJ0Impl.le
  have hGLeJ : ((G (G (5 * g + 2) + 2) : ℕ) : ℝ) * logDiscr F ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqIterateSuccApply.trans (hL.2 g)) (by linarith)).trans hJImpl
  have hU : intLogHeight (Algebra.norm ℤ U) < _ := measureIntegrable (DegreesCarrier ζ φ) (DegreesCarrier_2 ι φ)
    (mvPolynomialInProof_535 S z β (2 * g)) inrInProof_24 (G (5 * g + 2) + 2) (by rw [cardIdentity_117]; exact hsize)
    (mvPolynomialInProof_593 hS (by omega) (by rw [Fintype.card_prod, Fintype.card_bool]; omega))
    F (by omega) J γ x _ τ hGLeJ hzero'
    (fun l => ⟨by rw [div_mul_cancel₀ _ hJ0Impl.ne'], by rw [div_le_iff₀ hJ0Impl]; exact hxs l⟩) hValueNonneg_24 hmult
  have hT : ((2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast hPowLeJ_5.trans (hL.2 g)
  push_cast at hT
  refine mulLtJ (Nat.cast_nonneg g) (by exact_mod_cast hd) inlInr hNX hD1 hr hMulEqJ hT
    (g₁ := ((G (5 * g + 2) + 2 : ℕ) : ℝ)) (γ := γ) (P := intLogHeight (Algebra.norm ℤ U))
    (by exact_mod_cast (show 2 * g ≤ G (5 * g + 2) + 2 by omega)) hJ0Impl
    (by rw [hγ, div_mul_cancel₀ _ hJ0Impl.ne']) (by rw [add_mul, one_div_mul_eq_div] at hU; exact hU)
    hordImpl

end Arithmetic.CurveReduction.EffectiveFormImpl
