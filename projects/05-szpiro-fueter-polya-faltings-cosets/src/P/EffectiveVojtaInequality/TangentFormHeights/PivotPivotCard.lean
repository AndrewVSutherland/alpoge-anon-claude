import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights
open NumberField Height MvPolynomial Module

namespace ValuationIdentityLiftCondition

theorem logNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem valueNonneg_188 {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ finitePlaceLog β Λ x := by
  unfold finitePlaceLog
  apply finsum_nonneg
  intro w
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem unfoldFactorialLe_2 {q m m' : ℕ} (h : m ≤ m') : factorialMvPolynomial_4 q m ≤ factorialMvPolynomial_4 q m' := by
  unfold factorialMvPolynomial_4 factorialInProof_4
  gcongr

theorem mvPolynomialLeValuationIdentity (e : ℕ → ℕ) (n : ℕ) :
    (n + 1) * factorialMvPolynomial (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) (factorialMvPolynomial_2 n)) ≤ valuationIdentity_5 e n := by
  unfold valuationIdentity_5
  omega

theorem powLeValuationIdentity (e : ℕ → ℕ) (n : ℕ) : factorialMvPolynomial_2 n + 1 + 8 * (n + 1) ^ 3 ≤ valuationIdentity_5 e n := by
  unfold valuationIdentity_5
  omega

theorem addLeValuationIdentity_2 (e : ℕ → ℕ) {n N : ℕ} (hN : N ≤ n) :
    factorialMvPolynomial_2 n + 1 + factorialMvPolynomial_4 3 (N + 2) * (N + 1) ≤ valuationIdentity_5 e n := by
  have h : factorialMvPolynomial_4 3 (N + 2) * (N + 1) ≤ factorialMvPolynomial_4 3 (n + 2) * (n + 1) :=
    Nat.mul_le_mul (unfoldFactorialLe_2 (by omega)) (by omega)
  unfold valuationIdentity_5
  omega

theorem mulLeAdd_59 {h r q t R c m : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hh : 0 ≤ h) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (H : q * r * h ≤ t * h + R + q / m * c) : (r - t) * h ≤ R + c := by
  have h1 : q * ((r - t) * h) ≤ R + q / m * c := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq) ht) hh]
  have h2 : q / m * c ≤ q * c := mul_le_mul_of_nonneg_right (div_le_self (by linarith) hm) hc
  have h3 : R ≤ q * R := by nlinarith [mul_nonneg (sub_nonneg.2 hq) hR]
  have h4 : q * ((r - t) * h) ≤ q * (R + c) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem mulBoundInProof_423 {a h n I X Y S : ℝ} (ha : a ≤ n) (hn : 0 ≤ n) (hh : 0 ≤ h) (hI : h ≤ I * X) (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hI0 : 0 ≤ I) (hS : (n + 1) * I ≤ S) : a * h ≤ S * Y := by
  have h1 : a * h ≤ n * h := mul_le_mul_of_nonneg_right ha hh
  have h2 : n * h ≤ n * (I * X) := mul_le_mul_of_nonneg_left hI hn
  have h3 : (n + 1) * I * X ≤ S * X := mul_le_mul_of_nonneg_right hS hX
  have h4 : S * X ≤ S * Y := mul_le_mul_of_nonneg_left hXY (by nlinarith)
  nlinarith [mul_nonneg hI0 hX]

theorem valuationIdentityLift_2 (hS : NumberFieldMvPolynomialCondition_3) (rangeMemNonunits : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : NumberFieldMvPolynomialCondition_101 rangeMemNonunits 𝒟 e B C) : NumberFieldMvPolynomialCondition_20 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C) := by
  intro n ι τ F _ _ _ _ Λ ρ s z hd hp hι hτ hρ hm hW hk hΛ hz hA
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have kInProof : 0 ≤ coeffHeightImpl ρ := logHeight_nonneg _
  have algebraMapInProof_146 : 0 ≤ coeffHeightImpl s.σ := logHeight_nonneg _
  have hP := valueNonneg_188 (fun _ : τ => ()) Λ z
  have hD := logNonneg F
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have hC0Impl : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.pos
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have injRingHom : (s.k / s.m : ℝ) ≤ n := by
    rw [div_le_iff₀ (by linarith)]
    have : (s.k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have ht0Impl : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have hU0Impl : (0 : ℝ) ≤ (factorialMvPolynomial_2 n : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ 8 * ((n : ℝ) + 1) ^ 3 := by positivity
  rcases hL n ι τ F Λ ρ z hd hp (by omega) (by omega)
      (fun i => let ⟨δ, hδ, h⟩ := hρ i; ⟨δ, by omega, h⟩) hΛ hz with hI | ⟨q, y, hq, hy, hli, hspImpl⟩
  · have hS1 : ((n : ℝ) + 1) * (factorialMvPolynomial (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) (factorialMvPolynomial_2 n)) : ℝ) ≤ valuationIdentity_5 e n := by
      exact_mod_cast mvPolynomialLeValuationIdentity e n
    have := mulBoundInProof_423 (a := (s.k / s.m - 1 / (n + 1) : ℝ)) (by linarith) hn0Impl h0 hI (add_nonneg kInProof hd0Impl)
      (Y := coeffHeightImpl ρ + coeffHeightImpl s.σ + finrank ℚ F) (by linarith) (Nat.cast_nonneg _) hS1
    linarith
  · have hH := hS n ι τ F Λ ρ s z q y hτ hm hW hΛ hA hy hli
    have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hS2 : ((factorialMvPolynomial_2 n : ℝ) + 1 + 8 * ((n : ℝ) + 1) ^ 3) ≤ valuationIdentity_5 e n := by
      exact_mod_cast powLeValuationIdentity e n
    have key := mulLeAdd_59 (r := (s.k / s.m : ℝ)) (c := coeffHeightImpl s.σ) hq1Impl hm1 h0
      (R := ((factorialMvPolynomial_2 n : ℝ) + 1) * coeffHeightImpl ρ + finitePlaceLog (fun _ => ()) Λ z +
        lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F) +
        8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F)
      (by have := mul_nonneg (add_nonneg hU0Impl zero_le_one) kInProof; have := mul_nonneg hn3 hd0Impl; linarith) algebraMapInProof_146 ht0Impl (by
          rw [mul_div_assoc] at hH
          linarith)
    have a1 : ((factorialMvPolynomial_2 n : ℝ) + 1) * coeffHeightImpl ρ ≤ valuationIdentity_5 e n * coeffHeightImpl ρ :=
      mul_le_mul_of_nonneg_right (by linarith) kInProof
    have a2 : coeffHeightImpl s.σ ≤ valuationIdentity_5 e n * coeffHeightImpl s.σ :=
      le_mul_of_one_le_left algebraMapInProof_146 (by linarith)
    have a3 : 8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F ≤ valuationIdentity_5 e n * finrank ℚ F :=
      mul_le_mul_of_nonneg_right (by linarith) hd0Impl
    linarith

theorem valuationIdentityLift_3 (isWeightedHomogeneous_33 : NumberFieldMvPolynomialCondition_53) (rangeMemNonunits : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : NumberFieldMvPolynomialCondition_101 rangeMemNonunits 𝒟 e B C) : NumberFieldMvPolynomialCondition_18 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C) := by
  intro n N F _ _ Λ G z hd hp hN hG hsmImpl hΛ hz
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have hG0Impl : 0 ≤ coeffHeightImpl (fun _ : Unit => G) := logHeight_nonneg _
  have hP := valueNonneg_188 (fun _ : Fin 3 => ()) (Λ : Set (Fin 3)) z
  have hD := logNonneg F
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have hC0Impl : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hNBound_4 : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hCardEqBy_44 : (Λ.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ Λ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have ht0Impl : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  rcases hL n Unit (Fin 3) F (Λ : Set (Fin 3)) (fun _ => G) z hd (hp.imp id fun h => by simp [h])
      (by simp) (by simp) (fun _ => ⟨N, by omega, hG⟩) (fun l hl => hΛ l hl) (fun _ => hz) with
    hI | ⟨q, y, hq, hy, hli, hspImpl⟩
  · have hS1 : ((n : ℝ) + 1) * (factorialMvPolynomial (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) (factorialMvPolynomial_2 n)) : ℝ) ≤ valuationIdentity_5 e n := by
      exact_mod_cast mvPolynomialLeValuationIdentity e n
    have := mulBoundInProof_423 (a := (N - 3 + Λ.card - 1 / (n + 1) : ℝ)) (by linarith) hn0Impl h0 hI (add_nonneg hG0Impl hd0Impl)
      (Y := coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F) le_rfl (Nat.cast_nonneg _) hS1
    linarith
  · obtain ⟨hq1Impl, hHL⟩ := isWeightedHomogeneous_33 N F Λ G z q y hG hsmImpl hΛ hz hq hy hli
    have hMulLeM : (q : ℝ) = 1 := by exact_mod_cast hq1Impl
    rw [hMulLeM] at hspImpl
    have hK : (((factorialMvPolynomial_2 n + 1 + factorialMvPolynomial_4 3 (N + 2) * (N + 1) : ℕ)) : ℝ) ≤ valuationIdentity_5 e n := by
      exact_mod_cast addLeValuationIdentity_2 e hN
    push_cast at hK hHL
    have a1 : ((factorialMvPolynomial_2 n : ℝ) + 1 + (factorialMvPolynomial_4 3 (N + 2) : ℝ) * ((N : ℝ) + 1)) *
        (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F) ≤
        valuationIdentity_5 e n * (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F) :=
      mul_le_mul_of_nonneg_right hK (add_nonneg hG0Impl hd0Impl)
    have a2 : (0 : ℝ) ≤ ((factorialMvPolynomial_2 n : ℝ) + 1) * finrank ℚ F :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hd0Impl
    linarith

end ValuationIdentityLiftCondition

theorem pivotPivotCard : ValuationIdentityLiftCondition := fun hS isWeightedHomogeneous_33 rangeMemNonunits 𝒟 e B C hL =>
  ⟨ValuationIdentityLiftCondition.valuationIdentityLift_2 hS rangeMemNonunits 𝒟 e B C hL, ValuationIdentityLiftCondition.valuationIdentityLift_3 isWeightedHomogeneous_33 rangeMemNonunits 𝒟 e B C hL⟩

end Arithmetic.TangentFormHeights
