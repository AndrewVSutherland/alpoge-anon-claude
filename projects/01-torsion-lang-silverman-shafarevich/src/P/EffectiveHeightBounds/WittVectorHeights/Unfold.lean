module
public import P.EffectiveHeightBounds.WittVectorHeights.Omega

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Height depthInProof

private theorem aDivisibility_7 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    (padicValIntInProof S A : ℤ) ∣ A := by
  unfold padicValIntInProof
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun q _ => padicValInt_dvd A
  intro q hq q' hq' hNeInProof
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS q hq) (hS q' hq')).mpr hNeInProof)).pow

private theorem valuePos_65 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < padicValIntInProof S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private theorem arithmeticLeLog {x : ℤ} {N : ℕ} (hN : 1 ≤ N) (hx : |x| ≤ 2 * (N : ℤ)) :
    Arithmetic.intLogHeight x ≤ 2 * Real.log N + 1 := by
  unfold Arithmetic.intLogHeight
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx' : |(x : ℝ)| ≤ 2 * (N : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hx
  have hmax : max 1 |(x : ℝ)| ≤ 2 * (N : ℝ) := max_le (by linarith) hx'
  have differentiableOnEqExp : Real.log (max 1 |(x : ℝ)|) ≤ Real.log (2 * N) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.log_mul two_ne_zero (by positivity)] at differentiableOnEqExp
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  linarith

private theorem isCoprimeEqArithmetic (X : ℚ) (S : Finset ℕ) (hX : X ≠ 0) (hS : ∀ q ∈ S, q.Prime) :
    ∃ ζ : Fin 6 → ℤ, 0 < ζ 1 ∧ IsCoprime (ζ 0) (ζ 1) ∧ ((ζ 0 : ℚ) / ζ 1) = X ∧
      ζ 2 = padicValIntInProof S (ζ 0) ∧ ζ 0 = ζ 2 * ζ 3 ∧ ζ 4 * ζ 1 + ζ 5 * ζ 2 = 1 ∧
      0 ≤ ζ 4 ∧ ζ 4 < ζ 2 ∧ ∀ i, Arithmetic.intLogHeight (ζ i) ≤ 2 * logHeight₁ X + 1 := by
  set A : ℤ := X.num with hA
  set B : ℤ := (X.den : ℤ) with hB
  set u : ℤ := (padicValIntInProof S A : ℤ) with hu
  have hToRealEqENNReal : A ≠ 0 := Rat.num_ne_zero.mpr hX
  have hToRealEqENNReal_2 : 0 < B := by rw [hB]; exact_mod_cast X.den_pos
  have hValuationEqZeroLtIff_2 : 0 < u := by rw [hu]; exact_mod_cast valuePos_65 hS A
  have hADivisibilityIdentity : u ∣ A := aDivisibility_7 hS A
  have hcop : IsCoprime A B := Rat.isCoprime_num_den X
  obtain ⟨A₁, hA₁⟩ := hADivisibilityIdentity
  have hubImpl : IsCoprime u B := by
    rw [hA₁] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨a, b, hab⟩ := hubImpl
  set l : ℤ := b % u with hl
  set m : ℤ := a + b / u * B with hm
  have hrootsInProof_8 : l * B + m * u = 1 := by
    have hdivImpl : b % u + u * (b / u) = b := by rw [Int.emod_def]; ring
    rw [hl, hm]
    linear_combination hab + B * hdivImpl
  have hAlgebraMapNeZero : 0 ≤ l := Int.emod_nonneg b hValuationEqZeroLtIff_2.ne'
  have hlu : l < u := Int.emod_lt_of_pos b hValuationEqZeroLtIff_2
  set N : ℕ := max X.num.natAbs X.den with hN
  have hN1 : 1 ≤ N := le_trans X.den_pos (le_max_right _ _)
  have hAN : |A| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have hBN : B ≤ (N : ℤ) := by
    rw [hB]
    exact_mod_cast le_max_right _ _
  have hAbsOfPos : A₁ ≠ 0 := by
    rintro rfl
    exact hToRealEqENNReal (by rw [hA₁, mul_zero])
  have hMulIdentity_356 : |A| = u * |A₁| := by
    rw [hA₁, abs_mul, abs_of_pos hValuationEqZeroLtIff_2]
  have hOneLeAbsIdentity_2 : 1 ≤ |A₁| := Int.one_le_abs hAbsOfPos
  have hMem_23 : u ≤ |A| := by nlinarith
  have hAbsOfPos_2 : |A₁| ≤ |A| := by nlinarith
  have hmBImpl : |m| ≤ B + 1 := by
    have h1 : |m| * u = |1 - l * B| := by
      rw [show 1 - l * B = m * u by linarith, abs_mul, abs_of_pos hValuationEqZeroLtIff_2]
    have h2 : |1 - l * B| ≤ 1 + l * B := by
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨![A, B, u, A₁, l, m], hToRealEqENNReal_2, hcop, ?_, rfl, hA₁, hrootsInProof_8, hAlgebraMapNeZero, hlu, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB]
    push_cast
    exact Rat.num_div_den X
  · have hh : logHeight₁ X = Real.log N := by
      rw [Rat.logHeight₁_eq_log_max]
    have b0Impl : |A| ≤ 2 * (N : ℤ) := by linarith
    have b1Impl : |B| ≤ 2 * (N : ℤ) := by rw [abs_of_pos hToRealEqENNReal_2]; linarith
    have b2Impl : |u| ≤ 2 * (N : ℤ) := by rw [abs_of_pos hValuationEqZeroLtIff_2]; linarith
    have b3Impl : |A₁| ≤ 2 * (N : ℤ) := by linarith
    have b4Impl : |l| ≤ 2 * (N : ℤ) := by rw [abs_of_nonneg hAlgebraMapNeZero]; linarith
    have pointSubmoduleLePow : |m| ≤ 2 * (N : ℤ) := by linarith
    rw [hh]
    intro i
    refine arithmeticLeLog hN1 ?_
    fin_cases i
    exacts [b0Impl, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow]

theorem unfoldInProof_8 : ConePrimeCondition_6 := by
  intro 𝒞 d₀ d' X S hX hS
  obtain ⟨ζ, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩ := isCoprimeEqArithmetic X S hX hS
  refine ⟨ζ, fun ζ' hζ' => ⟨?_, h9Impl⟩⟩
  unfold IsCoprimeCondition
  simp only [hζ']
  exact ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩

end Arithmetic.AbelianHeights
