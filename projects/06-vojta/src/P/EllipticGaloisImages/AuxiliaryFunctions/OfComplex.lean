module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix
open scoped MatrixGroups

def divisorsRange (M : ℕ) : Finset (ℕ × ℕ) :=
  (M.divisors ×ˢ Finset.range M).filter fun x => x.2 < x.1

def matrixInProof_465 (M : ℕ) (x : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), (x.2 : ℤ); 0, ((M / x.1 : ℕ) : ℤ)]

private theorem divisorsRangeIff {M : ℕ} {x : ℕ × ℕ} :
    x ∈ divisorsRange M ↔ x.1 ∣ M ∧ M ≠ 0 ∧ x.2 < M ∧ x.2 < x.1 := by
  simp [divisorsRange, Nat.mem_divisors, and_assoc]

theorem matrixEqM_2 {M : ℕ} {x : ℕ × ℕ} (hx : x ∈ divisorsRange M) : (matrixInProof_465 M x).det = M := by
  obtain ⟨hdvd, -, -, -⟩ := divisorsRangeIff.mp hx
  rw [matrixInProof_465, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hdvd

theorem matrixIdentity_1057 {M : ℕ} (hM : 0 < M) (Z : Matrix (Fin 2) (Fin 2) ℤ) (hZImpl : Z.det = M) :
    ∃ x ∈ divisorsRange M, ∃ γ : SL(2, ℤ), Z = matrixInProof_465 M x * γ.1 := by
  have hdetImpl : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = M := by rw [← hZImpl, Matrix.det_fin_two]
  have hrootsInProof_8 := Int.gcd_eq_gcd_ab (Z 1 0) (Z 1 1)
  obtain ⟨c', hc'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 0 := Int.gcd_dvd_left ..
  obtain ⟨d', hd'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 1 := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ ((Z 1 0).gcd (Z 1 1) : ℤ) := Int.natCast_nonneg _
  generalize ((Z 1 0).gcd (Z 1 1) : ℤ) = g at hrootsInProof_8 hc' hd' hg0
  generalize Int.gcdA (Z 1 0) (Z 1 1) = A at hrootsInProof_8
  generalize Int.gcdB (Z 1 0) (Z 1 1) = B at hrootsInProof_8
  have hMulIdentity_242 : (M : ℤ) = (Z 0 0 * d' - Z 0 1 * c') * g := by
    rw [← hdetImpl, hc', hd']
    ring
  have hMPos : (0 : ℤ) < M := by exact_mod_cast hM
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hMulIdentity_242
      omega
  have ha : 0 < Z 0 0 * d' - Z 0 1 * c' := by nlinarith
  generalize mvPowerSeriesSlice : Z 0 0 * d' - Z 0 1 * c' = a at hMulIdentity_242 ha
  have hunit : c' * A + d' * B = 1 := by
    have h1 : g * (c' * A + d' * B) = g * 1 := by rw [hc', hd'] at hrootsInProof_8; linear_combination -hrootsInProof_8
    exact mul_left_cancel₀ hg.ne' h1
  set b : ℤ := Z 0 0 * A + Z 0 1 * B with hb
  set k : ℤ := -(b / a) with hk
  let S : SL(2, ℤ) := ⟨!![d', A + d' * k; -c', B - c' * k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hunit⟩
  have hr0 : 0 ≤ b % a := Int.emod_nonneg _ ha.ne'
  have hr1 : b % a < a := Int.emod_lt_of_pos _ ha
  have haM : a ≤ M := by nlinarith
  have hToNatIdentity_3 : ((M / a.toNat : ℕ) : ℤ) = g := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, hMulIdentity_242]
      exact_mod_cast this.symm
    rw [hM', Nat.mul_div_cancel_left _ (by omega)]
    exact Int.toNat_of_nonneg hg.le
  have hmem : (a.toNat, (b % a).toNat) ∈ divisorsRange M := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, hMulIdentity_242]
      exact_mod_cast this.symm
    refine divisorsRangeIff.mpr ⟨⟨g.toNat, hM'⟩, hM.ne', ?_, ?_⟩ <;> simp only <;> omega
  have hH : matrixInProof_465 M (a.toNat, (b % a).toNat) = !![a, b % a; 0, g] := by
    rw [matrixInProof_465]
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hr0, hToNatIdentity_3]
  have hZS : Z * S.1 = matrixInProof_465 M (a.toNat, (b % a).toNat) := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, Int.emod_def]
    · linear_combination mvPowerSeriesSlice
    · linear_combination -hb + k * mvPowerSeriesSlice + a * hk
    · linear_combination d' * hc' - c' * hd'
    · linear_combination -hrootsInProof_8 + k * (d' * hc' - c' * hd')
  refine ⟨_, hmem, S⁻¹, ?_⟩
  rw [← hZS, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem xEqY_100 {M : ℕ} {x y : ℕ × ℕ} (hx : x ∈ divisorsRange M) (hy : y ∈ divisorsRange M)
    (γ : SL(2, ℤ)) (h : matrixInProof_465 M x * γ.1 = matrixInProof_465 M y) : x = y := by
  obtain ⟨hxd, hM0Impl, hSpecialLinearGroup_4, hSpecialLinearGroup_2⟩ := divisorsRangeIff.mp hx
  obtain ⟨distInProof_13, -, hSpecialLinearGroup_3, hPowEqOneLePow_57⟩ := divisorsRangeIff.mp hy
  have hex : 0 < M / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0Impl) hxd) (by omega)
  have hValueNonneg_46 : 0 < M / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0Impl) distInProof_13) (by omega)
  have hdetImpl : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
  have mulIdentity_22 := congrFun (congrFun h 0) 0
  have hPermIdentity := congrFun (congrFun h 0) 1
  have subNeZero := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [matrixInProof_465, Int.natCast_ediv, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
    cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, zero_add,
    mul_eq_zero] at mulIdentity_22 hPermIdentity subNeZero e11
  have hex' : (0 : ℤ) < (M : ℤ) / (x.1 : ℤ) := by exact_mod_cast hex
  have hSpecialLinearGroup : (0 : ℤ) < (M : ℤ) / (y.1 : ℤ) := by exact_mod_cast hValueNonneg_46
  have hr : γ.1 1 0 = 0 := subNeZero.resolve_left hex'.ne'
  rw [hr, mul_zero, sub_zero] at hdetImpl
  rw [hr, mul_zero, add_zero] at mulIdentity_22
  have hs : 0 < γ.1 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < γ.1 0 0 := by nlinarith
  have hs1 : γ.1 1 1 = 1 := by nlinarith
  have hp1 : γ.1 0 0 = 1 := by nlinarith
  rw [hp1, mul_one] at mulIdentity_22
  rw [hs1, mul_one] at hPermIdentity
  have h21 : (x.2 : ℤ) < x.1 := by exact_mod_cast hSpecialLinearGroup_2
  have h21' : (y.2 : ℤ) < y.1 := by exact_mod_cast hPowEqOneLePow_57
  have hNatCastNonnegIdentity : (0 : ℤ) ≤ x.2 := Int.natCast_nonneg _
  have polynomialIff_12 : (0 : ℤ) ≤ y.2 := Int.natCast_nonneg _
  have hq : γ.1 0 1 = 0 := by
    rcases lt_trichotomy (γ.1 0 1) 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  rw [hq, mul_zero, zero_add] at hPermIdentity
  exact Prod.ext (by exact_mod_cast mulIdentity_22) (by exact_mod_cast hPermIdentity)

private noncomputable def epsilonDivisorsRange (M : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ × ℕ :=
  Classical.epsilon fun x => x ∈ divisorsRange M ∧ ∃ γ : SL(2, ℤ), Z = matrixInProof_465 M x * γ.1

private theorem divisorsRangeEqMatrix {M : ℕ} (hM : 0 < M) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (hZImpl : Z.det = M) :
    epsilonDivisorsRange M Z ∈ divisorsRange M ∧ ∃ γ : SL(2, ℤ), Z = matrixInProof_465 M (epsilonDivisorsRange M Z) * γ.1 := by
  obtain ⟨x, hx, γ, h⟩ := matrixIdentity_1057 hM Z hZImpl
  exact Classical.epsilon_spec (p := fun x => x ∈ divisorsRange M ∧ ∃ γ : SL(2, ℤ),
    Z = matrixInProof_465 M x * γ.1) ⟨x, hx, γ, h⟩

private theorem matrixEqX_8 {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ)) {x : ℕ × ℕ}
    (hx : x ∈ divisorsRange M) :
    epsilonDivisorsRange M (g⁻¹.1 * matrixInProof_465 M (epsilonDivisorsRange M (g.1 * matrixInProof_465 M x))) = x := by
  obtain ⟨hy, gcdInProof_2, h1⟩ := divisorsRangeEqMatrix hM (Z := g.1 * matrixInProof_465 M x)
    (by rw [Matrix.det_mul, g.2, one_mul, matrixEqM_2 hx])
  generalize epsilonDivisorsRange M (g.1 * matrixInProof_465 M x) = y at hy h1 ⊢
  obtain ⟨hz, gcdInProof_3, h2⟩ := divisorsRangeEqMatrix hM (Z := g⁻¹.1 * matrixInProof_465 M y)
    (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, matrixEqM_2 hy])
  generalize epsilonDivisorsRange M (g⁻¹.1 * matrixInProof_465 M y) = z at hz h2 ⊢
  apply xEqY_100 hz hx (gcdInProof_3 * gcdInProof_2)
  calc matrixInProof_465 M z * (gcdInProof_3 * gcdInProof_2).1 = matrixInProof_465 M z * gcdInProof_3.1 * gcdInProof_2.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = g⁻¹.1 * (matrixInProof_465 M y * gcdInProof_2.1) := by rw [← h2, Matrix.mul_assoc]
    _ = matrixInProof_465 M x := by
        rw [← h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem divisorsRangeIdentity {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 0 < M)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ → β)
    (hΦ : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.det = M → ∀ γ : SL(2, ℤ), Φ (Z * γ.1) = Φ Z)
    (g : SL(2, ℤ)) :
    ∑ x ∈ divisorsRange M, Φ (g.1 * matrixInProof_465 M x) = ∑ x ∈ divisorsRange M, Φ (matrixInProof_465 M x) := by
  refine Finset.sum_nbij' (fun x => epsilonDivisorsRange M (g.1 * matrixInProof_465 M x))
    (fun y => epsilonDivisorsRange M (g⁻¹.1 * matrixInProof_465 M y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (divisorsRangeEqMatrix hM (by rw [Matrix.det_mul, g.2, one_mul, matrixEqM_2 hx])).1
  · intro y hy
    exact (divisorsRangeEqMatrix hM (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, matrixEqM_2 hy])).1
  · intro x hx
    exact matrixEqX_8 hM g hx
  · intro y hy
    have := matrixEqX_8 hM g⁻¹ hy
    rwa [inv_inv] at this
  · intro x hx
    obtain ⟨hy, γ, h⟩ := divisorsRangeEqMatrix hM (Z := g.1 * matrixInProof_465 M x)
      (by rw [Matrix.det_mul, g.2, one_mul, matrixEqM_2 hx])
    exact (congrArg Φ h).trans (hΦ _ (matrixEqM_2 hy) γ)

noncomputable def ofComplexInProof_6 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℍ :=
  ofComplex (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ))

private theorem addNeZero_36 {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) (τ : ℍ) : (u : ℂ) * τ + v ≠ 0 := by
  intro h0
  have himImpl := congrArg Complex.im h0
  have hreImpl := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at himImpl hreImpl
  have hu : (u : ℝ) = 0 := by
    rcases mul_eq_zero.mp himImpl with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  rw [hu, zero_mul, zero_add] at hreImpl
  have hu' : u = 0 := by exact_mod_cast hu
  have hv' : v = 0 := by exact_mod_cast hreImpl
  rcases h with h | h <;> contradiction

private theorem mulNeZero_16 {Z : Matrix (Fin 2) (Fin 2) ℤ} (hZImpl : Z.det ≠ 0) (τ : ℍ) :
    (Z 0 0 : ℂ) - Z 1 0 * τ ≠ 0 := by
  have h : -Z 1 0 ≠ 0 ∨ Z 0 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hZImpl
    rw [Matrix.det_fin_two, neg_eq_zero.mp hc.1, hc.2]
    ring
  have := addNeZero_36 h τ
  push_cast at this
  convert this using 1
  ring

private theorem mulEqDet_10 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im =
      (Z.det : ℝ) * τ.im / Complex.normSq ((Z 0 0 : ℂ) - Z 1 0 * τ) := by
  rw [Complex.div_im, Matrix.det_fin_two]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem ofComplexEqMul_2 {Z : Matrix (Fin 2) (Fin 2) ℤ} (hZImpl : 0 < Z.det) (τ : ℍ) :
    (ofComplexInProof_6 Z τ : ℂ) = ((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ) := by
  have himImpl : 0 < (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im := by
    rw [mulEqDet_10]
    have hd : (0 : ℝ) < Z.det := by exact_mod_cast hZImpl
    exact div_pos (mul_pos hd τ.im_pos) (Complex.normSq_pos.mpr (mulNeZero_16 hZImpl.ne' τ))
  rw [ofComplexInProof_6, ofComplex_apply_of_im_pos himImpl]

private theorem addIdentity_678 (N D p q r s : ℂ) (hD : D ≠ 0) :
    (p * (N / D) + q) / (r * (N / D) + s) = (p * N + q * D) / (r * N + s * D) := by
  rw [show p * (N / D) + q = (p * N + q * D) / D by field_simp,
    show r * (N / D) + s = (r * N + s * D) / D by field_simp, div_div_div_cancel_right₀ hD]

private theorem mulIdentity_1077 (N D a b c d : ℂ) (hD : D ≠ 0) :
    (d * (N / D) - b) / (a - c * (N / D)) = (d * N - b * D) / (a * D - c * N) := by
  rw [show d * (N / D) - b = (d * N - b * D) / D by field_simp,
    show a - c * (N / D) = (a * D - c * N) / D by field_simp, div_div_div_cancel_right₀ hD]

theorem ofComplexIdentity_5 {Z : Matrix (Fin 2) (Fin 2) ℤ} (hZImpl : 0 < Z.det) (γ : SL(2, ℤ)) (τ : ℍ) :
    ofComplexInProof_6 (Z * γ.1) τ = γ⁻¹ • ofComplexInProof_6 Z τ := by
  have hdetImpl : 0 < (Z * γ.1).det := by rw [Matrix.det_mul, γ.2, mul_one]; exact hZImpl
  apply UpperHalfPlane.ext
  rw [ofComplexEqMul_2 hdetImpl, coe_specialLinearGroup_apply, ofComplexEqMul_2 hZImpl,
    addIdentity_678 _ _ _ _ _ _ (mulNeZero_16 hZImpl.ne' τ), Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

theorem ofComplexIdentity_4 {Z : Matrix (Fin 2) (Fin 2) ℤ} (hZImpl : 0 < Z.det) (g : SL(2, ℤ)) (τ : ℍ) :
    ofComplexInProof_6 (g.1 * Z) (g • τ) = ofComplexInProof_6 Z τ := by
  have hdetImpl : 0 < (g.1 * Z).det := by rw [Matrix.det_mul, g.2, one_mul]; exact hZImpl
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hD : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    refine addNeZero_36 ?_ τ
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hg
    simp at hg
  apply UpperHalfPlane.ext
  rw [ofComplexEqMul_2 hdetImpl, coe_specialLinearGroup_apply, ofComplexEqMul_2 hZImpl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [mulIdentity_1077 _ _ _ _ _ _ hD]
  have hMaxEqAdd : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1
  · linear_combination ((Z 1 1 : ℂ) * τ - Z 0 1) * hMaxEqAdd
  · linear_combination ((Z 0 0 : ℂ) - Z 1 0 * τ) * hMaxEqAdd

end Corollaries
