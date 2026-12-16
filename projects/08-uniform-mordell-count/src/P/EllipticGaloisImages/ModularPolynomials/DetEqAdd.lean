module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplex
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

private lemma mulEqAdd_126 (p q r s : ℤ) (hm : 0 < p * s - q * r) :
    ∃ α β γ' δ a b d : ℤ, α * δ - β * γ' = 1 ∧ 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧
      a * d = p * s - q * r ∧ α * a = p ∧ γ' * a = r ∧ α * b + β * d = q ∧
      γ' * b + δ * d = s := by
  set g : ℤ := (Int.gcd p r : ℤ) with hgdef
  have hg : 0 < g := by
    rw [hgdef, Nat.cast_pos, Int.gcd_pos_iff]
    by_contra h
    push Not at h
    rw [h.1, h.2] at hm
    simp at hm
  obtain ⟨p', hp⟩ : g ∣ p := Int.gcd_dvd_left p r
  obtain ⟨r', hr⟩ : g ∣ r := Int.gcd_dvd_right p r
  set u := Int.gcdA p r
  set v := Int.gcdB p r
  have hrootsInProof_8 : g = p * u + r * v := Int.gcd_eq_gcd_ab p r
  have h1 : p' * u + r' * v = 1 := by
    refine mul_left_cancel₀ hg.ne' ?_
    linear_combination (-1 : ℤ) * hrootsInProof_8 - u * hp - v * hr
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = p' * s - r' * q := ⟨_, rfl⟩
  have hgd : g * d = p * s - q * r := by linear_combination g * hd - s * hp + q * hr
  have hDPos : 0 < d := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℤ, b₀ = u * q + v * s := ⟨_, rfl⟩
  have hdivImpl : d * (b₀ / d) + b₀ % d = b₀ := Int.mul_ediv_add_emod b₀ d
  refine ⟨p', p' * (b₀ / d) - v, r', r' * (b₀ / d) + u, g, b₀ % d, d, ?_, hg, hDPos,
    Int.emod_nonneg _ hDPos.ne', Int.emod_lt_of_pos _ hDPos, hgd, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination (-1 : ℤ) * hp
  · linear_combination (-1 : ℤ) * hr
  · linear_combination p' * hdivImpl + p' * hb₀ - v * hd + q * h1
  · linear_combination r' * hdivImpl + r' * hb₀ + u * hd + s * h1

theorem detEqAdd (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) :
    ∃ γ : SL(2, ℤ), ∃ x ∈ divisorsAntidiagonalBiUnion A.det.toNat, ∀ τ : ℍ,
      ((γ • ofComplexInProof_2 x τ : ℍ) : ℂ) = (A 0 0 * τ + A 0 1) / (A 1 0 * τ + A 1 1) := by
  obtain ⟨α, β, γ', δ, a, b, d, hdetImpl, ha, hd, hb, hbdImpl, sumBound, hαa, hCardLePow_3, hLogEqBy_14, hBBound_10⟩ :=
    mulEqAdd_126 (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by rw [← Matrix.det_fin_two]; exact hA)
  have hDetNeZero_2 : A.det = a * d := by rw [Matrix.det_fin_two]; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![α, β; γ', δ] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; exact hdetImpl⟩, rfl⟩
  refine ⟨γ,
    (a.toNat, b.toNat, d.toNat), ?_, fun τ ↦ ?_⟩
  · refine Finset.mem_biUnion.2 ⟨(a.toNat, d.toNat), Nat.mem_divisorsAntidiagonal.2 ⟨?_, ?_⟩,
      Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), rfl⟩⟩
    · rw [hDetNeZero_2, Int.toNat_mul ha.le hd.le]
    · omega
  have hcast : ∀ n : ℤ, 0 ≤ n → ((n.toNat : ℕ) : ℂ) = (n : ℂ) := fun n hn ↦ by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  have hMvPolynomialIdentity_5 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have himImpl : 0 < (((a.toNat : ℂ) * τ + b.toNat) / d.toNat).im := by
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
    have : (((a : ℂ) * τ + b) / d).im = a * τ.im / d := by
      simp [Complex.div_intCast_im]
    rw [this]
    have : (0 : ℝ) < a := by exact_mod_cast ha
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := τ.im_pos
    positivity
  have hx : (ofComplexInProof_2 (a.toNat, b.toNat, d.toNat) τ : ℂ) = ((a : ℂ) * τ + b) / d := by
    rw [ofComplexInProof_2, ofComplex_apply_of_im_pos himImpl]
    change ((a.toNat : ℂ) * τ + b.toNat) / d.toNat = _
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
  rw [coe_specialLinearGroup_apply, hx]
  simp only [hγ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hnum : (α : ℂ) * (((a : ℂ) * τ + b) / d) + β = ((A 0 0 : ℂ) * τ + A 0 1) / d := by
    rw [← hαa, ← hLogEqBy_14]
    push_cast
    field_simp
    ring
  have hden : (γ' : ℂ) * (((a : ℂ) * τ + b) / d) + δ = ((A 1 0 : ℂ) * τ + A 1 1) / d := by
    rw [← hCardLePow_3, ← hBBound_10]
    push_cast
    field_simp
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hMvPolynomialIdentity_5]

end UpperHalfPlaneMatrixGroupsTheory_2
