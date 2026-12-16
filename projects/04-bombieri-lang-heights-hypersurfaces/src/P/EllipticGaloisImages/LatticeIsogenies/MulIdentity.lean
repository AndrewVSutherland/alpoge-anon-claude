module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ}

private lemma periodPairIffLattice {τ : ℍ} {x : ℂ} :
    x ∈ (periodPair_3 τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [periodPair_3]

private lemma addNeZero_33 (hX : NullCondition X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  have himImpl := congrArg Complex.im h
  have hreImpl := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_re,
    coe_im, zero_mul, add_zero, Complex.zero_im, mul_eq_zero] at himImpl
  have hc : X 1 0 = 0 := by
    rcases himImpl with h | h
    · exact_mod_cast h
    · exact absurd h τ₁.im_pos.ne'
  have hd : X 1 1 = 0 := by simpa [hc] using hreImpl
  have hdetImpl := hX.1
  rw [Matrix.det_fin_two, hc, hd] at hdetImpl
  simp at hdetImpl

private lemma mulIdentity_1525 (hX : NullCondition X τ₁ τ₂) :
    detInProof_2 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [detInProof_2, div_eq_iff (addNeZero_33 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma mulIdentity_1385 (hX : NullCondition X τ₁ τ₂) :
    detInProof_2 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [detInProof_2, div_mul_eq_mul_div, div_eq_iff (addNeZero_33 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem valueNeZero_58 (hX : NullCondition X τ₁ τ₂) : detInProof_2 X τ₁ ≠ 0 :=
  div_ne_zero (by exact_mod_cast hX.1.ne') (addNeZero_33 hX)

theorem multipliersMembership (hX : NullCondition X τ₁ τ₂) :
    detInProof_2 X τ₁ ∈ multipliersInProof (periodPair_3 τ₁) (periodPair_3 τ₂) := by
  intro ω hω
  obtain ⟨m, n, rfl⟩ := periodPairIffLattice.1 hω
  refine periodPairIffLattice.2 ⟨m * X 0 0 - n * X 0 1, n * X 1 1 - m * X 1 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * mulIdentity_1525 hX - (n : ℂ) * mulIdentity_1385 hX

theorem zModMemPeriodPair (hX : NullCondition X τ₁ τ₂) (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) :
    detInProof_2 X τ₁ * elimCexp p v τ₁ -
      elimCexp p (X.map ((↑) : ℤ → ZMod p) *ᵥ v) τ₂ ∈ (periodPair_3 τ₂).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v with hw
  have h0 : ((X 0 0 * (v 0).val + X 0 1 * (v 1).val : ℤ) : ZMod p) = (((w 0).val : ℤ) : ZMod p) := by
    simp [hw]
  have h1 : ((X 1 0 * (v 0).val + X 1 1 * (v 1).val : ℤ) : ZMod p) = (((w 1).val : ℤ) : ZMod p) := by
    simp [hw]
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have hAlgebraMapNeHinj := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' hAlgebraMapNeHinj
  refine periodPairIffLattice.2 ⟨-k₀, k₁, ?_⟩
  rw [elimCexp, elimCexp, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination hk₀' - (τ₂ : ℂ) * hAlgebraMapNeHinj - ((v 0).val : ℂ) * mulIdentity_1525 hX +
    ((v 1).val : ℂ) * mulIdentity_1385 hX

theorem nullCondition_2 (h₁ : NullCondition X τ₁ τ₂) (h₂ : NullCondition X' τ₂ τ₃) : NullCondition (X' * X) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h₂.1 h₁.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ₁ + X 1 1) * h₂.2 + ((X' 0 0 : ℂ) - X' 1 0 * τ₃) * h₁.2

theorem mulIdentity_952 (h₁ : NullCondition X τ₁ τ₂) :
    detInProof_2 (X' * X) τ₁ = detInProof_2 X' τ₂ * detInProof_2 X τ₁ := by
  have hc : ((X' * X) 1 0 : ℂ) * τ₁ + (X' * X) 1 1 =
      ((X 1 0 : ℂ) * τ₁ + X 1 1) * ((X' 1 0 : ℂ) * τ₂ + X' 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    linear_combination (X' 1 0 : ℂ) * h₁.2
  rw [detInProof_2, detInProof_2, detInProof_2, hc, Matrix.det_mul, Int.cast_mul,
    mul_comm ((X 1 0 : ℂ) * τ₁ + X 1 1), mul_div_mul_comm]

end Corollaries.LargeModPImage
