module
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassCurvePeriodPairEq

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem multipliersIff (hF : PeriodPairLatticeCondition) (hL₁ : CorollariesCondition_2 W₁ L₁)
    (hL₂ : CorollariesCondition_2 W₂ L₂) (he₁ : InjectiveRangeCondition_3 W₁ p e₁) {β : ℂ}
    {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (β * z)) :
    (∀ a, Ψ (e₁ a) = 0) ↔ β / p ∈ multipliersInProof L₁ L₂ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hsmulImpl : ∀ z, p • toAffinePoint_3 W₁ L₁ z = toAffinePoint_3 W₁ L₁ (p * z) := fun z ↦ by
    rw [← nsmul_eq_mul]
    exact (map_nsmul (toAffinePoint_13 hF hL₁) p z).symm
  constructor
  · intro h
    change ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice
    intro ω hω
    have hT : p • toAffinePoint_3 W₁ L₁ (ω / p) = 0 := by
      rw [hsmulImpl, mul_div_cancel₀ _ hp0]
      exact (latticeIff_2 hF hL₁ _).2 hω
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 (he₁.2 _ hT)
    have h0 := h a
    rw [ha, hΨ, latticeIff_2 hF hL₂] at h0
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · intro hm a
    have hm' : ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice := hm
    have hT : p • e₁ a = 0 := by
      rw [← map_nsmul]
      convert map_zero e₁
      funext i
      simp [nsmul_eq_mul]
    obtain ⟨z, hz⟩ := surjectiveInProof_3 hF hL₁ (e₁ a)
    rw [← hz, hsmulImpl, latticeIff_2 hF hL₁] at hT
    rw [← hz, hΨ, latticeIff_2 hF hL₂]
    have h1 := hm' _ hT
    rwa [← mul_assoc, div_mul_cancel₀ β hp0] at h1

theorem matrixZModIdentity_13 (hF : PeriodPairLatticeCondition) (τ : ℂ ≃+* ℂ)
    (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hL₁ : CorollariesCondition_2 W₁ L₁) (hL₂ : CorollariesCondition_2 W₂ L₂)
    (he₁ : InjectiveRangeCondition_3 W₁ p e₁) (he₂ : InjectiveRangeCondition_3 W₂ p e₂)
    (hcong : ∀ a b, toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) {β : ℂ} (hβ : β ∈ multipliersInProof L₁ L₂)
    {Ψ toAffinePoint_50 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (β * z))
    (hMulLeLam : ∀ z, toAffinePoint_50 (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (τ β * z)) :
    matrixZMod_9 e₁ e₂ toAffinePoint_50 * matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁) =
      matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁) * matrixZMod_9 e₁ e₂ Ψ := by
  have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
  have hR : matrixZMod_9 e₂ e₂ (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₂) =
      matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁) := by
    ext i j
    have h₁ := (matrixZModIdentity_8 (e₁ := e₁) he₁
      (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁) (Pi.single j 1)).symm
    have h₂ := matrixZModIdentity_8 (e₁ := e₂) he₂ (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₂) (Pi.single j 1)
    rw [hcong _ _ h₁] at h₂
    simpa [Matrix.mulVec_single] using congrFun (he₂.1 h₂) i
  have hcomp : (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₂).comp Ψ = toAffinePoint_50.comp (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁) :=
    AddMonoidHom.ext (weierstrassCurvePeriodPairEq hF τ hτ₁ hτ₂ hL₁ hL₂ hβ' hΨ hMulLeLam)
  rw [← matrixZModIdentity_20 he₁ he₂, ← hcomp, matrixZModIdentity_20 he₂ he₂, hR]

end Corollaries
