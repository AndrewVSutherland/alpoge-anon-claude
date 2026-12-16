module
public import P.EllipticGaloisImages.TateParameters.WithTopAddValuation
public import P.EllipticGaloisImages.TateParameters.Range
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.TateParameters.ModularFormModularFormClass
public import P.EllipticGaloisImages.TateParameters.SumIdentity
public import P.EllipticGaloisImages.TateParameters.ExistsWithTopZMod
public import P.EllipticGaloisImages.TateParameters.ExistsVAddJInv3
public import P.EllipticGaloisImages.TateParameters.ExistsVAddJInv2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma detIdentity_5 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma isUnitDetEq {p : ℕ} {ε : ZMod p} (hε : ε = 1 ∨ ε = -1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det = 1) : (ε • M)⁻¹ = ε • M⁻¹ := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have hLe_73 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hLe_73, one_smul, Matrix.nonsing_inv_mul _ hu]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem existsVAddJInv_4
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (hVarsSubsetV : ValuationPolynomialCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hValueNeZero_20 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : NumberFieldMvPolynomialCondition F L W₁ p ι ζ)
    (P₂ : NumberFieldMvPolynomialCondition F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (h₁ : 0 < -vAdd v (jInv W₁) ∧ -vAdd v (jInv W₁) < p)
    (h₂ : 0 < -vAdd v (jInv W₂) ∧ -vAdd v (jInv W₂) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((vAdd w y : ℝ) : WithTop ℝ))
    (κ : subringInProof_6 p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x₁ x₂ : Ω) (g₁ g₂ : SL(2, ℤ)),
      ν x₁ = (((asIdealRamificationIdx (F := F) w : ℝ) * (-vAdd v (jInv W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ν x₂ = (((asIdealRamificationIdx (F := F) w : ℝ) * (-vAdd v (jInv W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ZModSubringCondition P₁.e ν κ x₁ g₁ Λ' → ZModSubringCondition P₂.e ν κ x₂ g₂ Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          rangeInProof_11 ((algebraMap L Ω).comp κ) (fun a b' => ∑ i, ∑ i',
            m (g₂.1.map ((↑) : ℤ → ZMod p) * ψ * (g₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
              β i a * β i' b') x₁ x₂ D) := by
  obtain ⟨c, -, hc⟩ := modularFormModularFormClass
  obtain ⟨hWithTop_6, hB₁⟩ := existsWithTopZMod withTopInProof_5 hgateInProof hΔ₁ hp P₁ hValuationEqOne_2 h₁.1 ν hν
    κ ((asIdealRamificationIdx (F := F) w : ℝ) * (-vAdd v (jInv W₁) : ℤ) / p)
  obtain ⟨hWithTop_5, hB₂⟩ := existsWithTopZMod withTopInProof_5 hgateInProof hValueNeZero_20 hp P₂ hValuationEqOne_2 h₂.1 ν hν
    κ ((asIdealRamificationIdx (F := F) w : ℝ) * (-vAdd v (jInv W₂) : ℤ) / p)
  obtain ⟨hWithTop_7, hJt⟩ := existsVAddJInv withTopInProof_6 withTopInProof_5 hJImpl hQ2Impl hΔ₁ hValueNeZero_20 hp P₁ P₂ hR ψ hψ ρ hρ hwv
    hValuationEqOne_2 h₁ h₂ ν hν κ hκ hc (max Λ (max hWithTop_6 hWithTop_5))
  obtain ⟨Λ₁, hJ₁⟩ := existsVAddJInv_3 withTopInProof_5 extInProof_6 hBallMembership_2 hJImpl hΔ₁ hp P₁ hwv hValuationEqOne_2 h₁ ν hν κ hc hWithTop_7
  obtain ⟨Λ₂, hEqInProof_41⟩ := existsVAddJInv_3 withTopInProof_5 extInProof_6 hBallMembership_2 hJImpl hValueNeZero_20 hp P₂ hwv hValuationEqOne_2 h₂ ν hν κ hc hWithTop_7
  refine ⟨max (max Λ₁ Λ₂) (max hWithTop_6 hWithTop_5), fun x₁ x₂ g₁ g₂ hx₁ hx₂ hm₁ hm₂ => ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, D₀, hD⟩ := hJt x₁ x₂ hx₁ hx₂
    (hJ₁ x₁ g₁ hx₁ (hm₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))))
    (hEqInProof_41 x₂ g₂ hx₂ (hm₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))))
  obtain ⟨ε₁, hε₁, he₁⟩ := hB₁ x₁ g₁ k₁ hx₁
    (hm₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (hk₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨ε₂, hε₂, he₂⟩ := hB₂ x₂ g₂ k₂ hx₂
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hk₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hG₁
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hG₂
  have hψ' : (G₂ * ψ * G₁⁻¹).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hG₁, hG₂, detIdentity_5,
      detIdentity_5, Ring.inverse_one, hψ, one_mul, mul_one]
  have hmat : k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ =
      G₂ * ψ * G₁⁻¹ ∨
      k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ = -(G₂ * ψ * G₁⁻¹) := by
    rw [he₁, he₂, isUnitDetEq (M := G₁) hε₁ (detIdentity_5 g₁)]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  refine ⟨D₀, fun D hFactorialIdentity => le_trans (WithTop.coe_le_coe.2 (le_max_left Λ (max hWithTop_6 hWithTop_5))) ?_⟩
  have hΛ := hD D hFactorialIdentity
  rcases hmat with hmat | hmat
  · rwa [hmat] at hΛ
  · rw [hmat] at hΛ
    simpa only [hR.sumIdentity_216 hψ'] using hΛ

end Corollaries
