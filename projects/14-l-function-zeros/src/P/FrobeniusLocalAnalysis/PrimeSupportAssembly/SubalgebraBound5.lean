module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LocalResolutionData

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.FloorEqZeroCsInfLeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subalgebraBound_9 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
    (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (p : R.supp) {κ : Type} [Fintype κ]
    {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ} (h : (R.L' p).LocalResolutionDataNatSumLeFlatData subalgebraInProof.a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : (R.L' p).flat subalgebraInProof.a₀ (S k) τ j ≠ 0) : (R.L' p).expInProof_12 j ≤ subalgebraInProof.a₀ := by
  set E := R.L' p with hE
  have hη := E.g.hValuePos_2
  have hβ := E.g.hValuePos
  have hN := E.hLe_11
  have ha0 : 0 < subalgebraInProof.a₀ := h.hValuePos_22
  set μ := E.expInProof_12 j * Real.exp E.localResolutionData_2 with hμ
  have hZModEqBy_9 : μ ∈ E.framePre_2 j := IoiMeasurableSetIoiTheory.expMembership_6 E j
  have hμ0 : 0 < μ := mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
  have hS : S k τ (Real.log (subalgebraInProof.a₀ / μ)) ≠ 0 := by
    have h1 : 1 ≤ sInf ((fun ν => S k τ (Real.log (subalgebraInProof.a₀ / ν))) '' E.framePre_2 j) := by
      by_contra hlt
      push_neg at hlt
      exact hf (Nat.floor_eq_zero.mpr hlt)
    have hbdd : BddBelow ((fun ν => S k τ (Real.log (subalgebraInProof.a₀ / ν))) '' E.framePre_2 j) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact h.nonneg k τ _⟩
    have h2 : sInf ((fun ν => S k τ (Real.log (subalgebraInProof.a₀ / ν))) '' E.framePre_2 j) ≤ S k τ (Real.log (subalgebraInProof.a₀ / μ)) :=
      csInf_le hbdd ⟨μ, hZModEqBy_9, rfl⟩
    intro h0
    rw [h0] at h2
    linarith
  obtain ⟨-, hsupp⟩ := h.supp k τ _ hS
  have hexpImpl : subalgebraInProof.a₀ * Real.exp (-Real.log (subalgebraInProof.a₀ / μ)) = μ := by
    have hIdealEqHa : subalgebraInProof.a₀ ≠ 0 := ha0.ne'
    have hNeDistinct_3 : μ ≠ 0 := hμ0.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha0 hμ0)]
    field_simp
  rw [hexpImpl] at hsupp
  have hk : j + 1 ≤ E.intermediateFieldAlgebraicClosure - E.m₁ := by
    have h4 : Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.localResolutionData_2) ≤ Real.exp (((E.intermediateFieldAlgebraicClosure - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
      have h3 : E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.localResolutionData_2) ≤
          E.g.β * Real.exp (((E.intermediateFieldAlgebraicClosure - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
        rw [Real.exp_add, ← mul_assoc]
        exact hsupp
      exact le_of_mul_le_mul_left h3 hβ
    rw [Real.exp_le_exp] at h4
    have hl : E.localResolutionData_2 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
    rw [hl] at h4
    have h5 : ((j : ℝ) * E.N₁ + (E.N₁ - 1)) * E.g.η ≤ (((E.intermediateFieldAlgebraicClosure - E.m₁ : ℕ) : ℝ) * E.N₁) * E.g.η := by
      linarith
    have h6Impl := le_of_mul_le_mul_right h5 hη
    by_contra hlt
    push_neg at hlt
    have h7 : ((E.intermediateFieldAlgebraicClosure - E.m₁ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hN' : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ E.N₁)]
  have hjR : (j : ℝ) ≤ (E.intermediateFieldAlgebraicClosure : ℝ) - 1 - E.m₁ := by
    have h8Impl : j + 1 + E.m₁ ≤ E.intermediateFieldAlgebraicClosure := by omega
    have h9Impl : ((j + 1 + E.m₁ : ℕ) : ℝ) ≤ E.intermediateFieldAlgebraicClosure := by exact_mod_cast h8Impl
    push_cast at h9Impl
    linarith
  have inlInr : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hMulBound_33 : E.g.β = R.β := R.hEqInProof_5 p.1 p.2
  have hmono : E.expInProof_12 j ≤ E.g.β * Real.exp (((E.intermediateFieldAlgebraicClosure : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjR inlInr) hη.le)) hβ.le
  have htop : E.g.β * Real.exp (((E.intermediateFieldAlgebraicClosure : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) < subalgebraInProof.h * subalgebraInProof.x := by
    rw [hMulBound_33]
    exact R.hExpStrictBound p.1 p.2
  have ha : subalgebraInProof.a₀ = subalgebraInProof.h * subalgebraInProof.x := rfl
  rw [ha]
  exact (hmono.trans_lt htop).le

end ArtinLSeries.FloorEqZeroCsInfLeTheory
