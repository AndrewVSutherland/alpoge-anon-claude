import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Null

open Module Matrix ThetaCharacteristics.K ChartsAndUniformization
open AlgebraicNumberSetting
open scoped InnerProductSpace
noncomputable section
namespace ThetaConstants

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : snocLast} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem nullEqIntermediateField_2 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : toLexInProof (Fin g) 8) (h : Ω.IsSymm) :
    NullHeightTheory.null Ω b = ex ((natDegreeEqEval b).1 ⬝ᵥ (natDegreeEqEval b).2 : ℚ) * intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : ofRealIdentity (existsEncArr (natDegreeEqEval b)).1 = x := funext fun i => by simp [hx, ofRealIdentity, existsEncArr, natDegreeEqEval]
  have a₂ : ofRealIdentity (existsEncArr (natDegreeEqEval b)).2 = y := funext fun i => by simp [hy, ofRealIdentity, existsEncArr, natDegreeEqEval]
  have a₃ : (((natDegreeEqEval b).1 ⬝ᵥ (natDegreeEqEval b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, natDegreeEqEval, dotProduct]
  rw [intermediateFieldInProof, ThetaCharacteristics.K.aevalIdentity_4, mapsToIdentity, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end ThetaConstants

end
