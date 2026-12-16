import P.SiegelModularVarieties.ThetaSeriesAnalysis.ZpowAddOneZpowAdd

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g M : ℕ} {w w' : submoduleInProof_9 g → ℝ} {f f' : submoduleInProof_9 g → ℂ} {n n' a b c : ℤ} {F F' : submoduleInProof_9 g → Pt g} {v : submoduleInProof_9 g}

namespace AlgebraicNumbersCondition

variable (tm : TM)
include tm

theorem detGtFromBlocks {D H Ψ : submoduleInProof_9 g → Pt g} (hD : PrimrecConstCondition (-15) 0 (-1) D) (hH : PrimrecConstCondition (-14) (-1) (-1) H) (hΨ : PrimrecConstCondition (-15) 0 0 Ψ) :
    (∀ v ∈ mvPowerSeries g, (1 + D v).det ≠ 0) ∧ ∀ i j, matrixInProof_24 (fun _ => 4) fun v : submoduleInProof_9 g =>
      ((fromBlocks 1 (sym v) 0 1 : matrixSymplecticGroup g ℂ) * (fromBlocks 1 0 (H v) 1 : matrixSymplecticGroup g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : matrixSymplecticGroup g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : matrixSymplecticGroup g ℂ)) i j := by
  have N := (nonnegativeBound_4 g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : PrimrecConstCondition (-1) 0 0 D) i j
  have A' : PrimrecConstCondition 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ nonnegativeInProof g by linarith
  have τ : PrimrecConstCondition 3 0 1 (sym (g := g)) := .polynomialIdentity_2 tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : PrimrecConstCondition 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, symEqTop _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : PrimrecConstCondition (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : PrimrecConstCondition (-10) 0 0 _)
  have U : PrimrecConstCondition (-10) 0 (-1) _ := τ.mul tm hH
  have H' : PrimrecConstCondition (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : PrimrecConstCondition 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : PrimrecConstCondition 0 0 0 _ := (((τ.mul tm hD.T : PrimrecConstCondition (-4) 0 0 _).intermediateFieldGt tm (hΨ.le tm) : PrimrecConstCondition (-3) 0 0 _).intermediateFieldGt tm (U.mul tm σ) :
    PrimrecConstCondition (-2) 0 0 _).add tm ((R.le tm : PrimrecConstCondition (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : PrimrecConstCondition 0 0 0 _ := H'.mul tm A'
  have c₄ : PrimrecConstCondition 0 0 0 _ := (((hD.T.up' tm).le tm : PrimrecConstCondition (-7) 0 0 _).intermediateFieldGt tm ((hH.mul tm σ : PrimrecConstCondition (-9) (-1) 0 _).up' tm) :
    PrimrecConstCondition (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ mvPowerSeries g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v hvImpl S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v hvImpl))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v hvImpl => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v hvImpl (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : Pt g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v hvImpl => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v hvImpl (_ + _), transpose_add, transpose_one]
    noncomm_ring

end AlgebraicNumbersCondition
end SiegelOptimalBounds.P
