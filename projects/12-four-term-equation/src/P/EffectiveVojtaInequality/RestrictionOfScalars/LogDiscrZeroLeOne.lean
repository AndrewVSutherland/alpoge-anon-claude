module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework NumberField

theorem powLePrimitiveElementConstant (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem addLePrimitiveElementConstant (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem logDiscrZeroLeOne : ArithmeticCondition_298 := by
  intro coeToRingHomInProof_2 hMin hMulEqBy_2 hAnalyticAtLeMax F _ _ d hd
  have hX : 0 ≤ logDiscr_7 F := zero_le_one.trans (oneLeLogDiscr F)
  obtain ⟨θ, hdegImpl, hθ⟩ := coeToRingHomInProof_2 F d hd
  obtain ⟨f, hmonImpl, hfd, oneLeExpExp, hind, coeffInProof_64⟩ := hMin F d θ hd hdegImpl hθ
  obtain ⟨Δ, hNeInProof, hrootsInProof_8, hArithmeticLeAdd, hcoord⟩ := hMulEqBy_2 F d θ f hd hmonImpl hfd oneLeExpExp hind hθ
  choose c hc using hcoord
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have haddImpl : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c haddImpl
  have hcoImpl : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := hmonImpl
      hNatDegreeEqD := hfd
      root := oneLeExpExp
      indep := hind
      normIdentity_2 := hrootsInProof_8
      ne := hNeInProof
      hPrimitiveElementConstantBound := le_trans hArithmeticLeAdd (mul_le_mul_of_nonneg_right (powLePrimitiveElementConstant d) hX)
      hCoeffLePrimitiveElementConstant := coeffInProof_64
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (addLePrimitiveElementConstant d) hX)
      coord := fun x => by rw [hcoImpl]; exact hc x
      hLogBound_22 := fun x a => by
        rw [hcoImpl]
        exact hAnalyticAtLeMax F d θ f Δ hd hmonImpl hfd oneLeExpExp hind hθ hNeInProof hArithmeticLeAdd x (c x) (hc x) a }

end Arithmetic
