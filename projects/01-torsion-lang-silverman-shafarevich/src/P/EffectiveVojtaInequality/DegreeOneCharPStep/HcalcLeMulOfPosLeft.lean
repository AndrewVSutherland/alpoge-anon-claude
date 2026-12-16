module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize
public import P.AbcRelativeForms.GrowthFunctionSizes.NumberFieldMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

theorem hcalcLeMulOfPosLeft : BirationalDataCondition_4 := by
  intro hcalc_2 hcalc d ι κ _ _ n s k hn hk
  obtain ⟨c, submoduleInProof_696⟩ : ∃ c : ℕ, c = 5 * k * (d + 1) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [submoduleInProof_696]; positivity
  have hkkImpl : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  obtain ⟨J₀, Q, hC⟩ := hcalc d ι κ n s (c * k) hn (Nat.mul_pos hc hk)
  have hQ : (0 : ℝ) < (Q : ℝ) + J₀ + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + J₀ + 1), by positivity, ?_⟩
  intro F _ _ hd J z r u g τ γ M hOneLeLogDiscr hz hr hg hM hMJ
  obtain ⟨hD1, hPowEqMatrix⟩ := hcalc_2 F
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + J₀ + 1) * J → ((Q : ℝ) + J₀ + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  have hValuationEqValuationLeOneIff := scale _ hOneLeLogDiscr
  have hJ1 : (Q : ℝ) + J₀ + 1 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q), (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  have hk1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [submoduleInProof_696]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hJJ : J ≤ c * J := by nlinarith
  have hPowIdentity_116 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  obtain ⟨p, hp, σ, hPDvdM, hkp, hnorm, hG⟩ := hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
    (by
      have : (Q : ℝ) * logDiscr F ≤ ((Q : ℝ) + J₀ + 1) * logDiscr F := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      have e : logDiscr F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have h1 : varLocalHeight (z l) ≤ τ l * J := (hz l).1
        have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact h1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans hkkImpl, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ varLocalHeight ((r i).coeff a) := (hPowEqMatrix ((r i).coeff a) 1).2.2.2.1
      have h2 : (Q : ℝ) * varLocalHeight ((r i).coeff a) ≤ J := by
        nlinarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      exact h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      have hn1 : intLogHeight (Algebra.norm ℤ (z (u j))) ≤ d * varLocalHeight (z (u j)) := by
        have := (hPowEqMatrix (z (u j)) 1).2.2.2.2.2.2.1
        rwa [hd] at this
      have hz1Impl : varLocalHeight (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans hkkImpl, ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left hz1Impl hd0Impl]
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [hPowIdentity_116]
          field_simp
        have e₂ : (g j : ℝ) * (intLogHeight (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (intLogHeight (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hPowIdentity_116]
      have hk0Impl : (0 : ℝ) ≤ k := by linarith
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Impl.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hkkImpl hkp, hnorm, fun G hG' =>
    hG G (Arithmetic.WittVectorMethod.Core.nullBound_2 p _ n hkkImpl hcpos _ _ γ _ s hG')⟩

end Arithmetic.V.DegreeOneTransfer
