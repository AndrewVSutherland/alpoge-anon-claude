import P.EffectiveVojtaInequality.FunctionFieldDerivations.EffectiveFormLiftCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.AbcRelativeForms.GrowthFunctionSizes.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module
open Arithmetic.modularFormCard (varLocalHeight)
open Fintype (card)

private theorem addLePow_210 {G : ℕ → ℕ} (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {b k : ℕ} (hk : k ≤ b) :
    G (4 * b * k) + 1 ≤ G^[6] b := by
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) (h.powBoundInProof_7 b)
  have hb2 : b ≤ G^[2] b := h.bLePow 2 b
  have cardBaseChange : 4 * b ≤ G^[3] b := h.mulLeMax h4 hb2
  have hk3 : k ≤ G^[3] b := hk.trans (h.bLePow 3 b)
  have hK : 4 * b * k ≤ G^[4] b := h.mulLeMax cardBaseChange hk3
  have hG : G (4 * b * k) ≤ G^[5] b := h.powBoundInProof_4 hK
  have h1 : 1 ≤ G^[5] b := h.up (le_trans (by norm_num) (h.powBoundInProof_7 b)) (by norm_num)
  exact h.add_memInProof hG h1

private theorem normFinrankEqZero (F : Type) [Field F] [NumberField F] : normFinrank (0 : 𝓞 F) = 0 := by
  simp [normFinrank, Arithmetic.intLogHeight]

theorem hcalcCard_4 : EffectiveFormLiftCondition_8 := by
  intro hS G G' hL hcalc ι κ _ _ n s k hn hk
  set b := card ι + card κ + n + s + k
  obtain ⟨c, submoduleInProof_696⟩ : ∃ c : ℕ, c = 4 * b := ⟨_, rfl⟩
  have hkbImpl : k ≤ b := by omega
  have hc : 0 < c := by omega
  have hkkImpl : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have hValueEqZero_18 : b ≤ c * k := by rw [submoduleInProof_696]; nlinarith
  have hbound : G (c * k) + 1 ≤ G' b := by
    rw [submoduleInProof_696]
    exact hL.le (addLePow_210 hL.1 hkbImpl) (by norm_num)
  set Q := G (c * k)
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hbound
  intro F _ _ J z r u g τ γ M hslImpl hz hr hg hM hMJ
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  obtain ⟨-, hframesInProof⟩ := hS F
  have hMulEqLeMulOfOneLeRight_2 := scale _ hslImpl
  have hL1Impl : 1 ≤ logFinrank (G' b) F := (hframesInProof _).1
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have hcR : (c : ℝ) = 4 * b := by rw [submoduleInProof_696]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJJ : J ≤ c * J := by nlinarith
  have hCastLeIdentity_6 : (k : ℝ) ≤ b := Nat.cast_le.2 hkbImpl
  have hk1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hPowIdentity_116 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  have hFieldTermLeMul : sizeMvPolynomial Q F ≤ c * J := by
    obtain ⟨-, intermediateFieldAdjoin_53, hmono⟩ := hframesInProof Q
    have hmonImpl := hmono (G' b) (by omega)
    rw [intermediateFieldAdjoin_53]
    nlinarith
  obtain ⟨p, hp, σ, hPDvdM, hkp, mvPolynomialInProof_1019⟩ := hcalc F ι κ n s (c * k) (c * J) (by omega) (by omega) hn (by omega)
    (by omega) hFieldTermLeMul z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hkkImpl, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ varLocalHeight ((r i).coeff a) := Arithmetic.modularFormCard.valueNonneg_7 _
      have h2 : (Q : ℝ) * varLocalHeight ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      refine ⟨hg1.trans hkkImpl, fun h0 => ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [h0, normFinrankEqZero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [hPowIdentity_116]
          field_simp
        have e₂ : (g j : ℝ) * (normFinrank (z (u j)) / (c * J)) = (g j * (normFinrank (z (u j)) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hPowIdentity_116]
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Impl.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hkkImpl hkp, fun P hP =>
    mvPolynomialInProof_1019 P (Arithmetic.WittVectorMethod.Core.nullBound_2 p _ n hkkImpl hcpos _ _ γ _ s hP)⟩

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
