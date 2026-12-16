import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open Fintype (card)

private theorem powLeLog_37 (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ logInProof_15 0 (arithmeticInProof_35 a β) := by
  have differentiableOnEqExp : Nat.log 2 (arithmeticInProof_35 a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold arithmeticInProof_35
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold logInProof_15
  rw [differentiableOnEqExp]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))

private theorem linearIndependentRow_5 {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
    (h : LinearIndependent F (M.map (Rat.cast : ℚ → F)).row) : LinearIndependent ℚ M.row := by
  have hQ : LinearIndependent ℚ (M.map (Rat.cast : ℚ → F)).row :=
    h.restrict_scalars (by
      intro x y hxy
      simp only [Rat.smul_one_eq_cast] at hxy
      exact_mod_cast hxy)
  refine LinearIndependent.of_comp (AlgHom.compLeft (Algebra.ofId ℚ F) ι).toLinearMap ?_
  convert hQ using 1
  ext i l
  change Algebra.ofId ℚ F (M i l) = _
  simp

theorem fIdentityLog : NumberFieldGermCondition_6 := by
  intro hreg hsum fIdentity hvalImpl F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph hJImpl hs hγ hCoeffMemL pNat_3 hc hτ hU hli f₀
  have mvPolynomialInProof_11 := powLeLog_37 a β
  set S := logInProof_15 0 (arithmeticInProof_35 a β)
  have hASImpl : arithmeticExplicitInequalities_2 a β = S ^ 4 := rfl
  set A := arithmeticExplicitInequalities_2 a β
  have hSA : S ≤ A := by rw [hASImpl]; exact Nat.le_self_pow (by norm_num) S
  have hMulEqBy_243 : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [hASImpl]; ring
  have hCardEqBy_29 : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := pNat_3.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  have hCardIdentity_25 : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    hCardEqBy_29.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have hSLImpl : S ≤ size L :=
    hSA.trans (hCoeffMemL.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have finsuppSingle_53 : ∀ l, MatrixDerivationCondition X (size L) (τ l) := by
    intro l
    obtain ⟨hdegImpl, hnorm⟩ := hτ l
    exact ⟨hdegImpl.trans hSLImpl, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) hSLImpl))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have hDimIdentity_3 : ∀ l, 𝒢.CoeffEvalCondition X (L + dimInProof A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA hCoeffMemL hX hCardIdentity_25 (fun k => (hc k).1) (finsuppSingle_53 l)
  have hDimIdentity_5 : ∀ l, 𝒢.CoeffEvalCondition X (L + dimInProof A 1 + dimInProof A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + dimInProof A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (hDimIdentity_3 l)
  obtain ⟨hAevalEqAlgebraMap_3, hrows⟩ := fIdentity hreg ℚ F 𝒢 𝒢' ε A X (L + dimInProof A 1) (Fin N) f₀ pNat_3 hDimIdentity_3
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (hvalImpl ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have hv0Impl : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (hvalImpl ℚ 𝒢 _ c (τ l) hmem).2.1
  have hValuationIdentity_33 : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, hAevalEqAlgebraMap_3 l, eq_ratCast]
  have hLinearIndependentIdentity_9 : 𝒢'.mvPolynomialIffEval (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.mvPolynomialIffEval 𝒢.D f₀).map Rat.cast := by
    have hfunImpl : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [hfunImpl, hrows]
    ext i l
    simp [eq_ratCast]
  have hNeInProof : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [hValuationIdentity_33 l, h, Rat.cast_zero])
  have hMulIdentity_481 : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [hASImpl]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) hJImpl hMulIdentity_481 hnum
  have carrierInProof_15 : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [hv0Impl l]
      _ ≤ A * J := hH
  rw [hLinearIndependentIdentity_9] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact hMulIdentity_481.trans hMulEqBy_243, fun l => ⟨hDimIdentity_5 l, hNeInProof l⟩⟩, carrierInProof_15⟩,
    linearIndependentRow_5 _ hli, hValuationIdentity_33, hLinearIndependentIdentity_9⟩

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
