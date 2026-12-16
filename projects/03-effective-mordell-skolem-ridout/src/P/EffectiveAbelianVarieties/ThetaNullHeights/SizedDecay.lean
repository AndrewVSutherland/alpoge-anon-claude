import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition
import P.EffectiveAbelianVarieties.QExpansionSystems.Range
import P.EffectiveAbelianVarieties.HermiteReduction.ArithmeticAbelianHeights
import P.EffectiveAbelianVarieties.ThetaNullHeights.SlopeLePow
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open QExpansionSystems Height Module NumberField Arithmetic.V.EffectiveForm ExplicitAbelianVarieties ThetaCharacteristics.K
open scoped Nat

namespace LiftLiftConditionCondition_8

theorem aevalIdentity_40 {g M : ℕ} (hM : M ≠ 0) (h₄ : 4 ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) :
    ∃ χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M, PhaseCondition χ ∧ ∀ c, expInProof M Ω (χ c) ≠ 0 := by
  obtain ⟨χ, a, b⟩ := intermediateFieldNeZero addCommInProof neIffEvenTwo hM h₄ h
  exact ⟨χ, a, fun c => by
    rw [mulIdentity_20 h.1]
    exact mul_ne_zero (Complex.exp_ne_zero _) (b c)⟩

theorem rangeLePow_40 {G : ℕ → ℕ} (hG : ValuationCondition G) {g M k A N : ℕ} (hM : 0 < M) (hk : 0 < k)
    (hN : 4 ^ g * (4 * k + 1) = N + 1) :
    systemInProof_2 (rangeInProof_24 (G (g + M + A)) N) ≤ G^[99] (g + M + k + A) := by
  have h4 : k + 1 ≤ 4 ^ k := Nat.lt_pow_self (by norm_num)
  have hD : 2 * (4 ^ g * (4 * k + 1)) ≤ G (g + M + k + A) :=
    calc 2 * (4 ^ g * (4 * k + 1)) ≤ 2 * (4 ^ g * (8 * 4 ^ k)) := by gcongr; omega
      _ = 4 ^ (g + k + 2) := by ring
      _ ≤ (g + M + k + A + 2) ^ (g + k + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + M + k + A + 2) ^ (g + M + k + A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := hG.2 _
  rw [hN] at hD
  have hA : G (g + M + A) ≤ G (g + M + k + A) := hG.1 (by omega)
  have hB : rangeInProof_24 (G (g + M + A)) N ≤ G^[1 + 1] (g + M + k + A) :=
    hG.powBoundInProof_33 (by rw [Function.iterate_one]; omega) (by rw [Function.iterate_one]; omega)
  exact Arithmetic.AckermannBounds.PairFilterLogUpdateCommData.powBoundInProof_449 hG hB

end LiftLiftConditionCondition_8

open LiftLiftConditionCondition_8 in
theorem sizedDecay : LiftLiftConditionCondition_8 := by
  intro G G' hG hF g M k n A δ _ Φ hM h4 hk hcov heightLeFinrank τ hτ L _ _ i y ⟨ρ, hy⟩
  obtain ⟨S, _, X, sized, decay, -, fib, -, s, hX⟩ := hF g M k n A δ Φ hM h4 hk hcov heightLeFinrank
  have M0 : 0 < M := lt_of_lt_of_le (by unfold factorialInProof; positivity) hM
  obtain ⟨χ, hχ, ne⟩ := aevalIdentity_40 M0.ne' h4 hτ
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  have hρ : ρ ≠ 0 := fun o => ne (0, 0) (by simp [hy, o])
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 heightLeFinrank.pos.ne'
  let _ := i.toAlgebra
  have alg (j : δ) : IsIntegral L (Φ τ j / ρ ^ k) := by
    have h := (evalEqZero X fib).isAlgebraicAdjoin_4 (decay χ hχ) (by positivity) (by omega) s hξ hρ
      (fun a => by
        change IsAlgebraic ℚ (X.base s ξ a / ρ)
        rw [h₀, hy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hρ]
        exact (Algebra.IsAlgebraic.isAlgebraic (y a)).algHom i.toRatAlgHom)
      (fun c => by change X.base s ξ (χ c) ≠ 0; rw [h₀]; exact ne c) j
    change IsAlgebraic ℚ (X.form s ξ j / ρ ^ (4 * k)) at h
    simp only [h₁] at h
    rw [mul_comm 4 k, pow_mul, ← div_pow] at h
    have := (isAlgebraic_natCast (R := ℚ) n).inv.mul (h.of_pow four_pos)
    rw [mul_div_assoc, inv_mul_cancel_left₀ n0] at this
    exact (this.tower_top L).isIntegral
  let E := IntermediateField.adjoin L (Set.range fun j => Φ τ j / ρ ^ k)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun _ ⟨j, e⟩ => e ▸ alg j
  haveI : NumberField E := .of_module_finite L E
  let w : δ → E := fun j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hw : Φ τ = ρ ^ k • (algebraMap E ℂ ∘ w) :=
    funext fun j => (mul_div_cancel₀ _ (pow_ne_zero _ hρ)).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, algebraMap E ℂ, w, rfl, ⟨ρ ^ k, hw⟩, ?_⟩
  have card : Fintype.card (toLexInProof (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  obtain ⟨N, hN1⟩ : ∃ N, 4 ^ g * (4 * k + 1) = N + 1 := ⟨_, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))).symm⟩
  have hN : Fintype.card (toLexInProof (Fin g) 2) + 4 * k * 4 ^ g = N + 1 := by rw [card, ← hN1]; ring
  obtain ⟨Y, hd, hr, hvImpl⟩ := domainIdentity_2 X sized (by omega) χ hN
  obtain ⟨-, cα, -, coreCondition_55, -⟩ := sized.card
  obtain ⟨b₁, b₂, -⟩ := mulLeRange_4 (G (g + M + A)) N
  have hi : ∀ z, algebraMap E ℂ (algebraMap L E z) = i z := fun _ => rfl
  have wNeZero : ∀ c, y (χ c) ≠ 0 := fun c o => ne c (by simp [hy, o])
  let y' : CharZeroDerivationRankGermData g M → E := algebraMap L E ∘ y
  have hprodImpl : ∏ c, y' (χ c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero (algebraMap L E)).2 (wNeZero c)
  have key := cardElim _ _ _ _ _ _ Y Sum.inr Sum.inl
    ((Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul cα cα).trans b₁)) (coreCondition_55.trans (le_trans (by nlinarith) b₂))
    (inrInProof_20 X fib hr hvImpl) (fun j => dominatesInr_2 X fib (decay χ hχ) (by positivity) hd hr hvImpl j)
    E (algebraMap E ℂ) ((∏ c, y' (χ c)) • w ^ (4 * 4 ^ g)) (fun q => (y' ^ N) q.1 * y' q.2)
    (Y.value s ξ) ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (ρ ^ Fintype.card (toLexInProof (Fin g) 2) * ((n : ℂ) ^ 4 * ρ ^ (4 * k)) ^ 4 ^ g) (ρ ^ (N + 1))
    (mul_ne_zero (pow_ne_zero _ hρ) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ hρ))))
    (funext fun j => by
      simp only [hvImpl, elimBase, Function.comp_apply, Sum.elim_inl, h₀, h₁, hy, hw, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, map_mul, map_prod, map_pow, y', hi, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
      ring)
    (funext fun q => by
      simp only [hvImpl, elimBase, Function.comp_apply, Sum.elim_inr, h₀, hy, Pi.smul_apply, smul_eq_mul, map_mul,
        Pi.pow_apply, map_pow, y', hi]
      ring)
  rw [logHeight_smul_eq_logHeight _ hprodImpl, logHeight_pow] at key
  have up := QExpansionSystems.logHeightBound_42 (y' ^ N) y'
  rw [logHeight_pow] at up
  have m : (0 : ℝ) < finrank L E := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ E : ℝ) = finrank ℚ L * finrank L E := by rw [← finrank_mul_finrank ℚ L E, Nat.cast_mul]
  have hy' : logHeight y' = finrank L E * logHeight y := by
    have := ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity (algebraMap L E) y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have hLogBound : (N : ℝ) + 1 = 4 ^ g * (4 * k + 1) := by exact_mod_cast hN1.symm
  have subgroupInProof_24 : (systemInProof_2 (rangeInProof_24 (G (g + M + A)) N) : ℝ) ≤ G' (g + M + k + A) := by
    exact_mod_cast (rangeLePow_40 hG.1 M0 hk hN1).trans (hG.2 _)
  have e1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have P0 : 0 ≤ (finrank L E : ℝ) * logHeight y := mul_nonneg m.le (logHeight_nonneg y)
  have A1 : (N : ℝ) * (finrank L E * logHeight y) + finrank L E * logHeight y =
      4 ^ g * (4 * k + 1) * (finrank L E * logHeight y) := by rw [← hLogBound]; ring
  have A2 : (systemInProof_2 (rangeInProof_24 (G (g + M + A)) N) : ℝ) * (finrank ℚ L * finrank L E) ≤
      G' (g + M + k + A) * (finrank ℚ L * finrank L E) := mul_le_mul_of_nonneg_right subgroupInProof_24 (by positivity)
  have BallEncardCondition : (G' (g + M + k + A) : ℝ) * (finrank ℚ L * finrank L E) ≤
      4 * 4 ^ g * (G' (g + M + k + A) * (finrank ℚ L * finrank L E)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have BallSigCondition : 0 ≤ 3 * 4 ^ g * ((finrank L E : ℝ) * logHeight y) := by positivity
  rw [hy'] at up
  rw [f] at key
  push_cast at key
  rw [logHeightFinrank_3, div_le_iff₀ m]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * 4 ^ g)
  linarith

end Arithmetic.AbelianHeights.ThetaNullHeight
