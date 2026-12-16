import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal Classical

namespace CoeProdRpowInvNatCastPowTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valueNonneg_104 (hP : ValuationCondition_7) (β : Valuation k ℝ≥0) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).hitImpl p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

end CoeProdRpowInvNatCastPowTheory

open CoeProdRpowInvNatCastPowTheory in
theorem rootSharpMordellConjecture_9 : ValuationConditionBelowCondition_3 := by
  intro hP hS hO hF k K _ _ _ _ X s b hb β N w hN hβ φ hφ c ρ hρ ν hν
  obtain ⟨-, hfd, -, -⟩ := hO k K X s b hb
  have hk : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (F := K)
  have hkx : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have htrImpl := fun i => ((hF k K X s b hb) w φ hφ i).1
  set ψ := φ * endInProof_2 X b ^ w with hψ
  set G : ℝ := ⨆ i : Fin (asIdealEqP X), algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X (ψ ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))
  have hG0Impl : 0 ≤ G := Real.iSup_nonneg fun i => Real.rpow_nonneg (valueNonneg_104 hP β _ c hρ) _
  have hvalImpl : ∀ p : k[X],
      (ν (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) p)) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ := by
    intro p
    rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hν p
  have hle : ν ψ ≤ G.toNNReal := by
    refine hS k⟮X.x⟯ K ℝ≥0 ν ψ _ N hN ?_ ?_
    · have h1 := hν (C (N.factorial : k))
      rw [aeval_C, (hP k β c ρ hρ).const, map_natCast] at h1
      have h2 : (β (N.factorial : k) : ℝ) = 1 := by exact_mod_cast hβ
      exact_mod_cast h1.trans h2
    · intro i hi
      rw [← htrImpl (i + 1)]
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, hvalImpl, Real.coe_toNNReal _ hG0Impl]
      have hg := valueNonneg_104 hP β (algebraicIndependentEqZero X (ψ ^ (i + 1))) c hρ
      have hi' : algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ)) ≤ G :=
        le_ciSup (f := fun j : Fin (asIdealEqP X) =>
          algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X (ψ ^ (j.1 + 1))) c ρ ^ (1 / (j.1 + 1 : ℝ))) (Finite.bddAbove_range _) ⟨i, hi⟩
      calc algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X (ψ ^ (i + 1))) c ρ
          = (algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ))) ^ (i + 1) := by
            rw [one_div, show (i + 1 : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_inv_natCast_pow hg (Nat.succ_ne_zero i)]
        _ ≤ G ^ (i + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hg _) hi' _
  have hlinImpl : ∀ j, (ν (X.x - algebraMap k K (b j)) : ℝ) = max ρ (β (c - b j)) := by
    intro j
    have h1 := hν (Polynomial.X - C (b j))
    rwa [map_sub, aeval_X, aeval_C, (hP k β c ρ hρ).lin] at h1
  have hPosOfMulPosRightIdentity : 0 < ∏ j, max ρ (β (c - b j) : ℝ) :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hρ (le_max_left _ _)
  have hmainImpl : (ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w ≤ G := by
    have h1 : (ν ψ : ℝ) ≤ G := by
      have h2 := NNReal.coe_le_coe.mpr hle
      rwa [Real.coe_toNNReal _ hG0Impl] at h2
    rw [hψ, map_mul, map_pow, endInProof_2, map_prod, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_prod] at h1
    simpa only [hlinImpl] using h1
  show (ν φ : ℝ) * ρ ^ w ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w
  calc (ν φ : ℝ) * ρ ^ w
      = ((ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w) * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ hPosOfMulPosRightIdentity.ne')]
    _ ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w :=
        mul_le_mul_of_nonneg_right hmainImpl (pow_nonneg (div_nonneg hρ.le hPosOfMulPosRightIdentity.le) _)

end Arithmetic.Parshin.Val
