import P.PadicFrobeniusMethod.SenTheory.IdealLeRfl
import P.PadicFrobeniusMethod.SenTheory.AffineHeightEqLogHeight

set_option autoImplicit false
noncomputable section
namespace PureShimura.SenOperators.X
open Matrix Filter Topology
theorem detEqFromCols {A : Type} [NormedCommRing A] {κ : Type} [DecidableEq κ] {r : ℝ} (tendstoGtAtTop : 0 ≤ r) {X Y Z : Matrix κ κ A} (x : matrixInProof_2 r (X - 1))
    (y : matrixInProof_2 r Y) (z : matrixInProof_2 r (Z - 1)) : matrixInProof_2 r (fromBlocks X Y 0 Z - 1) := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  · exact x i j
  · simpa using y i j
  · simpa using tendstoGtAtTop
  · exact z i j
theorem isIntegralToSubring : CanonicalHeightsBaseCondition := by
  intro HE supportMonomial p _ S ζ A c T κ _ _ ρ N hN Θ ε hc hm hS e
  have q0 := invPosOutLt (p := p)
  obtain ⟨mulIdentity_60, ha, ha'⟩ := hc ((p : ℝ)⁻¹ ^ 20) (by positivity)
  obtain ⟨M, hM, valueEqZero_22⟩ := (T.inlEqMvPolynomial N hN).2.2.1 mulIdentity_60 ha
  obtain ⟨C, hC⟩ := HE p S ζ A c T M hM
  have m0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := min 1 (ε / max C 1)) (by positivity)
  have totalDegreeIffEval : d ≠ 0 := norm_pos_iff.1 d0
  have d2 : ‖d‖ ≤ 1 := d1.le.trans (min_le_left _ _)
  refine ⟨‖d‖ * (p : ℝ)⁻¹ ^ 20, by positivity, fun ρ' carrierInProof hc' hm' hS' h => ?_⟩
  have key : ∀ (g : S.G) (r : ℝ), 0 ≤ r → matrixInProof_2 r (ρ g - 1) → matrixInProof_2 (‖d‖ * r) (ρ' g - ρ g) →
      matrixInProof_2 r (fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g) - 1) := fun g r tendstoGtAtTop a b => by
    refine detEqFromCols tendstoGtAtTop a (mono (coeSmulMapSmulEq (norm_inv d).le b) (le_of_eq (by field_simp))) ?_
    simpa using add (mono b (mul_le_of_le_one_left tendstoGtAtTop d2)) a
  obtain ⟨hOneNeZero, s2, n2Impl⟩ := hC (κ ⊕ κ) (fun g => fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g)) (fun η hValuePos_3 => by
      obtain ⟨N₁, h1, a1⟩ := hc (‖d‖ * η) (by positivity)
      obtain ⟨N₂, h2, a2⟩ := hc' (‖d‖ * η) (by positivity)
      obtain ⟨N₃, h3, expLeNorm⟩ := (T.inlEqMvPolynomial N₁ h1).2.2.1 N₂ h2
      refine ⟨N₃, h3, fun g hg => key g η hValuePos_3.le (mono (a1 g (expLeNorm hg).1) (mul_le_of_le_one_left hValuePos_3.le d2)) ?_⟩
      simpa using intermediateFieldGt (a2 g (expLeNorm hg).2) (a1 g (expLeNorm hg).1))
    ⟨by simp [hm.1, hm'.1], fun g hg k hk => by
      simp only [fromBlocks_multiply, hm.2 g (valueEqZero_22 hg).1 k (valueEqZero_22 hk).1, hm'.2 g (valueEqZero_22 hg).1 k (valueEqZero_22 hk).1, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        sub_self, smul_zero, sub_add_sub_cancel']⟩
    fun g hg => key g _ (by positivity) (ha' g (valueEqZero_22 hg).2) (h g (valueEqZero_22 hg).1)
  have x := supportMonomial p S ζ A c T κ ρ (κ ⊕ κ) _ (fromRows 1 0) Θ hOneNeZero hS s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul]⟩
  have y := supportMonomial p S ζ A c T κ ρ' (κ ⊕ κ) _ (fromRows 1 (d • 1)) carrierInProof hOneNeZero hS' s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul, smul_smul, totalDegreeIffEval]⟩
  intro i j
  have x' := congrFun (congrFun x (.inl i)) j
  have y' := congrFun (congrFun y (.inl i)) j
  simp [SubringGenEvalCanData.up, Matrix.mul_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] S.Λ)] at x' y'
  rw [Matrix.sub_apply, x', y', add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', mul_comm]
  exact (mul_le_mul_of_nonneg_left ((n2Impl _ _).trans (le_max_left C 1)) d0.le).trans
    ((le_div_iff₀ m0).1 (d1.le.trans (min_le_right _ _)))
end PureShimura.SenOperators.X
