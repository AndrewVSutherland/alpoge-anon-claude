import P.EffectiveAbelianVarieties.RationalPeriodLattices.MatrixAlgConditionRight
import P.EffectiveAbelianVarieties.RationalPeriodLattices.DenseExistsComputable
import P.EffectiveAbelianVarieties.RationalPeriodLattices.LtOfLtOfLeUnfold
import P.EffectiveAbelianVarieties.RationalPeriodLattices.IndexDistinct
import P.EffectiveAbelianVarieties.RationalPeriodLattices.FactorialIdentity
import P.EffectiveAbelianVarieties.RationalPeriodLattices.LinearIntegral

namespace ExplicitAbelianVarieties

open Finset

open private encardLeSizeBound ringHomLeIsOfFinAddOrder from P.EffectiveAbelianVarieties.RationalPeriodLattices.DenseExistsComputable

private theorem rangeBound_13 (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

theorem SubgroupRingAutMatrixActionData.MvPolynomialTotalDegreeCondition_7.encardBound_8 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (algebraicIndependentIdentity : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C)
    {g k t : ℕ} {X : SubgroupRingAutMatrixActionData g k ⊤} (ht : g + k ≤ t) (h : X.MvPolynomialTotalDegreeCondition_7 (rangeFactorial_6 e t)) :
    X.isLocalRingIdentity.encard ≤ rangeFactorial_2 e C t := by
  have h8Impl : 8 ∣ 2 * factorialInProof g := ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.ringHomLeT algebraicIndependentIdentity (ltOfLtOfLeUnfold_2 le_rfl ((by norm_num : 4 ∣ 8).trans h8Impl))
    (by rw [factorialInProof]; positivity) h8Impl (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (rangeBound_13 _ ht)
    exact le_rfl
  · unfold rangeFactorial_2
    refine le_trans ?_ (rangeBound_13 _ ht)
    exact le_rfl

theorem addLeAddPairingConjugate : TorsionBoundCondition := by
  intro e C algebraicIndependentIdentity g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := indexDistinct_4 A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := pairingConjugate _ Γ X i₀
  have hG : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * Γ.index ≤ 8 * g * factorialInProof_50 (g + d) := by gcongr
  have bound := encardLeSizeBound linearIntegral (c := fun t => (factorialInProof_11 (t + rangeFactorial_6 e t)).factorial)
    (B := rangeFactorial_2 e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (SubgroupRingAutMatrixActionData.MvPolynomialTotalDegreeCondition_7.encardBound_8 algebraicIndependentIdentity ht) (X.factorialIdentity_3 (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(ringHomLeIsOfFinAddOrder A).trans k, k⟩

end ExplicitAbelianVarieties
