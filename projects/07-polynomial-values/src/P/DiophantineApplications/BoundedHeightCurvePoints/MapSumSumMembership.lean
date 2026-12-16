module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ShiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

private lemma coeffCondition_78 {G : ℚ[X][X]} {r s : ℕ} (hrs : r ≤ s) (hG : CoeffCondition_12 G r) :
    CoeffCondition_12 G s :=
  fun i j h => hG i j (by omega)

private lemma sumMembership_94 {ι : Type*} {s : Finset ι} {f : ι → ℚ[X][X]} {r : ℕ}
    (hf : ∀ k ∈ s, CoeffCondition_12 (f k) r) : CoeffCondition_12 (∑ k ∈ s, f k) r := by
  intro i j h
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk => hf k hk i j h

private lemma coeffAddAddZero {G H : ℚ[X][X]} {r : ℕ} (hG : CoeffCondition_12 G r) (hH : CoeffCondition_12 H r) :
    CoeffCondition_12 (G + H) r := by
  intro i j h
  rw [coeff_add, coeff_add, hG i j h, hH i j h, add_zero]

private lemma coeffMulFinsetSumCoeff {G H : ℚ[X][X]} {r s : ℕ} (hG : CoeffCondition_12 G r) (hH : CoeffCondition_12 H s) :
    CoeffCondition_12 (G * H) (r + s) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun kl existsDenCast => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun aevalEqZero hmn => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at existsDenCast hmn
  by_cases h1 : r < kl.1 + aevalEqZero.1
  · rw [hG _ _ h1, zero_mul]
  · rw [hH kl.2 aevalEqZero.2 (by omega), mul_zero]

private lemma coeffCIteEqRightIff (c : ℚ) : CoeffCondition_12 (C (C c)) 0 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_C]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma coeffCCoeffX : CoeffCondition_12 (C X) 1 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_X]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma coeffXCoeffOne : CoeffCondition_12 (X : ℚ[X][X]) 1 := by
  intro i j h
  rw [coeff_X]
  split_ifs with hi
  · subst hi
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma succPowSucc_23 {G : ℚ[X][X]} {r : ℕ} (hG : CoeffCondition_12 G r) (n : ℕ) :
    CoeffCondition_12 (G ^ n) (n * r) := by
  induction n with
  | zero => simpa using coeffCIteEqRightIff 1
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using coeffMulFinsetSumCoeff ih hG

private lemma gEqSupport_2 (G : ℚ[X][X]) :
    G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, C (C ((G.coeff i).coeff j)) * (C X) ^ j * X ^ i := by
  calc G = ∑ i ∈ G.support, C (G.coeff i) * X ^ i := G.as_sum_support_C_mul_X_pow
    _ = _ := Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]

private def mvPolynomialInProof_300 (a b : ℚ) : ℚ[X][X] →+* ℚ[X][X] :=
  (compRingHom (X + C (C b))).comp (mapRingHom (compRingHom (X + C a)))

private lemma shiftEqMvPolynomial (G : ℚ[X][X]) (a b : ℚ) : shift G a b = mvPolynomialInProof_300 a b G := rfl

private lemma mvPolynomialIdentity_379 (a b c : ℚ) : mvPolynomialInProof_300 a b (C (C c)) = C (C c) := by
  simp [mvPolynomialInProof_300]

private lemma mvPolynomialEqAdd_10 (a b : ℚ) : mvPolynomialInProof_300 a b (C X) = C X + C (C a) := by
  simp [mvPolynomialInProof_300]

private lemma mvPolynomialEqAdd_11 (a b : ℚ) : mvPolynomialInProof_300 a b X = X + C (C b) := by
  simp [mvPolynomialInProof_300]

theorem mapSumSumMembership : CoeffConditionShiftCondition := by
  intro G a b r hG
  rw [shiftEqMvPolynomial, gEqSupport_2 G, map_sum]
  refine sumMembership_94 fun i _ => ?_
  rw [map_sum]
  refine sumMembership_94 fun j hj => ?_
  have hij : i + j ≤ r := by
    by_contra h
    exact (mem_support_iff.mp hj) (hG i j (by omega))
  rw [map_mul, map_mul, map_pow, map_pow, mvPolynomialIdentity_379, mvPolynomialEqAdd_10, mvPolynomialEqAdd_11]
  have hx : CoeffCondition_12 (C X + C (C a) : ℚ[X][X]) 1 :=
    coeffAddAddZero coeffCCoeffX (coeffCondition_78 (by omega) (coeffCIteEqRightIff a))
  have hy : CoeffCondition_12 (X + C (C b) : ℚ[X][X]) 1 :=
    coeffAddAddZero coeffXCoeffOne (coeffCondition_78 (by omega) (coeffCIteEqRightIff b))
  refine coeffCondition_78 ?_
    (coeffMulFinsetSumCoeff (coeffMulFinsetSumCoeff (coeffCIteEqRightIff _) (succPowSucc_23 hx j))
      (succPowSucc_23 hy i))
  omega

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
