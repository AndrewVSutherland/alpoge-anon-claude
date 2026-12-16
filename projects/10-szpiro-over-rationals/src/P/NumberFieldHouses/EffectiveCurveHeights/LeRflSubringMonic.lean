import P.NumberFieldHouses.EffectiveCurveHeights.DataSubringCondition
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity

namespace Arithmetic.D
open Polynomial

private theorem subringMonic_2 : subringInProof_262.Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem subringIdentity_51 : subringInProof_262.natDegree = 2 := natDegree_X_pow_sub_C

private theorem coeffEqMvPolynomial_10 {K : Type} [Field K] (i : Fin 2) (G : (subringInProof_4 K)[X]) (n : ℕ) :
    (natDegreeBound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  unfold natDegreeBound
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem subringEqMvPolynomial_8 (n : ℕ) : subringInProof_262.coeff n =
    if n = 2 then 1 else if n = 0 then -(MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6) else 0 := by
  simp only [subringInProof_262, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | simp_all

private theorem subringEqMvPolynomial_9 : mvPolynomialLam subringInProof_262 1 0 0 = C (-(6 * MvPolynomial.X 0 ^ 5) : subringInProof_4 ℚ) := by
  ext n : 1
  simp only [mvPolynomialLam, map_one, one_mul, map_zero, zero_mul, add_zero, coeffEqMvPolynomial_10, coeff_C, subringEqMvPolynomial_8]
  split_ifs <;> subst_vars <;> simp_all [Derivation.leibniz_pow]

private theorem rescaleIdentity (c : subringInProof_4 ℚ) : finrankBound subringInProof_262 (C c) = c ^ 2 := by
  unfold finrankBound
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' subringMonic_2).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, subringIdentity_51]

private theorem mvPolynomialIdentity_689 :
    MvPolynomial.eval ![0, 1] (finrankBound subringInProof_262 (derivative subringInProof_262)) = 4 := by
  unfold finrankBound
  rw [normIdentity_4 (MvPolynomial.eval ![(0 : ℚ), 1]) subringMonic_2]
  have hmapImpl : subringInProof_262.map (MvPolynomial.eval ![(0 : ℚ), 1]) = X ^ 2 - C (-1 : ℚ) := by
    simp [subringInProof_262]
  have hDerivativeEqMul : (derivative subringInProof_262).map (MvPolynomial.eval ![(0 : ℚ), 1]) = C 2 * X := by
    rw [← derivative_map, hmapImpl]
    simp
    rw [one_add_one_eq_two]
    exact (map_ofNat C 2).symm
  rw [hmapImpl, hDerivativeEqMul]
  have hP : (X ^ 2 - C (-1 : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hP0 : (X ^ 2 - C (-1 : ℚ)) ≠ 0 := hP.ne_zero
  have hdim : (AdjoinRoot.powerBasis hP0).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have oneLeExpExp : Algebra.norm ℚ (AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))) = 1 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP0)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hP.leadingCoeff, inv_one, map_one, mul_one, hdim] at h
    rw [h]
    simp
  have hfin : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, hdim]
  rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
    oneLeExpExp, hfin]
  norm_num

theorem leRflSubringMonic : DataSubringCondition := by
  refine ⟨by norm_num, le_rfl, ⟨subringMonic_2, subringIdentity_51, ?_⟩, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · intro i hi
    rw [subringEqMvPolynomial_8]
    interval_cases i
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 6).sub (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 6)).neg
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact MvPolynomial.isHomogeneous_zero (Fin 2) ℚ _
    · rw [ite_eq_left rfl]
      exact MvPolynomial.isHomogeneous_one (Fin 2) ℚ
  ·
    set AlgebraicNumbersImpl := AlgebraicClosure ℚ
    have hG : subringInProof_262.map (MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl)) =
        X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) AlgebraicNumbersImpl)) := by
      simp [subringInProof_262]
    rw [hG]
    have hmonImpl : (X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) AlgebraicNumbersImpl))).Monic :=
      monic_X_pow_sub_C _ two_ne_zero
    by_contra hn
    obtain ⟨c₁, c₂, h0, h1⟩ := (hmonImpl.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_X_pow_sub_C).1 hn
    simp only [coeff_sub, coeff_X_pow, coeff_C] at h0 h1
    norm_num at h0 h1
    have hc : c₂ = -c₁ := by linear_combination -h1
    subst hc
    have hsq : (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) AlgebraicNumbersImpl) = c₁ * c₁ := by
      linear_combination -h0
    let ψ : MvPolynomial (Fin 2) AlgebraicNumbersImpl →+* AlgebraicNumbersImpl[X] := (MvPolynomial.aeval (![X, 1] : Fin 2 → AlgebraicNumbersImpl[X])).toRingHom
    have hψ := congrArg ψ hsq
    simp only [map_sub, map_pow, map_mul] at hψ
    have hClosedBallMembership : ψ (MvPolynomial.X 0) = X := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
    rw [hClosedBallMembership, hX1, one_pow] at hψ
    have hsfImpl : Squarefree (X ^ 6 - C (1 : AlgebraicNumbersImpl)) :=
      (separable_X_pow_sub_C (1 : AlgebraicNumbersImpl) (by norm_num) one_ne_zero).squarefree
    have hu : IsUnit (ψ c₁) := hsfImpl _ ⟨1, by rw [map_one, ← hψ, mul_one]⟩
    have hdegImpl := natDegree_eq_zero_of_isUnit (hψ ▸ hu.mul hu : IsUnit (X ^ 6 - (1 : AlgebraicNumbersImpl[X])))
    rw [← map_one C, natDegree_X_pow_sub_C] at hdegImpl
    exact absurd hdegImpl (by norm_num)
  ·
    intro h hΔ hΦ
    rw [subringEqMvPolynomial_9, rescaleIdentity] at hΦ
    have latticeInProof_18 : h ∣ MvPolynomial.X 0 ^ 10 := by
      have pointsInProof_13 : (-(6 * MvPolynomial.X 0 ^ 5) : subringInProof_4 ℚ) ^ 2 = MvPolynomial.C (36 : ℚ) * MvPolynomial.X 0 ^ 10 := by
        rw [map_ofNat]; ring
      rw [pointsInProof_13] at hΦ
      have hIsUnitIdentity_5 : IsUnit (MvPolynomial.C (36 : ℚ) : subringInProof_4 ℚ) :=
        IsUnit.of_mul_eq_one (MvPolynomial.C (1 / 36 : ℚ)) (by rw [← map_mul]; norm_num)
      exact (hIsUnitIdentity_5.dvd_mul_left).1 hΦ
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow MvPolynomial.X_prime 10).1 latticeInProof_18
    have listHeightLog : h ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.1 latticeInProof_18
      exact pow_ne_zero 10 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hdegImpl : h.totalDegree + (u : subringInProof_4 ℚ).totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain listHeightLog u.ne_zero, hu, pow_zero,
          MvPolynomial.totalDegree_one]
      omega
    · exfalso
      have hX : (MvPolynomial.X 0 : subringInProof_4 ℚ) ∣ finrankBound subringInProof_262 (derivative subringInProof_262) := by
        refine dvd_trans ?_ hΔ
        refine ⟨MvPolynomial.X 0 ^ (i - 1) * ((u⁻¹ : (subringInProof_4 ℚ)ˣ) : subringInProof_4 ℚ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hu, mul_assoc, Units.mul_inv, mul_one]
      have := map_dvd (MvPolynomial.eval ![(0 : ℚ), 1]) hX
      rw [mvPolynomialIdentity_689] at this
      simp at this

end Arithmetic.D
