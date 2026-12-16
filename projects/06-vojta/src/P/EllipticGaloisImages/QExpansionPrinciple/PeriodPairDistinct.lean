module
public import P.EllipticGaloisImages.QExpansionPrinciple.Corollaries
public import P.EllipticGaloisImages.TorsionQExpansions.ExistsIsIntegral
import P.EllipticGaloisImages.TorsionQExpansions.Corollaries
import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero
import P.EllipticGaloisImages.TorsionQExpansions.NegNegNe
import P.EllipticGaloisImages.QExpansionPrinciple.UpperHalfPlaneIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix ModularGroup
open scoped MatrixGroups

section Helpers

private lemma zModEqMul_8 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zModNeZero_7 (p : ℕ) (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only [mulVec_zero] at h'
  rwa [mulVec_mulVec, ← zModEqMul_8, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at h'

private lemma zModMulVec_9 (p : ℕ) (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    ((-g).1.map ((↑) : ℤ → ZMod p)).mulVec a = -((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mulVec]

private lemma zModEqA_5 (p : ℕ) (a : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a = a := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

private lemma zModEqPow_16 {p c : ℕ} [Fact p.Prime] {U : SL(2, ℤ)} (hU : U ∈ corollariesInProof_17 c)
    (a : Fin 2 → ZMod p) :
    periodPairWeierstrassP p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane c) =
      corollariesInProof_15 U (upperHalfPlane c) ^ 2 * periodPairWeierstrassP p a (upperHalfPlane c) := by
  have h := zModEqPow p U a (upperHalfPlane c)
  rwa [(iffReduceIteModularGroup c U).2 hU] at h

private lemma zModMulVec_8 (hQ1Impl : IdealHasSumCondition_2) {p c : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ corollariesInProof_17 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a)
    (hj : modularFormDiscriminant (upperHalfPlane c) ∈ subringInProof_6 p) {U : SL(2, ℤ)}
    (hU : U ∈ corollariesInProof_17 c) (hU' : -U ∈ corollariesInProof_17 c) :
    periodPairWeierstrassP p b (upperHalfPlane c) ≠
        periodPairWeierstrassP p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane c) ∧
      ∃ m : ℕ, IsIntegral (subringInProof_6 p) ((p : ℂ) ^ m /
        periodPair_9 p b ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane c)) := by
  have h₀ := zModNeZero_7 p U ha
  have h₁ := hab U hU
  have h₂ : b ≠ -((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
    rw [← zModMulVec_9]
    exact hab _ hU'
  exact ⟨negNegNe p _ _ hb h₀ h₁ h₂ _,
    existsIsIntegral_2 hQ1Impl hb h₀ h₁ h₂ hj⟩

private lemma periodPairNeZero_7 {p : ℕ} {a b : Fin 2 → ZMod p} {τ : ℍ}
    (h : periodPairWeierstrassP p b τ ≠ periodPairWeierstrassP p a τ) : periodPair_9 p b a τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h)) (pow_ne_zero _ (periodPairNeZero τ))

private lemma uNeIsIntegral {p : ℕ} [Fact p.Prime] {u v K W : ℂ} (c : ℕ)
    (hK : (6 : ℂ) ^ 48 = K * c) (hD : (u - v) ^ 12 = K * W) (hK0 : K ≠ 0) (hPolynomialGtAlgebraMap : W ≠ 0) {m : ℕ}
    (hW : IsIntegral (subringInProof_6 p) ((p : ℂ) ^ m / W)) :
    u ≠ v ∧ ∃ n : ℕ, IsIntegral (subringInProof_6 p) ((6 * p : ℂ) ^ n / (u - v)) := by
  have hKW : K * W ≠ 0 := mul_ne_zero hK0 hPolynomialGtAlgebraMap
  have hD0 : u - v ≠ 0 := fun h => hKW (by rw [← hD, h, zero_pow (by norm_num)])
  refine ⟨sub_ne_zero.1 hD0, m + 4, ?_⟩
  have hc : IsIntegral (subringInProof_6 p)
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) := by
    exact isIntegral_natCast (R := subringInProof_6 p) (B := ℂ) _
  refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
  have e : ((6 * p : ℂ) ^ (m + 4) / (u - v)) ^ 12 =
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) * ((p : ℂ) ^ m / W) := by
    rw [div_pow, hD, mul_div_assoc', div_eq_div_iff hKW hPolynomialGtAlgebraMap]
    push_cast
    linear_combination ((6 : ℂ) ^ (12 * m) * (p : ℂ) ^ (12 * m + 48) * W) * hK
  rw [e]
  exact hc.mul hW

end Helpers

private lemma periodPairDistinct_2 (hQ1Impl : IdealHasSumCondition_2) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ corollariesInProof_17 0, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    periodPair_2 2 p b (upperHalfPlane 0) ≠ periodPair_2 2 p a (upperHalfPlane 0) ∧
      ∃ m : ℕ, IsIntegral (subringInProof_6 p) ((6 * p : ℂ) ^ m /
        (periodPair_2 2 p b (upperHalfPlane 0) - periodPair_2 2 p a (upperHalfPlane 0))) := by
  have hj : modularFormDiscriminant (upperHalfPlane 0) ∈ subringInProof_6 p := by
    rw [upperHalfPlaneIdentity_2, upperHalfPlaneEqZero]
    exact zero_mem _
  have h1 : (1 : SL(2, ℤ)) ∈ corollariesInProof_17 0 := oneMembership 0
  have hm1 : (-1 : SL(2, ℤ)) ∈ corollariesInProof_17 0 := by simp [corollariesInProof_17]
  have hR : S * T ∈ corollariesInProof_17 0 := by simp [corollariesInProof_17]
  have hR' : -(S * T) ∈ corollariesInProof_17 0 := by simp [corollariesInProof_17]
  have hQ : T⁻¹ * S ∈ corollariesInProof_17 0 := by simp [corollariesInProof_17]
  have hQ' : -(T⁻¹ * S) ∈ corollariesInProof_17 0 := by simp [corollariesInProof_17]
  obtain ⟨ω, hScIdentity_10⟩ : ∃ ω : ℂ, (upperHalfPlane 0 : ℂ) = ω := ⟨_, rfl⟩
  have hω : ω ^ 2 = -ω - 1 := by
    rw [← hScIdentity_10, upperHalfPlaneIdentity_2]
    exact UpperHalfPlane.ρ_sq
  have hfR : corollariesInProof_15 (S * T) (upperHalfPlane 0) = ω + 1 := by
    simp [corollariesInProof_15, ModularGroup.coe_S, ModularGroup.coe_T, hScIdentity_10]
  have hfQImpl : corollariesInProof_15 (T⁻¹ * S) (upperHalfPlane 0) = ω := by
    simp [corollariesInProof_15, ModularGroup.coe_S, hScIdentity_10]
  have h4 : ω ^ 4 = ω := by linear_combination (ω * (ω - 1)) * hω
  have hOneDistinct_2 : ω - 1 ≠ 0 := by
    intro h
    have himImpl := (upperHalfPlane 0).im_pos
    rw [← UpperHalfPlane.coe_im, hScIdentity_10, sub_eq_zero.1 h] at himImpl
    simp at himImpl
  have hc4Impl : periodPair_6 (upperHalfPlane 0) = 0 := by
    have h := (periodPairIdentity_2 (T⁻¹ * S) (upperHalfPlane 0)).1
    rw [(iffReduceIteModularGroup 0 _).2 hQ, hfQImpl] at h
    have h' : (ω - 1) * periodPair_6 (upperHalfPlane 0) = 0 := by
      linear_combination (-1 : ℂ) * h - periodPair_6 (upperHalfPlane 0) * h4
    exact (mul_eq_zero.1 h').resolve_left hOneDistinct_2
  have hC : periodPair_8 (upperHalfPlane 0) ^ 2 = -(1728 * periodPair_5 (upperHalfPlane 0)) := by
    simp only [periodPair_5, hc4Impl]
    ring
  have hΔ := periodPairNeZero (upperHalfPlane 0)
  have hx1 := zModEqPow_16 (p := p) hR a
  rw [hfR, show (ω + 1) ^ 2 = ω by linear_combination hω] at hx1
  have hx2 := zModEqPow_16 (p := p) hQ a
  rw [hfQImpl] at hx2
  obtain ⟨hne1, n1, hn1⟩ := zModMulVec_8 hQ1Impl ha hb hab hj h1 hm1
  obtain ⟨hne2, n2Impl, hn2⟩ := zModMulVec_8 hQ1Impl ha hb hab hj hR hR'
  obtain ⟨hCoeffNeOneNeZero, toNNRealSubmodule, hn3⟩ := zModMulVec_8 hQ1Impl ha hb hab hj hQ hQ'
  rw [zModEqA_5] at hne1 hn1
  have hW : IsIntegral (subringInProof_6 p) ((p : ℂ) ^ (n1 + n2Impl + toNNRealSubmodule) /
      (periodPair_9 p b a (upperHalfPlane 0) *
        periodPair_9 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane 0) *
        periodPair_9 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane 0))) := by
    rw [pow_add, pow_add, mul_div_mul_comm, mul_div_mul_comm]
    exact (hn1.mul hn2).mul hn3
  have hPolynomialGtAlgebraMap := mul_ne_zero (mul_ne_zero (periodPairNeZero_7 hne1)
    (periodPairNeZero_7 hne2)) (periodPairNeZero_7 hCoeffNeOneNeZero)
  have hD : (periodPair_2 2 p b (upperHalfPlane 0) - periodPair_2 2 p a (upperHalfPlane 0)) ^ 12 =
      (1728 : ℂ) ^ 6 * (periodPair_9 p b a (upperHalfPlane 0) *
        periodPair_9 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane 0) *
        periodPair_9 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane 0)) := by
    simp only [periodPair_2, periodPair_9, hx1, hx2]
    generalize periodPairWeierstrassP p a (upperHalfPlane 0) = X
    generalize periodPairWeierstrassP p b (upperHalfPlane 0) = Y
    generalize periodPair_8 (upperHalfPlane 0) = C at hC ⊢
    generalize periodPair_5 (upperHalfPlane 0) = Δ at hC hΔ ⊢
    have hfac : (Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X) = Y ^ 3 - X ^ 3 := by
      linear_combination (-X * Y ^ 2 + ω * X ^ 2 * Y - (ω - 1) * X ^ 3) * hω
    rw [show C * Y ^ 3 / Δ - C * X ^ 3 / Δ =
      C * ((Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X)) / Δ by rw [hfac]; ring]
    rw [div_pow, mul_pow, show C ^ 12 = (C ^ 2) ^ 6 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact uNeIsIntegral (2 ^ 12 * 3 ^ 30) (by norm_num) hD (by norm_num) hPolynomialGtAlgebraMap hW

private lemma periodPairDistinct_3 (hQ1Impl : IdealHasSumCondition_2) {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : c ≠ 0)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ corollariesInProof_17 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    periodPair_2 1 p b (upperHalfPlane c) ≠ periodPair_2 1 p a (upperHalfPlane c) ∧
      ∃ m : ℕ, IsIntegral (subringInProof_6 p) ((6 * p : ℂ) ^ m /
        (periodPair_2 1 p b (upperHalfPlane c) - periodPair_2 1 p a (upperHalfPlane c))) := by
  have hptImpl : upperHalfPlane c = UpperHalfPlane.I := by simp [upperHalfPlane, hc]
  have hj : modularFormDiscriminant (upperHalfPlane c) ∈ subringInProof_6 p := by
    rw [hptImpl, upperHalfPlaneIdentity]
    exact_mod_cast natCast_mem (subringInProof_6 p) 1728
  have h1 : (1 : SL(2, ℤ)) ∈ corollariesInProof_17 c := oneMembership c
  have hm1 : (-1 : SL(2, ℤ)) ∈ corollariesInProof_17 c := by simp [corollariesInProof_17, hc]
  have hS : S ∈ corollariesInProof_17 c := by simp [corollariesInProof_17, hc]
  have hS' : -S ∈ corollariesInProof_17 c := by simp [corollariesInProof_17, hc]
  have hfSImpl : corollariesInProof_15 S (upperHalfPlane c) = Complex.I := by
    simp [corollariesInProof_15, ModularGroup.coe_S, hptImpl]
  have hPowIdentity_63 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have hc6Impl : periodPair_8 (upperHalfPlane c) = 0 := by
    have h := (periodPairIdentity_2 S (upperHalfPlane c)).2.1
    rw [(iffReduceIteModularGroup c _).2 hS, hfSImpl, hPowIdentity_63] at h
    linear_combination h / 2
  have hC : periodPair_6 (upperHalfPlane c) ^ 3 = 1728 * periodPair_5 (upperHalfPlane c) := by
    simp only [periodPair_5, hc6Impl]
    ring
  have hΔ := periodPairNeZero (upperHalfPlane c)
  have hx1 := zModEqPow_16 (p := p) hS a
  rw [hfSImpl, Complex.I_sq] at hx1
  obtain ⟨hne1, n1, hn1⟩ := zModMulVec_8 hQ1Impl ha hb hab hj h1 hm1
  obtain ⟨hne2, n2Impl, hn2⟩ := zModMulVec_8 hQ1Impl ha hb hab hj hS hS'
  rw [zModEqA_5] at hne1 hn1
  have hW : IsIntegral (subringInProof_6 p) ((p : ℂ) ^ (n1 + n2Impl) /
      (periodPair_9 p b a (upperHalfPlane c) *
        periodPair_9 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane c))) := by
    rw [pow_add, mul_div_mul_comm]
    exact hn1.mul hn2
  have hPolynomialGtAlgebraMap := mul_ne_zero (periodPairNeZero_7 hne1) (periodPairNeZero_7 hne2)
  have hD : (periodPair_2 1 p b (upperHalfPlane c) - periodPair_2 1 p a (upperHalfPlane c)) ^ 12 =
      (1728 : ℂ) ^ 8 * (periodPair_9 p b a (upperHalfPlane c) *
        periodPair_9 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (upperHalfPlane c)) := by
    simp only [periodPair_2, periodPair_9, hx1]
    generalize periodPairWeierstrassP p a (upperHalfPlane c) = X
    generalize periodPairWeierstrassP p b (upperHalfPlane c) = Y
    generalize periodPair_6 (upperHalfPlane c) = C at hC ⊢
    generalize periodPair_5 (upperHalfPlane c) = Δ at hC hΔ ⊢
    rw [show C ^ 2 * Y ^ 2 / Δ - C ^ 2 * X ^ 2 / Δ =
      C ^ 2 * ((Y - X) * (Y - -1 * X)) / Δ by ring]
    rw [div_pow, mul_pow, show (C ^ 2) ^ 12 = (C ^ 3) ^ 8 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact uNeIsIntegral (3 ^ 24) (by norm_num) hD (by norm_num) hPolynomialGtAlgebraMap hW

theorem periodPairDistinct (hQ1Impl : IdealHasSumCondition_2) {p : ℕ}
    [Fact p.Prime] {c : ℕ} {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ corollariesInProof_17 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    periodPair_2 (corollariesInProof_7 c) p b (upperHalfPlane c) ≠ periodPair_2 (corollariesInProof_7 c) p a (upperHalfPlane c) ∧
      ∃ m : ℕ, IsIntegral (subringInProof_6 p) ((6 * p : ℂ) ^ m /
        (periodPair_2 (corollariesInProof_7 c) p b (upperHalfPlane c) -
          periodPair_2 (corollariesInProof_7 c) p a (upperHalfPlane c))) := by
  by_cases hc : c = 0
  · subst hc
    rw [show corollariesInProof_7 0 = 2 from rfl]
    exact periodPairDistinct_2 hQ1Impl ha hb hab
  · rw [show corollariesInProof_7 c = 1 by simp [corollariesInProof_7, hc]]
    exact periodPairDistinct_3 hQ1Impl hc ha hb hab

end Corollaries
