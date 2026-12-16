module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt
public import P.EllipticGaloisImages.QExpansionPrinciple.PeriodPairDistinct
import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationLeOne
import P.EllipticGaloisImages.QExpansionPrinciple.ModularForm

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma zModMulVec_6 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma primeEqNullCondition (c : ℕ) : ∃ (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    l.Prime ∧ A.det = l ∧ NullCondition A (upperHalfPlane c) (upperHalfPlane c) := by
  by_cases hc : c = 0
  · refine ⟨3, !![1, -1; 1, 2], Nat.prime_three, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [upperHalfPlane, hc, ↓reduceIte, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp <;> nlinarith [h3]
  · refine ⟨2, !![1, -1; 1, 1], Nat.prime_two, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    simp only [upperHalfPlane, hc, ↓reduceIte, UpperHalfPlane.coe_I, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp

private lemma isIntegralInProof_90 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ subringInProof_6 p) : IsIntegral ℤ y := by
  have hle : subringInProof_6 p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold subringInProof_6
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have hpowImpl : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [hpowImpl]
  exact hle hy

private lemma valuationEqOne_146 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

theorem valuationEqOne_60 (hT : KroneckerSymmetricSeparationData) {M : Type} [Field M]
    [NumberField M] (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (c : ℕ)
    (g : SL(2, ℤ)) (Ξ : (Fin 2 → ZMod p) → M)
    (powerSeriesCoeff_13 : ∀ v, v ≠ 0 → ιM (Ξ v) = corollariesInProof_2 (corollariesInProof_7 c) p *
      periodPair_2 (corollariesInProof_7 c) p v (g • upperHalfPlane c))
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U : SL(2, ℤ), U • (g • upperHalfPlane c) = g • upperHalfPlane c →
      b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := corollariesInProof_7 c with hk
  set τ := upperHalfPlane c with hτ
  have hpre : ∀ v : Fin 2 → ZMod p, ∃ v', (g.1.map ((↑) : ℤ → ZMod p)).mulVec v' = v := fun v =>
    ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec v, by rw [← zModMulVec_6, mul_inv_cancel]; simp⟩
  obtain ⟨a', rfl⟩ := hpre a
  obtain ⟨b', rfl⟩ := hpre b
  have ha' : a' ≠ 0 := fun h => ha (by rw [h, Matrix.mulVec_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [h, Matrix.mulVec_zero])
  have hab' : ∀ U ∈ corollariesInProof_17 c, b' ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a' := by
    intro U hU hbUImpl
    have hfix : (g * U * g⁻¹) • (g • τ) = g • τ := by
      rw [mul_smul, mul_smul, inv_smul_smul, (iffReduceIteModularGroup c U).2 hU]
    apply hab _ hfix
    rw [hbUImpl]
    simp only [← zModMulVec_6, inv_mul_cancel_right]
  obtain ⟨hNeInProof, m, hm⟩ :=
    periodPairDistinct modularFormInProof_3 ha' hb' hab'
  have hZModIdentity_49 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a')) =
      corollariesInProof_2 k p * periodPair_2 k p a' τ := by
    rw [powerSeriesCoeff_13 _ ha, hT.symmetricInProof]
  have hZModIdentity_52 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b')) =
      corollariesInProof_2 k p * periodPair_2 k p b' τ := by
    rw [powerSeriesCoeff_13 _ hb, hT.symmetricInProof]
  obtain ⟨l, A, hl, hA, hArithmeticActionMemA⟩ := primeEqNullCondition c
  have hCoeffIdentity_27 : IsIntegral ℤ (modularFormDiscriminant (g • τ)) := by
    rw [(hT.prodEqCard.2 τ (g • τ)).2 ⟨g, rfl⟩ |>.symm]
    exact isIntegralInProof_23 hT hl hA hArithmeticActionMemA
  have hint : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := by
    intro v hvImpl
    have hC : IsIntegral ℤ (ιM.toIntAlgHom (Ξ v)) := by
      rw [RingHom.toIntAlgHom_apply, powerSeriesCoeff_13 v hvImpl]
      exact isIntegralPeriodPair hT k p hCoeffIdentity_27 hvImpl
    exact w'.valuation_le_one (K := M)
      (⟨Ξ v, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
  have hValuationEqHw : w'.valuation M ((6 * p : ℕ) : M) = 1 := valuationEqOne_146 hw' dvd_rfl
  have hSubtypeIdentity_2 : w'.valuation M (corollariesInProof_2 k p : M) = 1 := by
    rw [corollariesInProof_2, Nat.cast_pow, map_pow, show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul,
      map_mul, valuationEqOne_146 hw' (Dvd.dvd.mul_right (by norm_num) p), hValuationEqHw,
      one_mul, one_pow]
  set d : M := Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b') -
    Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a') with hd
  have hμ0 : ((corollariesInProof_2 k p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by positivity))
  have hPolynomialGtAlgebraMap : periodPair_2 k p b' τ - periodPair_2 k p a' τ ≠ 0 := sub_ne_zero.2 hNeInProof
  have hAevalIdentity_80 : ιM d = corollariesInProof_2 k p * (periodPair_2 k p b' τ - periodPair_2 k p a' τ) := by
    rw [hd, map_sub, hZModIdentity_49, hZModIdentity_52]
    ring
  have hd0Impl : d ≠ 0 := fun h => by
    have h' := hAevalIdentity_80
    rw [h, map_zero] at h'
    exact mul_ne_zero hμ0 hPolynomialGtAlgebraMap h'.symm
  set y : M := (corollariesInProof_2 k p : M) * ((6 * p : ℕ) : M) ^ m / d with hy
  have hReduceIteIdentity : ιM y = (6 * p : ℂ) ^ m / (periodPair_2 k p b' τ - periodPair_2 k p a' τ) := by
    rw [hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, hAevalIdentity_80]
    push_cast
    field_simp
  have hIsIntegralIdentity_2 : IsIntegral ℤ (ιM y) := by
    have : Algebra.IsIntegral ℤ (subringInProof_6 p) := ⟨fun z =>
      (isIntegral_algHom_iff (subringInProof_6 p).subtype.toIntAlgHom Subtype.val_injective).1
        (isIntegralInProof_90 z.2)⟩
    rw [hReduceIteIdentity]
    exact isIntegral_trans _ hm
  have hy1 : w'.valuation M y ≤ 1 :=
    w'.valuation_le_one (K := M) (⟨y, (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 hIsIntegralIdentity_2⟩ : 𝓞 M)
  have hdy : d * y = (corollariesInProof_2 k p : M) * ((6 * p : ℕ) : M) ^ m := by
    rw [hy, mul_div_cancel₀ _ hd0Impl]
  have hgeImpl : 1 ≤ w'.valuation M d := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) hdy
    rw [map_mul, map_mul, map_pow, hSubtypeIdentity_2, hValuationEqHw, one_pow, one_mul] at h
    exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
  have hle : w'.valuation M d ≤ 1 :=
    ((w'.valuation M).map_sub _ _).trans (max_le (hint _ hb) (hint _ ha))
  rw [Valuation.map_sub_swap]
  exact le_antisymm hle hgeImpl

end Corollaries
