import P.EffectiveAbelianVarieties.HermiteReduction.IsCompactDomainCondition
import P.EffectiveAbelianVarieties.ThetaNullHeights.NormExpOfRealMulIDetMulColumn

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

variable {g M : ℕ}

theorem mvPowerSeriesIdentity_14 {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (ζ : K) (b : CharZeroDerivationRankGermData g M) :
    MvPowerSeries.map f (mvPowerSeries_10 M ζ b) = mvPowerSeries_10 M (f ζ) b := by
  ext d
  rw [MvPowerSeries.coeff_map]
  simp only [MvPowerSeries.coeff_apply, mvPowerSeries_10, map_sum, map_pow]

theorem isPrimitiveRoot_4 (hM : M ≠ 0) : IsPrimitiveRoot (ex (2 / M ^ 2)) (M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM) using 1
  rw [ex]
  push_cast
  ring_nf

private theorem toNatEqPow_2 {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN), zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

private def residualByPow (hM : M ≠ 0) (k : ℕ) (c : CharZeroDerivationRankGermData g M) : CharZeroDerivationRankGermData g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem injectiveResidualByPow (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (residualByPow (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem residualByPowEqMul (hM : M ≠ 0) (k : ℕ) (c : CharZeroDerivationRankGermData g M) (i : Fin g) :
    (((residualByPow hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem PhaseCondition.residualByPow (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M}
    (h : PhaseCondition χ) : PhaseCondition (residualByPow hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := iffSubZero.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (residualByPowEqMul hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem mvPowerSeriesIdentity_23 (hM : M ≠ 0) (h₄ : 4 ∣ M) {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (M ^ 2))
    (hη : IsPrimitiveRoot η (M ^ 2)) : ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ε c ^ M = 1) ∧ (∀ χ, PhaseCondition χ → PhaseCondition (σ ∘ χ)) ∧
        ∀ c, mvPowerSeries_10 M η c = MvPowerSeries.C (ε c) * mvPowerSeries_10 M ζ (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have := NeZero.mk hN
  obtain ⟨k, -, hk, rfl⟩ := hζ.isPrimitiveRoot_iff.1 hη
  have hKLtM : k.Coprime M := (Nat.coprime_pow_right_iff two_pos _ _).1 hk
  have hodd : Odd k := Nat.coprime_two_right.1 (hKLtM.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (injectiveResidualByPow hM hKLtM)),
    fun c => ζ ^ (M * ∑ i, c.1 i * (k * c.2 i / M)), fun c => ?_, fun χ h => h.residualByPow hM hodd, fun c => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, mvPowerSeries_10, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 hvImpl).2.1)
    rw [← Nat.cast_pow, toNatEqPow_2 hN hη, toNatEqPow_2 hN hζ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ h0]
    have e : (k : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (k * c.2 i / M) : ℕ) +
        ∑ i, v i * ((residualByPow hM k c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (k * c.2 i / M : ℕ) := by
      simp only [residualByPowEqMul, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (k * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

end ExplicitAbelianVarieties
