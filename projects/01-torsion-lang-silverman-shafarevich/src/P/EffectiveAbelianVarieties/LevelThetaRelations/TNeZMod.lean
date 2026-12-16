import P.EffectiveAbelianVarieties.LevelThetaRelations.IsPrimitiveRootMatrix
import P.EffectiveAbelianVarieties.LevelThetaRelations.VecMulNull
import P.EffectiveAbelianVarieties.LevelThetaRelations.MvPowerSeriesIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def rootIff (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : V (Fin g)) : ℂ :=
  ∑' l, ex (mvPolynomialPolynomial_4 a l ⬝ᵥ Ω *ᵥ mvPolynomialPolynomial_4 a l + 2 * (mvPolynomialPolynomial_4 a l ⬝ᵥ (z + ofRealIdentity a.2)))

private theorem rootIffIdentity_6 (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlInProof_28 M Ω z l = rootIff Ω z (nNeValuation M l) := by
  rw [inlInProof_28, inlInrTerm, rootIff, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  generalize nNeValuation M l = a
  have e : 2 * (mvPolynomialPolynomial_4 a v ⬝ᵥ ofRealIdentity a.2) = ofRealIdentity a.1 ⬝ᵥ ofRealIdentity a.2 + (fun i => 2 * (v i : ℂ) + a.1 i) ⬝ᵥ ofRealIdentity a.2 := by
    simp only [dotProduct, mvPolynomialPolynomial_4, ofRealIdentity, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [inlInr_13, ite_true, one_mul, term, ← addEqMul_2, dotProduct_add]
  congr 1
  linear_combination -e

private theorem rootIffIdentity_3 (z : Fin g → ℂ) (a : V (Fin g)) (m : (Fin g → ℤ) × (Fin g → ℤ)) :
    rootIff Ω z (a + weierstrassPIdentity m) = ex (2 * (ofRealIdentity a.1 ⬝ᵥ ofRealIdentity (weierstrassPIdentity m).2)) * rootIff Ω z a := by
  rw [rootIff, rootIff, ← tsum_mul_left]
  refine .trans ?_ ((Equiv.addRight m.1).tsum_eq _)
  refine tsum_congr fun v => ?_
  have e₁ : mvPolynomialPolynomial_4 (a + weierstrassPIdentity m) v = mvPolynomialPolynomial_4 a (v + m.1) := funext fun i => by simp [mvPolynomialPolynomial_4, weierstrassPIdentity]; ring
  have e₂ : mvPolynomialPolynomial_4 a (v + m.1) ⬝ᵥ ofRealIdentity (weierstrassPIdentity m).2 = ofRealIdentity a.1 ⬝ᵥ ofRealIdentity (weierstrassPIdentity m).2 + ((v + m.1) ⬝ᵥ m.2 : ℤ) := by
    simp only [dotProduct, mvPolynomialPolynomial_4, ofRealIdentity, weierstrassPIdentity, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e₁, Equiv.coe_addRight, ← mul_one (ex _ * _), ← mulEqOne_10 ((v + m.1) ⬝ᵥ m.2), ← addEqMul_2,
    ← addEqMul_2, Prod.snd_add, addIdentity_68]
  simp only [dotProduct_add, e₂]
  congr 1
  ring

private theorem rootIffIdentity_9 (h : Ω.IsSymm) (z : Fin g → ℂ) (a b : V (Fin g)) : rootIff Ω (z + mapsToIdentity Ω a) b =
    ex (-(ofRealIdentity a.1 ⬝ᵥ (Ω *ᵥ ofRealIdentity a.1 + 2 • (z + ofRealIdentity a.2)))) * ex (-(2 * (ofRealIdentity a.1 ⬝ᵥ ofRealIdentity b.2))) * rootIff Ω z (b + a) := by
  rw [rootIff, rootIff, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e₁ : mvPolynomialPolynomial_4 (b + a) v = mvPolynomialPolynomial_4 b v + ofRealIdentity a.1 := funext fun i => by simp [mvPolynomialPolynomial_4, ofRealIdentity]; ring
  rw [e₁, ← addEqMul_2, ← addEqMul_2, Prod.snd_add, addIdentity_68]
  simp only [mapsToIdentity, two_smul, mulVec_add, dotProduct_add, add_dotProduct, dotProductMulVecMulVecTransposeEq h (ofRealIdentity a.1) (mvPolynomialPolynomial_4 b v)]
  congr 1
  ring

private theorem powEqMul_4 (t : ℂ) (n : ℤ) : ex t ^ n = ex (n * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

private theorem addIdentity_317 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : nNeValuation M (l + m) = nNeValuation M l + nNeValuation M m := by
  ext i <;> simp [nNeValuation, weierstrassPIdentity, mul_add]

theorem addEqPow_17 (hM : M ≠ 0) (z : Fin g → ℂ) (l m : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlInProof_28 M Ω z (l + (M : ℤ) • m) = ex (2 / M ^ 2) ^ (M * (l.1 ⬝ᵥ m.2)) * inlInProof_28 M Ω z l := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : nNeValuation M (l + (M : ℤ) • m) = nNeValuation M l + weierstrassPIdentity m := by
    ext i <;> simp [nNeValuation, weierstrassPIdentity, mul_add, inv_mul_cancel_left₀ h]
  rw [rootIffIdentity_6, rootIffIdentity_6, e, rootIffIdentity_3, powEqMul_4]
  congr 2
  simp only [dotProduct, ofRealIdentity, nNeValuation, weierstrassPIdentity, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem mulIdentity_778 (hk : k ≠ 0) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlInProof_28 (M * k) Ω z ((k : ℤ) • l) = inlInProof_28 M Ω z l := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have e : nNeValuation (M * k) ((k : ℤ) • l) = nNeValuation M l := by
    ext i <;> simp [nNeValuation, weierstrassPIdentity, mul_comm _ (M : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  rw [rootIffIdentity_6, rootIffIdentity_6, e]

theorem addEqPow_19 (h : subringMvPolynomial Ω) (z : Fin g → ℂ) (a l : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlInProof_28 M Ω (z + mapsToIdentity Ω (nNeValuation M a)) l =
      ex (-(ofRealIdentity (nNeValuation M a).1 ⬝ᵥ (Ω *ᵥ ofRealIdentity (nNeValuation M a).1 + 2 • (z + ofRealIdentity (nNeValuation M a).2)))) *
        ex (2 / M ^ 2) ^ (-(a.1 ⬝ᵥ l.2)) * inlInProof_28 M Ω z (l + a) := by
  rw [rootIffIdentity_6, rootIffIdentity_6, addIdentity_317, rootIffIdentity_9 h.1, powEqMul_4]
  congr 3
  simp only [dotProduct, ofRealIdentity, nNeValuation, weierstrassPIdentity, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem divEqInvMulInlEq (h : subringMvPolynomial Ω) (z : Fin g → ℂ) : inlInProof_22 M 1 Ω z = expInProof_2 M Ω z := by
  funext c
  have e : nNeValuation M (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((1 * c.2 j : ℕ) : ℤ)) = mvPolynomialEqAeval c := by
    ext i <;> simp [nNeValuation, weierstrassPIdentity, mvPolynomialEqAeval, div_eq_inv_mul]
  rw [inlInProof_22, inlInProof_28, e]
  exact (congrFun (inrIdentity_4 (P := (Ω, z)) h c) (.inl (.inl true))).symm

theorem dvdInProof (hM : M ≠ 0) {n' : ℕ} (h : n ≡ n' [MOD M ^ 2]) :
    inlInProof_22 (g := g) M n = inlInProof_22 M n' := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  funext Ω z c
  have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
      (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n' * c.2 j : ℕ) : ℤ)) +
        (M : ℤ) • (0, (M : ℤ) • fun j => t * (c.2 j : ℕ)) := by
    ext i
    · simp
    · push_cast at ht
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      linear_combination ((c.2 i : ℕ) : ℤ) * ht
  rw [inlInProof_22, inlInProof_22, e, addEqPow_17 hM, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq,
    _root_.zpow_mul, ← Nat.cast_pow (α := ℤ), (isPrimitiveRoot_4 hM).zpow_eq_one, _root_.one_zpow, one_mul]

private theorem toNatEqPow_2 {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN),
    _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]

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

private theorem residualByPow_2 (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M}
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

theorem tNeZMod (hM : M ≠ 0) (h₄ : 4 ∣ M) (hn : n.Coprime M) :
    ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ), (∀ c, ε c ^ M = 1) ∧
      (∀ χ, PhaseCondition χ → PhaseCondition (σ ∘ χ)) ∧ (∀ c, mvPowerSeries_10 M (ex (2 / M ^ 2) ^ n) c =
        MvPowerSeries.C (ε c) * mvPowerSeries_10 M (ex (2 / M ^ 2)) (σ c)) ∧
      ∀ Ω z c, subringMvPolynomial Ω → inlInProof_22 M n Ω z c = ε c * expInProof_2 M Ω z (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hζ := isPrimitiveRoot_4 hM
  have hη := hζ.pow_of_coprime n (hn.pow_right 2)
  have hodd : Odd n := Nat.coprime_two_right.1 (hn.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (injectiveResidualByPow hM hn)),
    fun c => ex (2 / M ^ 2) ^ (M * ∑ i, c.1 i * (n * c.2 i / M)), fun c => ?_,
    fun χ h => residualByPow_2 hM hodd h, fun c => ?_, fun Ω z c h => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, mvPowerSeries_10, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 hvImpl).2.1)
    generalize ex (2 / M ^ 2) = ζ at *
    rw [← Nat.cast_pow, toNatEqPow_2 hN hη, toNatEqPow_2 hN hζ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ h0]
    have e : (n : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (n * c.2 i / M) : ℕ) +
        ∑ i, v i * ((residualByPow hM n c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (n * c.2 i / M : ℕ) := by
      simp only [residualByPowEqMul, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (n * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]
  · have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
        (fun j => (((residualByPow hM n c).1 j : ℕ) : ℤ), fun j => ((1 * (residualByPow hM n c).2 j : ℕ) : ℤ)) +
          (M : ℤ) • (0, fun j => ((n * c.2 j / M : ℕ) : ℤ)) := by
      ext i
      · simp [residualByPow]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, residualByPowEqMul,
          Nat.cast_mul, sub_add_cancel]
    rw [← divEqInvMulInlEq h, inlInProof_22, inlInProof_22, e, addEqPow_17 hM]
    refine congrArg₂ _ (.trans ?_ (zpow_natCast _ _)) rfl
    simp only [Nat.cast_mul, Nat.cast_sum]
    rfl

end ExplicitAbelianVarieties
