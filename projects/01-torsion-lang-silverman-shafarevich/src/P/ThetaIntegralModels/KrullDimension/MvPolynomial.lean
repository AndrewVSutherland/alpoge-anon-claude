module
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition
public import P.ThetaIntegralModels.ThetaConstants.PermMax
public import P.ThetaIntegralModels.ThetaConstants.ValueNeZero
public import P.ThetaNullHeights.SymmetricForms.WNeRange

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def mvPolynomialInProof_1009 {M : ℕ} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (r : ℕ) (a : CharZeroDerivationRankGermData g M) :
    MvPolynomial (CharZeroDerivationRankGermData g M) ℚ :=
  (∏ s, MvPolynomial.X (σ s)) * MvPolynomial.X a ^ r

theorem mvPolynomialIsHomogeneous_56 {M : ℕ} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (r : ℕ)
    (a : CharZeroDerivationRankGermData g M) : (mvPolynomialInProof_1009 σ r a).IsHomogeneous (4 ^ g + r) := by
  have hprodImpl : (∏ s, (MvPolynomial.X (σ s) : MvPolynomial (CharZeroDerivationRankGermData g M) ℚ)).IsHomogeneous
      (∑ _s : CharZeroDerivationRankGermData g 2, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => MvPolynomial.isHomogeneous_X ℚ (σ s)
  have hpowImpl := (MvPolynomial.isHomogeneous_X ℚ a).pow r
  rw [Finset.sum_const, Finset.card_univ, cardEqPow_2, smul_eq_mul, mul_one] at hprodImpl
  rw [one_mul] at hpowImpl
  exact hprodImpl.mul hpowImpl

theorem mvPolynomialEqProd_6 {M : ℕ} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (r : ℕ)
    (a : CharZeroDerivationRankGermData g M) (f : CharZeroDerivationRankGermData g M → ℂ) :
    MvPolynomial.aeval f (mvPolynomialInProof_1009 σ r a) = (∏ s, f (σ s)) * f a ^ r := by
  simp [mvPolynomialInProof_1009, map_prod]

theorem existsKeyMatrix {M T r : ℕ} (hi : MvPolynomialIsHomogeneousCondition_69 g M) (hM : 0 < M) (h4 : 4 ∣ M) (hT : 0 < T)
    (hr : 4 ^ g + r = arithmeticAbelianHeights_2 g * T) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_36 σ →
        ‖expInProof_27 M τ σ‖ * ‖expInProof M τ‖ ^ r ≤ C * ‖genFinsuppMembership M τ‖ ^ T) :
    ∃ C' : ℕ → ℝ, FinrankSizeCondition g M ((r : ℝ) / T) C' := by
  classical
  have key : ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ∃ matrixSuccEq : ℝ, 0 ≤ matrixSuccEq ∧ (ArithmeticAbelianHeightsCondition_36 σ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ)
        (x : CharZeroDerivationRankGermData g M → L) (w : Frame g M → L) (s t : ℂ), s ≠ 0 → t ≠ 0 → w ≠ 0 →
        (∀ a, s * φ (x a) = MvPolynomial.aeval (expInProof M τ) (mvPolynomialInProof_1009 σ r a)) →
        (fun k => t * φ (w k)) = genFinsuppMembership M τ →
        Height.logHeight x ≤ T * Height.logHeight w + matrixSuccEq * Module.finrank ℚ L) := by
    intro σ
    by_cases hσ : ArithmeticAbelianHeightsCondition_36 σ
    · have hb : ∀ a : CharZeroDerivationRankGermData g M, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ),
          (∀ j, (Q j).IsHomogeneous (j * T)) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
            MvPolynomial.aeval (expInProof M τ) (mvPolynomialInProof_1009 σ r a) ^ m + ∑ j ∈ Finset.range m,
              MvPolynomial.aeval (genFinsuppMembership M τ) (Q (m - j)) *
                MvPolynomial.aeval (expInProof M τ) (mvPolynomialInProof_1009 σ r a) ^ j = 0 := by
        intro a
        refine hi T (mvPolynomialInProof_1009 σ r a) (hr ▸ mvPolynomialIsHomogeneous_56 σ r a) ⟨C, fun τ hτ => ?_⟩
        rw [mvPolynomialEqProd_6, norm_mul, norm_pow]
        refine le_trans ?_ (hC τ hτ σ hσ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) r)
          (norm_nonneg _)
      choose m Q hQ heq using hb
      obtain ⟨C₀, hC₀, hAlgebraMapIdentity_193⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.wNeRange T m Q hQ
      refine ⟨C₀, hC₀, fun _ τ hτ L _ _ φ x w s t hs ht hw hx hW => hAlgebraMapIdentity_193 L φ x w s t hs ht hw fun a => ?_⟩
      rw [hx a, hW]
      exact heq a τ hτ
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose matrixSuccEq keyInProof_12 hSubmatrixIdentity using key
  refine ⟨fun d => (∑ σ, matrixSuccEq σ) * d / T, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨σ, hσ, hχ⟩ := valueNeZero_158 hM h4 hτ
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨κ', hκ'⟩ := hw
  have hθ : ∀ c, expInProof M τ c = κ * i (algebraMap L L' (y c)) := fun c => by
    rw [hκ]; rfl
  have hχ' : ∀ s, expInProof M τ (σ s) ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mp hχ s (Finset.mem_univ s)
  have hInfinitePlaceNonneg : κ ≠ 0 := by
    have h := hχ' default
    rw [hθ] at h
    exact left_ne_zero_of_mul h
  have hAlgebraMapNeMapZero_2 : ∀ s, algebraMap L L' (y (σ s)) ≠ 0 := fun s h => hχ' s (by rw [hθ, h, map_zero, mul_zero])
  have hθ₀ : expInProof M τ ≠ 0 := fun h => hχ' default (by rw [h]; rfl)
  have hpos : 0 < ‖expInProof_27 M τ σ‖ * ‖expInProof M τ‖ ^ r :=
    mul_pos (norm_pos_iff.mpr hχ) (pow_pos (norm_pos_iff.mpr hθ₀) r)
  have monicInProof_36 : genFinsuppMembership M τ ≠ 0 := by
    intro h
    have hb := hC τ hτ σ hσ
    rw [h, norm_zero, zero_pow hT.ne', mul_zero] at hb
    linarith
  have hHr : κ' ≠ 0 := by
    rintro rfl
    exact monicInProof_36 (by rw [hκ', zero_smul])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    apply monicInProof_36
    rw [hκ']
    ext k
    simp
  set χ : L' := ∏ s, algebraMap L L' (y (σ s)) with linearMapCharpoly
  have hχ₀ : χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hAlgebraMapNeMapZero_2 s
  have hAlgebraMapIdentity_193 := hSubmatrixIdentity σ hσ τ hτ L' i (χ • (algebraMap L L' ∘ y) ^ r) w (κ ^ (4 ^ g + r)) κ'
    (pow_ne_zero _ hInfinitePlaceNonneg) hHr hw₀ (fun a => ?_) (by rw [hκ']; rfl)
  · rw [Height.logHeight_smul_eq_logHeight _ hχ₀, Height.logHeight_pow, Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank] at hAlgebraMapIdentity_193
    have hfr : Module.finrank ℚ L * Module.finrank L L' = Module.finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
    have hn : 0 < Module.finrank L L' := by
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h, mul_zero] at hfr
      exact (Module.finrank_pos (R := ℚ) (M := L')).ne' hfr.symm
    have hFrMembership : (Module.finrank ℚ L' : ℝ) = Module.finrank ℚ L * Module.finrank L L' := by
      rw [← hfr]; push_cast; ring
    rw [hFrMembership] at hAlgebraMapIdentity_193
    have hle : matrixSuccEq σ ≤ ∑ σ, matrixSuccEq σ := Finset.single_le_sum (fun σ _ => keyInProof_12 σ) (Finset.mem_univ σ)
    have hnR : (0 : ℝ) < Module.finrank L L' := by exact_mod_cast hn
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hle' : matrixSuccEq σ * (Module.finrank ℚ L * Module.finrank L L') ≤
        (∑ σ, matrixSuccEq σ) * (Module.finrank ℚ L * Module.finrank L L') :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have hmainImpl : (r : ℝ) * (Module.finrank L L' * Height.logHeight y) ≤
        T * Height.logHeight w + (∑ σ, matrixSuccEq σ) * (Module.finrank ℚ L * Module.finrank L L') := by linarith
    unfold logHeightFinrank_3
    rw [div_mul_eq_mul_div, div_add_div _ _ hnR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
    nlinarith
  · rw [mvPolynomialEqProd_6]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, cardEqPow_2,
      Pi.smul_apply, Pi.pow_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_prod, linearMapCharpoly]
    ring

theorem hTdefUnfold (hr : MatrixSiegelCondition_108) (hi : ArithmeticAbelianHeightsCondition_147) : ArithmeticAbelianHeightsCondition_67 := by
  intro g _ ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈ε⁻¹⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = 4 ^ g * N := ⟨_, rfl⟩
  have hk : 1 ≤ arithmeticAbelianHeights_2 g := by unfold arithmeticAbelianHeights_2; omega
  have hNpos : 0 < N := by omega
  have hT : 0 < T := by rw [hTdef]; positivity
  have hPowEqLeTrans_23 : 4 ^ g ≤ arithmeticAbelianHeights_2 g * T := by
    rw [hTdef]
    calc 4 ^ g ≤ 4 ^ g * N := Nat.le_mul_of_pos_right _ hNpos
      _ ≤ arithmeticAbelianHeights_2 g * (4 ^ g * N) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, 4 ^ g + r = arithmeticAbelianHeights_2 g * T := ⟨_, Nat.add_sub_of_le hPowEqLeTrans_23⟩
  obtain ⟨M₀, hOneBound_23⟩ := normBoundInProof_78 hr g T r hr'
  obtain ⟨M₁, hM₁⟩ := hi g
  refine ⟨4 * (M₀ + M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  have hle : M₀ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  have hle₁ : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨C, hC⟩ := hOneBound_23 M hM hle h4
  obtain ⟨C', hC'⟩ := existsKeyMatrix (hM₁ M hM hle₁ h4) hM h4 hT hr' hC
  refine ⟨C', fun τ hτ L L' _ _ _ _ _ i y w hy hw => le_trans ?_ (hC' τ hτ L L' i y w hy hw)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Height.logHeight_nonneg y)
  have hrR : (r : ℝ) = arithmeticAbelianHeights_2 g * T - 4 ^ g := by
    have : ((4 ^ g + r : ℕ) : ℝ) = ((arithmeticAbelianHeights_2 g * T : ℕ) : ℝ) := by rw [hr']
    push_cast at this
    linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hceil : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have realInProof_33 : (N : ℝ) = ⌈ε⁻¹⌉₊ + 1 := by rw [hN]; push_cast; ring
  have hMulEqMulLeMulOfNonnegRight_3 : 1 ≤ ε * N := by
    rw [realInProof_33]
    have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have hHTdefIdentity : (T : ℝ) = 4 ^ g * N := by rw [hTdef]; push_cast; ring
  rw [hrR, le_div_iff₀ hTR, hHTdefIdentity]
  have hAckIdentity_2 : (0 : ℝ) < 4 ^ g := by positivity
  nlinarith

end Arithmetic.AbelianHeights
