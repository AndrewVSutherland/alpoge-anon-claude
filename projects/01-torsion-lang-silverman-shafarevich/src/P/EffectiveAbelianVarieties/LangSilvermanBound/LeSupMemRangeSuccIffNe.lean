import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas
import P.EffectiveAbelianVarieties.RiemannForms.DegGood
import P.EffectiveAbelianVarieties.ComputableUniformBounds.NumberFieldDimCondition6Mono

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Arithmetic.AbelianHeights NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem expEqIntermediateField {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : toLexInProof (Fin g) M) :
    expInProof M Ω b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * intermediateFieldInProof_3 M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : ofRealIdentity (mvPolynomialEqAeval b).1 = x := funext fun i => by simp [hx, ofRealIdentity, mvPolynomialEqAeval]
  have h₂ : ofRealIdentity (mvPolynomialEqAeval b).2 = y := funext fun i => by simp [hy, ofRealIdentity, mvPolynomialEqAeval]
  have h₃ : ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = ex (x ⬝ᵥ y) := by
    rw [ex, ex, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum, Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [intermediateFieldInProof_3, intermediateFieldInProof, aevalIdentity_4, mapsToIdentity, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by rw [hx, hz]; rfl, ← hy, ← hz, ex, ex, ex,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem logHeightIdentity_24 {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem MatrixRootIntermediateFieldData.logHeightIdentity_4 (z : MatrixRootIntermediateFieldData g M L) (hM : M ≠ 0) :
    ∃ y, ArithmeticAbelianHeightsCondition z.i (expInProof M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.addSubgroupInProof_4
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, logHeightIdentity_24 (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [expEqIntermediateField z.pNeEval.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, ex, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem numberFieldLeLog (h : MatrixSiegelCondition_4) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.logHeightIdentity_4 (by omega)
  exact e ▸ (hC _ _ z.pNeEval L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem existsOnePosLogHeightNonneg (h : MatrixSiegelCondition_4) : ∃ M C, ComputableCondition_2 M C := by
  choose M hM h8Impl C hC using fun g => numberFieldLeLog h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, h8Impl g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y, mul_nonneg (C g (finrank ℚ L)).cast_nonneg (logNonneg L),
    g.cast_nonneg (α := ℝ)]

theorem leSupMemRangeSuccIffNe (h : MatrixSiegelCondition_4) :
    DimCondition_3 ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, NumberFieldDimCondition_3 g M d k D A := by
  obtain ⟨M, C, h⟩ := existsOnePosLogHeightNonneg h
  obtain ⟨D, -, p⟩ := computableCondition_3
  exact ⟨leSupMemRangeSuccIff computableCondition h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk => ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end ExplicitAbelianVarieties
