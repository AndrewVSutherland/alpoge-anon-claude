import P.ExplicitAbelianVarieties.Polarizations.MatrixSiegelCondition
import P.ExplicitAbelianVarieties.Polarizations.ComputableFactorial
import P.ExplicitAbelianVarieties.Polarizations.DegLin

section

open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open IsWeightedHomogeneousLogHeightTheory QExpansionSystems

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem factorialDivisibility_2 (e : ℕ → ℕ) (g : ℕ) : factorialInProof_6 g ∣ evalIdentityFixCut e g :=
  dvd_mul_left _ _

theorem mulNeZeroTwoNeZeroGt (h : MvPolynomialCardCondition_3 e C) :
    ComputableCondition_2 (evalIdentityFixCut e) fun g => boundSizeFactorial e C g (evalIdentityFixCut e g) := fun g =>
  have z : evalIdentityFixCut e g ≠ 0 :=
    mul_ne_zero (factorialNeZero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((factorialDivisibility_5 g).mul_right _).mul_right _,
    evenIffTwoDvdFactorialMatrix h z (dvd_mul_right _ _)⟩

theorem computableInProof_8 (he : Computable e) : Computable (evalIdentityFixCut e) := by
  have h : Computable fun g => denseInProof_4 g 2 := computableInProof_3.comp .id (.const 2)
  have h' : Computable factorialInProof_6 := by
    unfold factorialInProof_6
    exact IntEquivNatListReverseTheory.computableGtMul (.const 2) (IntEquivNatListReverseTheory.computableGtFactorial_3
      (IntEquivNatListReverseTheory.computableGtMul (by fun_prop) h))
  unfold evalIdentityFixCut
  exact IntEquivNatListReverseTheory.computableGtMul (computableFactorial_2 he) h'

theorem computableGt_27 (he : Computable e) (hC : Computable₂ C) {M : ℕ →
    ℕ} (hM : Computable M) :
    Computable₂ fun g => boundSizeFactorial e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => boundSize e x.1 := (computableBoundSize he).comp .fst
  have h₂ : Computable fun g => systemInProof_2 (factorialInProof_20 g (M g) (4 * (g + 1).factorial)) :=
    computableInProof.comp (computableGtFactorial_5 .id hM (by fun_prop))
  exact IntEquivNatListReverseTheory.computableGtAdd (IntEquivNatListReverseTheory.computableGtMul
    (IntEquivNatListReverseTheory.computableGtMul h₁ (IntEquivNatListReverseTheory.computableGtAdd (h₂.comp .fst)
    (.const 1))) .snd)
    (IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14
      (IntEquivNatListReverseTheory.computableGtRange_4 h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem expEqIntermediateField {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : FactorialCarrier (Fin g) M) :
    expInProof M Ω b = expInProof_3 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * intermediateFieldInProof_3 M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : explicitBounds_5 (explicitBounds_4 b).1 = x :=
    funext fun i => by simp [hx, explicitBounds_5, explicitBounds_4]
  have h₂ : explicitBounds_5 (explicitBounds_4 b).2 = y :=
    funext fun i => by simp [hy, explicitBounds_5, explicitBounds_4]
  have h₃ : expInProof_3 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = expInProof_3 (x ⬝ᵥ y) := by
    rw [expInProof_3, expInProof_3, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum,
      Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [intermediateFieldInProof_3, expInProof_6, expInProof_21, explicitBounds_3, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by
    rw [hx, hz]; rfl, ← hy, ← hz, expInProof_3, expInProof_3, expInProof_3,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem logHeightIdentity_24 {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1)
    (k : ι → ℕ)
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
  rw [map_pow, hζ, map_one, expInProof_3, ← exp_nat_mul]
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
  nlinarith [hC g L z, logHeight_nonneg z.y,
    mul_nonneg (C g (finrank ℚ L)).cast_nonneg (logNonneg L),
    g.cast_nonneg (α := ℝ)]

theorem leSupMemRangeSuccIffNe (h : MatrixSiegelCondition_4) :
    DimCondition_3 ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, NumberFieldDimCondition_3 g M d k D A := by
  obtain ⟨M, C, h⟩ := existsOnePosLogHeightNonneg h
  obtain ⟨D, -, p⟩ := computableCondition_3
  exact ⟨leSupMemRangeSuccIff computableCondition h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk =>
    ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end ExplicitAbelianVarieties

end
