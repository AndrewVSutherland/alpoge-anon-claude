import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.WittRootLifting.MulDistinct
import P.AbcPolynomialMethod.Specialization.LogPosDivNonneg
import P.AbcPolynomialMethod.PowerBasisCoordinates.MNeArithmetic

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic NumberField Module
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem subLePrimitiveElementConstant (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      varLocalHeight y ≤ Arithmetic.intLogHeight m + (2 * (d : ℝ) * (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) + d) * logDiscr
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := AbcToolkit.AlgOfSizeQuotOfSizeCondition.existsPolynomial F d hd
  have hD : 1 ≤ logDiscr F := AbcToolkit.AlgOfSizeQuotOfSizeCondition.oneBound_5
  have hK : varLocalHeight θ ≤ (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F := hT.lBound_3
  have hΔ : Arithmetic.intLogHeight Δ ≤ (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F := hT.hArithmeticBound
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.mulEqSupport x, e2, hy]
    ring
  have hValueNonneg_26 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := AbsNormFinrankPosTheory.arithmeticBound_3 y _ hValueNonneg_26
  rw [hd, AbsNormFinrankPosTheory.arithmeticEqLog] at h1
  have htermImpl : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic.intLogHeight Δ + Arithmetic.intLogHeight m + d * varLocalHeight θ := by
    intro a _
    have r1 := AbcToolkit.AlgOfSizeQuotOfSizeCondition.addBound_42 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : Arithmetic.intLogHeight (co x a % (Δ * m)) ≤ Arithmetic.intLogHeight (Δ * m) := by
      apply AbcToolkit.AlgOfSizeQuotOfSizeCondition.unfoldLogLeLogLe
      have hn := Int.emod_nonneg (co x a) hMulNeMulNeZero_2
      have hl := Int.emod_lt (co x a) hMulNeMulNeZero_2
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := AbcToolkit.AlgOfSizeQuotOfSizeCondition.arithmeticBound Δ m
    have zMod_4 := AbsNormFinrankPosTheory.powLeMul θ a
    have hboundaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_7 θ)
    linarith
  have hB : 0 ≤ Arithmetic.intLogHeight Δ + Arithmetic.intLogHeight m + d * varLocalHeight θ := by
    have := AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_15 Δ; have := AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_7 θ)
    linarith
  have h2 := AbcToolkit.AlgOfSizeQuotOfSizeCondition.sumLeLog Finset.univ _ hB htermImpl
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Impl : ((d : ℝ) - 1) * Arithmetic.intLogHeight Δ ≤ d * Arithmetic.intLogHeight Δ := by nlinarith [AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_15 Δ]
  have hFinrankLeFactorial : (d : ℝ) * Arithmetic.intLogHeight Δ ≤ d * ((DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrankIdentity_4 : (d : ℝ) * varLocalHeight θ ≤ d * ((DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDBound : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem primitiveElementConstantLePow (d : ℕ) :
    2 * (d : ℝ) * (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [DiscrNeZeroZsmulEqMulTheory.explicitBounds_13]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem subLeLogDiscr (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ Arithmetic.intLogHeight m + 81 * ((d : ℝ) + 1) ^ 4 * logDiscr F := by
  obtain ⟨y, hy, hle⟩ := subLePrimitiveElementConstant d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ logDiscr F := zero_le_one.trans (AbcToolkit.AlgOfSizeQuotOfSizeCondition.oneBound_5 (F := F))
  gcongr
  exact primitiveElementConstantLePow d

private theorem powBoundInProof_159 (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem powBoundInProof_96 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, hcastInProof⟩, hitImpl⟩ := h
  have hidImpl : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := hcastInProof x
  have hexpImpl : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexpImpl
    _ ≤ G b := hcastInProof b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hidImpl 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hitImpl b

theorem HeightResidueShortCoversData.hstepPowBound : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.CardNumberFieldCondition := by
  intro a G G' hstepImpl ζ φ _ _ d A g C hg hExpSymNonneg
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (powBoundInProof_159 g).trans (powBoundInProof_96 hstepImpl g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have hMulBound_24 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hMulEqMulNonneg : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg hMulBound_24 2, pow_nonneg hMulBound_24 3, pow_nonneg hMulBound_24 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans hMulEqMulNonneg
  refine EffectiveFormSteps.mulDistinct_2 AbcToolkit.AlgOfSizeQuotOfSizeCondition.finrankOneLeCast
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.logPosDivNonneg d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) +
        1) ^ 4)
    (subLeLogDiscr d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (hExpSymNonneg.trans hMulEqMulNonneg) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have torsionPoints : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end ExplicitBounds.NumberFieldAbc.GrowthSteps
