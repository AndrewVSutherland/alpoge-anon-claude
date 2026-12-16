import P.AbcPolynomialMethod.FinalStage.LinearOrderArchPlaceData

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open Polynomial NumberField IsDedekindDomain NumberFieldAbc.FinalStage

namespace ArithmeticVariantsCondition_24

theorem valuationIdentityIdentity_14 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    valuationIdentity_9 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * valuationIdentity_9 t (v b) f := by
  simp only [valuationIdentity_9, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padicNormLeOne {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem mvPolynomialLeOne_20 {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : FinrankLinearIndependentCondition d s e x₀ v x V) (a : Fin s)
    (hC : IdealAbsNormCondition q x ((C * V) a)) :
    ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have mulLeAdd : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [mulLeAdd, valuationIdentityIdentity_14]
  by_cases h0 : MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f = 0
  · simp [valuationIdentity_9, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padicNormLeOne (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padicNormLeOne hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem mulEqAdd_21 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : SharpInequalityReduction.clsInProof_2 w q (y * z) = SharpInequalityReduction.clsInProof_2 w q y +
        SharpInequalityReduction.clsInProof_2 w q z := by
  unfold SharpInequalityReduction.clsInProof_2 SharpInequalityReduction.sInfMatrixGt
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem valueNeZero_150 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) :
    SharpInequalityReduction.sInfMatrixGt w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have hNeInProof : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log hNeInProof one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold SharpInequalityReduction.sInfMatrixGt
  omega

theorem powEqS {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) (s : ℕ) :
    SharpInequalityReduction.clsInProof_2 w q ((q : L) ^ s) = s := by
  have h : (SharpInequalityReduction.sInfMatrixGt w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (valueNeZero_150 hw)
  have hp : SharpInequalityReduction.sInfMatrixGt w ((q : L) ^ s) = s * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
    unfold SharpInequalityReduction.sInfMatrixGt
    rw [map_pow, WithZero.log_pow]
    ring
  unfold SharpInequalityReduction.clsInProof_2
  rw [hp]
  push_cast
  field_simp

end ArithmeticVariantsCondition_24

open ArithmeticVariantsCondition_24 in
theorem primePadicValNat : ArithmeticVariantsCondition_24 := by
  intro _ hMulEqOne_2 errInProof_14 hMem_2 F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw hM0Impl hC submoduleSpanInProof_52
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := matrixInProof_164 x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, lmulCharpoly_4, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (matrixInProof_164 x₀ ψ (C * v)).det ≠ 0 := by
    rw [hMulEqOne_2]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hM0Impl
  have hdetImpl : N.det = (q : L) ^ s * (matrixInProof_164 x₀ ψ (C * v)).det := by
    rw [hN, hMulEqOne_2, hMulEqOne_2, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ a' x₀) - K - 0 ≤
          SharpInequalityReduction.clsInProof_2 w q (N a a') := by
    intro a a' hNeInProof
    have equationInProof : FinalStage.valuationIdentity_5 x₀ ((C' * v) a) ≠ 0 := fun h0 => hNeInProof (by simp [hN, matrixInProof_164, h0])
    have mulLeAdd : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 (C' a)
    rw [← mulLeAdd] at hγ
    have hb := (errInProof_14 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ equationInProof
      (mvPolynomialLeOne_20 hG a (submoduleSpanInProof_52 a))).1
    simpa [hN, matrixInProof_164] using hb
  have hmainImpl := hMem_2 L w q s N
      (fun a' => SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [hdetImpl]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [hdetImpl, mulEqAdd_21 w q (pow_ne_zero _ hq) hD0, ArithmeticVariantsCondition_24.powEqS hw] at hmainImpl
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmainImpl
  linarith

end ExplicitBounds.NumberFieldAbc.SymbolBound
