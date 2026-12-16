module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ImageSubset
public import P.BinaryFormInterpolation.WeightedFiberHeight.AlgebraMapGe
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.Move
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.DetIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem algebraMapGe_7 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.HeightAlgebraMapCondition algebraMapInProof := by
  obtain ⟨c₀, hc₀⟩ := OneLeIsGaloisTheory.heightBound_11 h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun algebraMapInProof hAlgebraMapLeT => ?_⟩
  have base : ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k), E.subalgebraMvPolynomial (0, 1) → h.heightImpl (E.ringHomBound (0, 1)) ≤
      ∑ v, h.heightImpl (E.z v) + max c₀ 0 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * (E.sumR + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.sumR + 1)) := Real.log_nonneg (by nlinarith [E.sumR.cast_nonneg (α := ℝ)])
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.sumR : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hCardLeR : (0 : ℝ) ≤ E.sumR := E.sumR.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs => ⟨OneLeIsGaloisTheory.imageSubset h E hs, ?_⟩, fun p hp hoff => ⟨OneLeIsGaloisTheory.imageSubset h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with gcdInProof_6
    have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have hNumberFieldEqBy : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have hNormLeX : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) = ((E.existsIsUnitFactorial v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.existsIsUnitFactorial v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := hNumberFieldEqBy 0 j
      have g2 := hNumberFieldEqBy 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have n2Impl := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.existsIsUnitFactorial v i 0 : 𝓞 L) : L)
      have prodEqMul := NumberField.house_nonneg ((E.existsIsUnitFactorial v i 1 : 𝓞 L) : L)
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 n2Impl (by linarith)]
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have hLtCeilIdentity : 0 < H' := Nat.lt_ceil.mpr (by push_cast; positivity)
    have hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (hNormLeX v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have hoff' : E.subalgebraMvPolynomial (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hs
    have key := base (OneLeIsGaloisTheory.move h E γ hγ H' hLtCeilIdentity hb) (OneLeIsGaloisTheory.imageIdentity_2 E γ hγ H' hLtCeilIdentity hb hoff')
    rw [OneLeIsGaloisTheory.moveIdentity_16 E γ hγ H' hLtCeilIdentity hb hoff', hcol, OneLeIsGaloisTheory.moveIdentity_15, OneLeIsGaloisTheory.moveIdentity_17,
      OneLeIsGaloisTheory.moveIdentity_9] at key
    have differentiableOnEqExp := OneLeIsGaloisTheory.logBound_182 (H' := (H' : ℝ)) (b := (E.sumR : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity); linarith)
      (by exact_mod_cast hLtCeilIdentity)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.sumR : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg hc0 hsq)
    have t2 : 3 * max c₀ 0 * (E.sumR : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.sumR : ℝ) + 1)) ≤
        algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.sumR : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAlgebraMapLeT hsq) hl
    nlinarith
  ·
    obtain ⟨hDetIdentity_34, h01Impl, h11Impl, hdetImpl, hbdImpl⟩ := OneLeIsGaloisTheory.detIdentity_16 hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have hb0Impl : p.2 = 0 := by omega
      rw [ha, hb0Impl] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := hDetIdentity_34.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix hDetIdentity_34 from rfl, ← RingHom.map_det, hdetImpl, map_one]
    have hNumberFieldEqBy : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := hbdImpl i j
      have e : ((γ i j : 𝓞 L) : L) = ((hDetIdentity_34 i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have hNormLeX : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) = ((E.existsIsUnitFactorial v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.existsIsUnitFactorial v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := hNumberFieldEqBy 0 j
      have g2 := hNumberFieldEqBy 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have n2Impl := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.existsIsUnitFactorial v i 0 : 𝓞 L) : L)
      have hM0Impl : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 n2Impl (by linarith)]
    set H' : ℕ := 2 * E.H * (M + 1)
    have hLtCeilIdentity : 1 ≤ H' := by
      have := E.one_le
      simp only [H']; nlinarith
    have hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (hNormLeX v i j).trans (by simp [H'])
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      simp [γ, h01Impl, h11Impl]
    have hoff' : E.subalgebraMvPolynomial (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
    have key := base (OneLeIsGaloisTheory.move h E γ hγ H' hLtCeilIdentity hb) (OneLeIsGaloisTheory.imageIdentity_2 E γ hγ H' hLtCeilIdentity hb hoff')
    rw [OneLeIsGaloisTheory.moveIdentity_16 E γ hγ H' hLtCeilIdentity hb hoff', hcol, OneLeIsGaloisTheory.moveIdentity_15, OneLeIsGaloisTheory.moveIdentity_17,
      OneLeIsGaloisTheory.moveIdentity_9] at key
    have realInProof_76 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have differentiableOnEqExp := OneLeIsGaloisTheory.logBound_151 (b := (E.sumR : ℝ) + 1) hH realInProof_76 (by linarith)
    have hFinrankIdentity : ArithmeticProofFramework.ht p = Real.log M := by simp [ArithmeticProofFramework.ht, M]
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.sumR : ℝ) + 1)) + Real.log M :=
      add_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg realInProof_76)
    have t1 := mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAlgebraMapLeT hsq) hl
    rw [hFinrankIdentity]
    nlinarith

theorem algebraMapGe : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.SubSupportMonomialCondition_2 algebraMapInProof :=
  OneLeIsGaloisTheory.algebraMapGe h

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
