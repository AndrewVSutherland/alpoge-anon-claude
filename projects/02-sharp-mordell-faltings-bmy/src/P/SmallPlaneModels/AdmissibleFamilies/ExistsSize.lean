module
public import P.SmallPlaneModels.SectionLatticeNorms.LogEqSubmodule
public import P.SmallPlaneModels.SectionLatticeNorms.SizeLePow
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.SubmoduleReductionDataMono

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement
open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {i b g d : ℕ} {X : BaseRedAlgebraMapOnFunData g d}

theorem BaseRedAlgebraMapOnFunData.GeneratesIntermediateFieldCondition.existsSize (hG : ValuationCondition G) (hg : g ≤ G^[i] b) (hd : d ≤ G^[i] b) {B : ℝ}
    (hB : 0 ≤ B) (h : X.GeneratesIntermediateFieldCondition B) : ∃ e, X.SubmoduleReductionData ((G^[i + 20] b : ℕ) * (B + X.size)) e := by
  obtain ⟨Λ, Λ', N, N', n', f, lam, f', mvPolynomialInProof_1020, hf, hf', hloc, hΛ, hN, hmul, hlam, expInProof_154⟩ := h
  have finiteIndexInProof_17 := hfIndex hB hf hf' hΛ hN hmul hlam expInProof_154
  obtain ⟨N₀, hN₀, hIndex_3, hidx⟩ := hf.index
  obtain ⟨P, hP, hspanImpl, hValueEqBy⟩ := logEqSubmodule_2 hG X.finrank_eq hd hf.mem hN₀ hidx
  set L : ℕ := G^[i + 10] b with hL
  set T : ℕ := G^[i + 15] b with hT
  have hm : 8 * g - 8 ≤ L := hG.up (mulLePow_19 hG hg) (by omega)
  have hn : 7 * (g - 1) ≤ L :=
    hG.up (hG.mulLeMax (hG.subalgebraBound (i := i) (by norm_num)) (hG.up (hG.coordLeWithZero hg) (by omega))) (by omega)
  have h9Impl : 9 ≤ L := hG.up (hG.subalgebraBound (i := i) (by norm_num)) (by omega)
  have hC : T * (8 * L) ≤ G^[i + 20] b :=
    hG.up (hG.mulLeMax (le_refl T) (hG.up (hG.mulLeMax (hG.subalgebraBound (i := i + 8) (by norm_num)) (le_refl L))
      (by omega))) (by omega)
  have hCr : (T : ℝ) * (8 * L) ≤ (G^[i + 20] b : ℕ) := by exact_mod_cast hC
  have hMLeR_2 : ((8 * g - 8 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
  have hSize_5 : (9 : ℝ) ≤ L := by exact_mod_cast h9Impl
  have hsize : 1 ≤ X.size := oneBound_74 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := logBound_100 _
  have differentiableOnEqExp : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact hIndex_3
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hL0Impl : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set B₁ := (2 * m + 8) * B + L * (B + X.size)
  have hAddEqLeAddOfNonnegRight : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have hSize : ∀ j a, ht (P j a) ≤ B₁ := fun j a =>
    (hP j a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) hL0Impl])
  have he := AbelianVarietyCondition.sizeLePow_5 (i := i + 10) hG (finiteIndexInProof_17.mono hAddEqLeAddOfNonnegRight) hm hn (by positivity) hSize
  refine ⟨fun j => ∑ a, P j a • f a, ⟨⟨hValueEqBy.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ 8 * L * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg hL0Impl hB, mul_nonneg hL0Impl (by linarith : (0 : ℝ) ≤ X.size)]
    have hT0Impl : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    show (T : ℝ) * (B₁ + 1) ≤ _
    calc (T : ℝ) * (B₁ + 1) ≤ T * (8 * L * (B + X.size)) := mul_le_mul_of_nonneg_left h1 hT0Impl
      _ = T * (8 * L) * (B + X.size) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCr (by linarith)
  · obtain ⟨hle, hLogGt⟩ := hloc l hl
    exact submoduleEqA hspanImpl hle (fun c hc h hh => (X.place l hl).smulMemMem hc hh) hLogGt

theorem SizeCondition_3.existsSize (hG : ValuationCondition G) (h : SizeCondition_3 G) (hg₂ : 2 ≤ g) (hg : g ≤ G^[i] b)
    (hd : d ≤ G^[i] b) (hX : X.AsIdealCondition_2 (laInProof g)) (he : ∃ J e, X.SubmoduleReductionData J e) :
    ∃ e, X.SubmoduleReductionData ((G^[i + 30] b : ℕ) * X.size) e := by
  obtain ⟨J, e, hMvPolynomialEqCoeff⟩ := he
  set C₀ : ℕ := G^[i + 20] b with hC₀
  set b' : ℕ := G^[i + 23] b with hb'
  have hLogBoundIdentity_6 : 1 ≤ C₀ := hG.up (hG.logBound_2 (i := i)) (by omega)
  have hm : 4 * C₀ ≤ b' := hG.up (hG.mulLeMax (hG.subalgebraBound (i := i + 19) (by norm_num)) (hG.up le_rfl (by omega)))
    (by omega)
  have intermediateFieldAdjoin_53 : G b' = G^[i + 24] b := (Function.iterate_succ_apply' G (i + 23) b).symm
  have hPowEqLeRfl_4 : 4 * C₀ ≤ G^[i + 24] b := hm.trans (hG.powLeSize (by omega) le_rfl)
  have hgb : g ≤ b' := hG.up hg (by omega)
  have hdb : d ≤ b' := hG.up hd (by omega)
  have hsize : 1 ≤ X.size := oneBound_74 _
  have hLtOfLtOfLeIdentity : (1 : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast (hG.up (hG.logBound_2 (i := i)) (by omega) :
    1 ≤ G^[i + 24] b)
  have hFieldTermLeMul : ((4 * C₀ : ℕ) : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast hPowEqLeRfl_4
  have hSize_4 : (1 : ℝ) ≤ C₀ := by exact_mod_cast hLogBoundIdentity_6
  obtain ⟨J', hJ', e', heImpl⟩ := existsKeyInr (P := fun J => ∃ e, X.SubmoduleReductionData J e)
    (B := (G^[i + 24] b : ℕ) * X.size) (by positivity) ⟨J, e, hMvPolynomialEqCoeff⟩ fun J ⟨e, he⟩ hJImpl => by
      have hJb : (G b' : ℝ) * X.size ≤ J := by rw [intermediateFieldAdjoin_53]; exact hJImpl
      have hbal_2 := h g d (4 * C₀) b' hg₂ (by omega) hgb hdb hm X hX J e he hJb
      have h4 : (4 * C₀ : ℝ) * X.size ≤ J := by
        push_cast at hFieldTermLeMul
        nlinarith
      have hJ0Impl : 0 ≤ J := le_trans (by positivity) h4
      obtain ⟨e', heImpl⟩ := BaseRedAlgebraMapOnFunData.GeneratesIntermediateFieldCondition.existsSize hG hg hd (by positivity) hbal_2
      refine ⟨e', heImpl.mono ?_⟩
      have hq : (C₀ : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ)) = J / 4 := by
        push_cast
        field_simp
      calc ((G^[i + 20] b : ℕ) : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ) + X.size)
          = J / 4 + C₀ * X.size := by rw [← hC₀, mul_add, hq]
        _ ≤ J / 2 := by linarith
  refine ⟨e', heImpl.mono (hJ'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  exact_mod_cast hG.powLeSize (by omega) le_rfl

end Arithmetic.CurveReduction
