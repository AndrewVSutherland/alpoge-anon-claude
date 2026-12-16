module
public import P.SmallPlaneModels.SectionLatticeNorms.SizeSizeZero
public import P.SmallPlaneModels.SectionLatticeNorms.LogPos2

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement
open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {i b : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ}

theorem matrixEqSize (hG : ValuationCondition G) {ι : Type} [Finite ι] {m : ℕ} {A : Matrix ι (Fin m) F}
    (hm : m ≤ G^[i] b) (hA : LinearIndependent F A.col) (hsize : ∀ e a, (sizeMax F J).size (A e a) ≤ G^[i] b) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
      ∀ a c, (sizeMax F J).size (M a c) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := injectiveNeZero A hA
  set B := A.submatrix I id
  have hdetImpl : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  have hcard : Nat.card (Fin m) ≤ G^[i] b := hG.cardLePow_4 hm
  have hB : ∀ k l, (sizeMax F J).size (B k l) ≤ G^[i] b := fun k l => hsize _ _
  refine ⟨I, B⁻¹, B.nonsing_inv_mul hdetImpl, fun a c => ?_⟩
  have hM : B⁻¹ a c = B.adjugate a c / B.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hM]
  refine (sizeMaxBound _ _).trans (hG.up (hG.add_memInProof ?_ ?_) (show i + 3 + 1 ≤ i + 5 by omega))
  · exact (sizeMax F J).sizeLePow_16 hG hcard hB a c
  · exact (sizeMax F J).valuationBound_19 hG hcard hB

theorem logPos_29 (hG : ValuationCondition G) {α : Type} [Finite α] (y : α → F) (hd : finrank ℚ F ≤ G^[i] b)
    (hα : Nat.card α ≤ G^[i] b) (hy : ∀ a, (sizeMax F J).size (y a) ≤ G^[i] b) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ (G^[i + 5] b : ℕ) * max 1 J ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) a, l.valuation F (N * y a) ≤ 1) ∧
      ∀ (v : InfinitePlace F) a, v (y a) ≤ N := by
  classical
  let := Fintype.ofFinite α
  have hs : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  have hH : (0 : ℝ) ≤ (G^[i] b : ℕ) * max 1 J := by positivity
  obtain ⟨N, hN, differentiableOnEqExp, hvalImpl, hinf⟩ :=
    logPos_21 y hH fun a => sizeMaxIffMax.mp (hy a)
  refine ⟨N, hN, differentiableOnEqExp.trans ?_, hvalImpl, hinf⟩
  have hc : Fintype.card α + 1 ≤ G^[i + 1] b := hG.succLeCastSucc (by rwa [← Nat.card_eq_fintype_card])
  have h1 : finrank ℚ F * (Fintype.card α + 1) ≤ G^[i + 2] b := hG.mulLeMax (hG.up hd (by omega)) hc
  have h2 : finrank ℚ F * (Fintype.card α + 1) * G^[i] b ≤ G^[i + 3] b :=
    hG.mulLeMax h1 (hG.up le_rfl (by omega))
  have hK : ((finrank ℚ F * (Fintype.card α + 1) * G^[i] b + 1 : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by
    exact_mod_cast hG.up (hG.succLeCastSucc h2) (by omega)
  push_cast at hK
  calc _ ≤ ((finrank ℚ F : ℝ) * (Fintype.card α + 1) * (G^[i] b : ℕ) + 1) * max 1 J := by nlinarith
    _ ≤ (G^[i + 5] b : ℕ) * max 1 J := mul_le_mul_of_nonneg_right hK (by linarith)

end Arithmetic.CurveReduction
