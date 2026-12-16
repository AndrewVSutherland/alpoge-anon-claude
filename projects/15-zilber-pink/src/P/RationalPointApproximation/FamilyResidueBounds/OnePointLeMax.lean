module

public import P.RationalPointApproximation.TruncationBounds.ZModLeMatrix2
public import P.RationalPointApproximation.FamilyResidueBounds.MatrixBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem onePointLeMax {k : ℕ} (D : BinaryForms.Data A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (hOneLeExp : θ ≤ 1) (infinitePlaceInProof_41 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ imageInProof_22 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.reduceFiltration P T₀ ⊞₂ A.reduceFiltration P imageInProof_22 = 0)
    (hF : ∀ v, A.reduceFiltration P F₁ ⊞₂ A.reduceFiltration P (F₂ v) = A.reduceFiltration P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : IsIntegerStepWithin y R) (hx : ∀ v, IsIntegerStepWithin (x v) R) {δ : ℝ} (distInProof_13 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - D.saturatedFiltration.ringHomEqSupport)
    (h₂ : ∀ v, α₂ ≤ D.saturatedFiltration.matrixLimUnder (zMod_9 (u v)) (x v) R) (hb : -b ≤ ∑ w, conePairing (D.z w) imageInProof_22)
    (hr : radius (D.saturatedFiltration.fiber (0, 1)) ≤ r) (v : ZMod P) :
    ValuationLamCondition P D.saturatedFiltration v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with algebraMapIntermediateField_7
  have hScIdentity_5 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hValueNonneg_22 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) hScIdentity_5.le
  have hMulEqFieldSimp_2 : κ * lo = hi := by rw [algebraMapIntermediateField_7]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg distInProof_13
  have hr0 : 0 ≤ r := le_trans (RadialMetricAction.valueNonneg _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, ValuationLamCondition P D.saturatedFiltration w q ≤ κ * ValuationLamCondition P D.saturatedFiltration v' q + o' := by
    intro v'
    set p : AlgebraicClosureZMod P × AlgebraicClosureZMod P := (submatrixEqMul P v', 1) with optionEquivLeftInProof_9
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := resInProof_2 P D.saturatedFiltration p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hHn : radius H ≤ r := by
      have hPowEqMatrix := resIdentity_16 P D.saturatedFiltration hp hp'
      have h1 : radius H ^ 2 = radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
        rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, hH, hPowEqMatrix]
      have ha := RadialMetricAction.valueNonneg H
      have hb' := RadialMetricAction.valueNonneg (D.saturatedFiltration.fiber (0, 1))
      nlinarith
    have hI := matrixBound_48 P D.saturatedFiltration hy q hp
    have hIooIdentity := zModLeMatrix P D.saturatedFiltration (u v') (hx v') hq
    rw [hu v'] at hIooIdentity
    have hpos := matrixBound_26 P D hp imageInProof_22
    have hBoxEqBy := RadialMetricAction.matrixBound H (A.reduceFiltration P T₀) (A.reduceFiltration P imageInProof_22)
    rw [hT, RadialMetricAction.matrixEqZero] at hBoxEqBy
    have hMatrixBoundIdentity := RadialMetricAction.matrixBound H (A.reduceFiltration P F₁) (A.reduceFiltration P (F₂ v'))
    rw [hF v'] at hMatrixBoundIdentity
    have hy1 : |conePairing H (A.reduceFiltration P y) - conePairing H (A.reduceFiltration P (hi • F₁))| ≤ radius H * dist (A.reduceFiltration P y) (A.reduceFiltration P (hi • F₁)) :=
      RadialMetricAction.matrixLeDist_2 _ _ _
    have hx1 : |conePairing H (A.reduceFiltration P (x v')) - conePairing H (A.reduceFiltration P (lo • F₂ v'))| ≤
        radius H * dist (A.reduceFiltration P (x v')) (A.reduceFiltration P (lo • F₂ v')) := RadialMetricAction.matrixLeDist_2 _ _ _
    have hdy : dist (A.reduceFiltration P y) (A.reduceFiltration P (hi • F₁)) ≤ δ := le_trans (ArithmeticProofFramework.ResidueGeometry.distBound_3 P _ _) distInProof_13
    have hdx : dist (A.reduceFiltration P (x v')) (A.reduceFiltration P (lo • F₂ v')) ≤ δ := le_trans (ArithmeticProofFramework.ResidueGeometry.distBound_3 P _ _) (hxd v')
    rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.matrixIdentity_2] at hy1
    rw [ArithmeticGaussianGeometry.resIdentity] at hdy
    rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.matrixIdentity_2] at hx1
    rw [ArithmeticGaussianGeometry.resIdentity] at hdx
    have hny : radius H * dist (A.reduceFiltration P y) (hi • A.reduceFiltration P F₁) ≤ r * δ :=
      mul_le_mul hHn hdy dist_nonneg hr0
    have hnx : radius H * dist (A.reduceFiltration P (x v')) (lo • A.reduceFiltration P (F₂ v')) ≤ r * δ :=
      mul_le_mul hHn hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * conePairing H (A.reduceFiltration P (F₂ v')) ≥ α₂ - ValuationLamCondition P D.saturatedFiltration v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * conePairing H (A.reduceFiltration P (F₂ v')) ≥ κ * (α₂ - ValuationLamCondition P D.saturatedFiltration v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc hValueNonneg_22
      rw [← hMulEqFieldSimp_2]; nlinarith [this]
    have hbt : conePairing H (A.reduceFiltration P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * conePairing H (A.reduceFiltration P F₁) ≤ (hi : ℝ) * (b - conePairing H (A.reduceFiltration P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, hIooIdentity, hy2, hny, hc', ha]
  obtain ⟨sumLeIsNonarchimedean, -, hminImpl⟩ := Finset.exists_min_image Finset.univ (fun w => ValuationLamCondition P D.saturatedFiltration w q) Finset.univ_nonempty
  set m := ValuationLamCondition P D.saturatedFiltration sumLeIsNonarchimedean q with hm
  have hm0 : 0 ≤ m := valueNonneg_38 P D.saturatedFiltration sumLeIsNonarchimedean q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, ValuationLamCondition P D.saturatedFiltration w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => hminImpl w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have hvImpl : ValuationLamCondition P D.saturatedFiltration v q ≤ ∑ w, ValuationLamCondition P D.saturatedFiltration w q :=
    Finset.single_le_sum (fun w _ => valueNonneg_38 P D.saturatedFiltration w q) (Finset.mem_univ v)
  have hk := key sumLeIsNonarchimedean
  have realInProof_62 : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right infinitePlaceInProof_41 hm0
  set M := max o' 0 with hM
  have hPrimrecSuccIdentity_5 : o' ≤ M := le_max_left _ _
  have hM0Impl : 0 ≤ M := le_max_right _ _
  have evalAeval_8 : ((P : ℕ) : ℝ) * m * θ ≤ M := by nlinarith
  have hSubringGtMvPolynomial : ((P : ℕ) : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hFderivLeP_2 : ((P : ℕ) : ℝ) * (1 - θ) * m ≤ ((P : ℕ) : ℝ) * m := by
    nlinarith [mul_nonneg (mul_nonneg hP0 hθ.le) hm0]
  have : (1 + 1 / θ) * M = M / θ + M := by field_simp; ring
  rw [this]
  linarith

end ZeroFreeHalfPlane
