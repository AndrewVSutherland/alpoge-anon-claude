module
public import P.RationalPointApproximation.TruncationBounds.MatrixBound2
public import P.RationalPointApproximation.TruncationBounds.ToFLeMatrix2
public import P.RationalPointApproximation.TruncationBounds.MatrixBound
import P.GaloisReductionEstimates.FiltrationReduction.DistBound
import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)


theorem onePointBound_2 {k : ℕ} (D : BinaryForms.Data M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v => ι (u v)) {T₀ imageInProof_22 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.resInProof T₀ ⊞₂ Z.resInProof imageInProof_22 = 0) (hF : ∀ v, Z.resInProof F₁ ⊞₂ Z.resInProof (F₂ v) = Z.resInProof T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : IsIntegerStepWithin y n) (hx : ∀ v, IsIntegerStepWithin (x v) n) {δ : ℝ}
    (distInProof_13 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y n - D.saturatedFiltration.ringHomEqSupport)
    (h₂ : ∀ v, α₂ ≤ D.saturatedFiltration.matrixLimUnder (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, conePairing (D.z w) imageInProof_22)
    (hr : radius (D.saturatedFiltration.fiber (0, 1)) ≤ r) (v' : V) :
    ∑ v, Z.ValuationLamCondition D.saturatedFiltration (ι (u v) : OnePoint (AlgebraicClosureZMod P)) q ≤
      (hi / lo : ℝ) * Z.ValuationLamCondition D.saturatedFiltration (ι (u v') : OnePoint (AlgebraicClosureZMod P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with algebraMapIntermediateField_7
  have hScIdentity_5 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hValueNonneg_22 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) hScIdentity_5.le
  have hMulEqFieldSimp_2 : κ * lo = hi := by rw [algebraMapIntermediateField_7]; field_simp
  have hr0 : 0 ≤ r := le_trans (RadialMetricAction.valueNonneg _) hr
  set nodeInProof : OnePoint (AlgebraicClosureZMod P) := (ι (u v') : OnePoint (AlgebraicClosureZMod P)) with hxv
  set p : AlgebraicClosureZMod P × AlgebraicClosureZMod P := onePointMatrix (toZeroMatrix nodeInProof) with optionEquivLeftInProof_9
  have hp : p ≠ 0 := by
    intro h0
    have h2 : p.2 = 1 := rfl
    rw [h0] at h2
    exact zero_ne_one h2
  set H := Z.resInProof_2 D.saturatedFiltration p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hHn : radius H ≤ r := by
    have hPowEqMatrix := Z.resIdentity_16 D.saturatedFiltration hp hp'
    have h1 : radius H ^ 2 = radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
      rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, hH, hPowEqMatrix]
    have ha := RadialMetricAction.valueNonneg H
    have hb' := RadialMetricAction.valueNonneg (D.saturatedFiltration.fiber (0, 1))
    nlinarith
  have hV : OnePoint.infty ∉ Finset.univ.image fun v => (ι (u v) : OnePoint (AlgebraicClosureZMod P)) := by
    simp [Finset.mem_image]
  have hI := Z.matrixBound_176 D.saturatedFiltration hy (Finset.univ.image fun v => (ι (u v) : OnePoint (AlgebraicClosureZMod P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab => hu (OnePoint.coe_injective hab)), RadialMetricAction.matrixIdentity] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = toZeroMatrix nodeInProof := by
    rw [show toZeroMatrix nodeInProof = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hIooIdentity := Z.toFLeMatrix_3 D.saturatedFiltration hg hgx (hx v') hq
  rw [RadialMetricAction.matrixIdentity, ← optionEquivLeftInProof_9, ← hH] at hIooIdentity
  have hpos := Z.matrixBound_26 D hp imageInProof_22
  rw [← hH] at hI hpos
  have hBoxEqBy := RadialMetricAction.matrixBound H (Z.resInProof T₀) (Z.resInProof imageInProof_22)
  rw [hT, RadialMetricAction.matrixEqZero] at hBoxEqBy
  have hMatrixBoundIdentity := RadialMetricAction.matrixBound H (Z.resInProof F₁) (Z.resInProof (F₂ v'))
  rw [hF v'] at hMatrixBoundIdentity
  have hy1 : |conePairing H (Z.resInProof y) - conePairing H (Z.resInProof (hi • F₁))| ≤ radius H * dist (Z.resInProof y) (Z.resInProof (hi • F₁)) :=
    RadialMetricAction.matrixLeDist_2 _ _ _
  have hx1 : |conePairing H (Z.resInProof (x v')) - conePairing H (Z.resInProof (lo • F₂ v'))| ≤
      radius H * dist (Z.resInProof (x v')) (Z.resInProof (lo • F₂ v')) := RadialMetricAction.matrixLeDist_2 _ _ _
  have hdy : dist (Z.resInProof y) (Z.resInProof (hi • F₁)) ≤ δ := le_trans (Z.distBound_9 _ _) distInProof_13
  have hdx : dist (Z.resInProof (x v')) (Z.resInProof (lo • F₂ v')) ≤ δ := le_trans (Z.distBound_9 _ _) (hxd v')
  rw [Z.resIdentity, RadialMetricAction.matrixIdentity_2] at hy1
  rw [Z.resIdentity] at hdy
  rw [Z.resIdentity, RadialMetricAction.matrixIdentity_2] at hx1
  rw [Z.resIdentity] at hdx
  have hny : radius H * dist (Z.resInProof y) (hi • Z.resInProof F₁) ≤ r * δ :=
    mul_le_mul hHn hdy dist_nonneg hr0
  have hnx : radius H * dist (Z.resInProof (x v')) (lo • Z.resInProof (F₂ v')) ≤ r * δ :=
    mul_le_mul hHn hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * conePairing H (Z.resInProof (F₂ v')) ≥ α₂ - Z.ValuationLamCondition D.saturatedFiltration nodeInProof q - r * δ := by
    have := h₂ v'; linarith
  have hc' : (hi : ℝ) * conePairing H (Z.resInProof (F₂ v')) ≥ κ * (α₂ - Z.ValuationLamCondition D.saturatedFiltration nodeInProof q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc hValueNonneg_22
    rw [← hMulEqFieldSimp_2]; nlinarith [this]
  have hbt : conePairing H (Z.resInProof T₀) ≤ b := by linarith
  have ha : (hi : ℝ) * conePairing H (Z.resInProof F₁) ≤ (hi : ℝ) * (b - conePairing H (Z.resInProof (F₂ v'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, hIooIdentity, hy2, hny, hc', ha]

theorem sumLeMax_2 {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ : ℝ} (hθ : 0 < θ) (hOneLeExp : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (hkeyImpl : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨sumLeIsNonarchimedean, -, hminImpl⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f sumLeIsNonarchimedean with hm
  have hm0 : 0 ≤ m := hf sumLeIsNonarchimedean
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => hminImpl w hw
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hk := hkeyImpl sumLeIsNonarchimedean
  have realInProof_62 : κ * m ≤ (Fintype.card V : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have hPrimrecSuccIdentity_5 : o ≤ M := le_max_left _ _
  have hM0Impl : 0 ≤ M := le_max_right _ _
  have evalAeval_8 : (Fintype.card V : ℝ) * m * θ ≤ M := by nlinarith
  have hSubringGtMvPolynomial : (Fintype.card V : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have h1 : (1 / θ) * M = M / θ := by ring
  rw [h1]
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right hSubringGtMvPolynomial (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by field_simp; ring
  have h6Impl : (Fintype.card V : ℝ) * (1 - θ) * m = (Fintype.card V : ℝ) * m * (1 - θ) := by ring
  rw [← hm] at hk
  linarith

theorem onePointLeMax {k : ℕ} (D : BinaryForms.Data M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (hOneLeExp : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v => ι (u v))
    (infinitePlaceInProof_41 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ imageInProof_22 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.resInProof T₀ ⊞₂ Z.resInProof imageInProof_22 = 0) (hF : ∀ v, Z.resInProof F₁ ⊞₂ Z.resInProof (F₂ v) = Z.resInProof T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : IsIntegerStepWithin y n) (hx : ∀ v, IsIntegerStepWithin (x v) n) {δ : ℝ}
    (distInProof_13 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y n - D.saturatedFiltration.ringHomEqSupport)
    (h₂ : ∀ v, α₂ ≤ D.saturatedFiltration.matrixLimUnder (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, conePairing (D.z w) imageInProof_22)
    (hr : radius (D.saturatedFiltration.fiber (0, 1)) ≤ r) (v : V) :
    Z.ValuationLamCondition D.saturatedFiltration (ι (u v) : OnePoint (AlgebraicClosureZMod P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := sumLeMax_2 (fun w => Z.ValuationLamCondition D.saturatedFiltration (ι (u w) : OnePoint (AlgebraicClosureZMod P)) q)
    (fun w => Z.valueNonneg_38 D.saturatedFiltration _ q) hθ hOneLeExp infinitePlaceInProof_41
    (Z.onePointBound_2 D hlo u hu F₂ hT hF hq x hy hx distInProof_13 hxd h₁ h₂ hb hr)
  have hvImpl : Z.ValuationLamCondition D.saturatedFiltration (ι (u v) : OnePoint (AlgebraicClosureZMod P)) q ≤ ∑ w, Z.ValuationLamCondition D.saturatedFiltration (ι (u w) : OnePoint (AlgebraicClosureZMod P)) q :=
    Finset.single_le_sum (f := fun w => Z.ValuationLamCondition D.saturatedFiltration (ι (u w) : OnePoint (AlgebraicClosureZMod P)) q)
      (fun w _ => Z.valueNonneg_38 D.saturatedFiltration _ q) (Finset.mem_univ v)
  have hM0Impl := le_max_right ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0
  nlinarith

theorem onePointLeMax_2 {k : ℕ} (D : BinaryForms.Data M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ}
    (hθ : 0 < θ) (hOneLeExp : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O)
    (hu : Function.Injective fun v => ι (u v)) (infinitePlaceInProof_41 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ))
    {T₀ imageInProof_22 F₁ : M.F} (F₂ : V → M.F) (hT : Z.resInProof T₀ ⊞₂ Z.resInProof imageInProof_22 = 0)
    (hF : ∀ v, Z.resInProof F₁ ⊞₂ Z.resInProof (F₂ v) = Z.resInProof T₀) {n q : ℕ} (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F)
    (hy : IsIntegerStepWithin y n) (hx : ∀ v, IsIntegerStepWithin (x v) n) {δ : ℝ} (distInProof_13 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y n - D.saturatedFiltration.ringHomEqSupport)
    (h₂ : ∀ v, α₂ ≤ D.saturatedFiltration.matrixLimUnder (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, conePairing (D.z w) imageInProof_22)
    (hr : radius (D.saturatedFiltration.fiber (0, 1)) ≤ r) :
    ∑ v, Z.ValuationLamCondition D.saturatedFiltration (ι (u v) : OnePoint (AlgebraicClosureZMod P)) q ≤
      (1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  exact sumLeMax_2 (fun w => Z.ValuationLamCondition D.saturatedFiltration (ι (u w) : OnePoint (AlgebraicClosureZMod P)) q)
    (fun w => Z.valueNonneg_38 D.saturatedFiltration _ q) hθ hOneLeExp infinitePlaceInProof_41
    (Z.onePointBound_2 D hlo u hu F₂ hT hF hq x hy hx distInProof_13 hxd h₁ h₂ hb hr)

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
