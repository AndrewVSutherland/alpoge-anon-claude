module
public import P.LogMeasureWeights.ConePointAverages.GamEqCard
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
public import P.LogMeasureWeights.ConePointAverages.GamEqSubmonoidEnd
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix
public import P.LogMeasureWeights.ConePointAverages.LabComputableGtEq
public import P.LogMeasureWeights.ConePointAverages.MeasurePrimeIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.IndicatorOfNotMemIntegralConstMulTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem unfoldSubmodule (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) : (cardGam S n N U m E₁ E₂).MatrixSubmonoidEndCondition := by
  unfold cardGam subfieldInvFun
  exact (submoduleInProof_52 p _ _).fin.smul _

theorem subfieldCard (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    (cardGam S n N U m E₁ E₂).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s) =
      labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have hk0Impl : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold cardGam
  rw [submonoidEnd.matrixMatrixIdentityEq, subfieldSubmoduleIdentity, gamEqCard S hW hU hUI hm hk hE s, smul_smul, inv_mul_cancel₀ hk0Impl, one_smul]

theorem powEqCard_2 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    radius (cardGam S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (gam U) (gam U) := by
  rw [← submonoidEnd.matrixIdentityMatrixEq _ (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), subfieldCard S hW hU hUI hm hk hE,
    MeasurableSetLeTsubOfAddLeRightTheory.cardIdentity_48 S hU hUI hm hk hE]

theorem cardLeMatrix (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (r : W.M.F) :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, conePairing r (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) ≤ conePairing (submonoidEnd.coeffEqSupport _ r) (cardGam S n N U m E₁ E₂) := by
  unfold cardGam
  rw [matrixIdentity_2]
  have h := matrixBound_18 N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) r
  have h' : ∑ w ∈ N, conePairing r (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) =
      ∑ w ∈ N, conePairing (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) r :=
    Finset.sum_congr rfl fun w _ => matrixIdentity _ _
  rw [h']
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem cardBound_41 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) : (cardGam S n N U m E₁ E₂).ringHomEqSupport ≤ (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U) := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have torsionPoints := MeasurableSetLeTsubOfAddLeRightTheory.gamEqSubmonoidEnd S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := MeasurableSetLeTsubOfAddLeRightTheory.gamEqCard_2 S hW hU hUI hm hk hE
  have hsmImpl : (cardGam S n N U m E₁ E₂).ringHomEqSupport = (N.card : ℝ)⁻¹ * (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)).ringHomEqSupport := by
    simp [cardGam, submonoidEnd.ringHomEqSupport, submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul]
  have hc : ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) ((fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) v) (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)) ≤
      ∑ _v ∈ N, (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U)) :=
    Finset.sum_le_sum fun v _ => MeasurableSetLeTsubOfAddLeRightTheory.submonoidEnd_8 S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  rw [hsmImpl, torsionPoints, hn]
  calc (N.card : ℝ)⁻¹ * (∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) ((fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) v) (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (gam U) (gam U)))
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U))) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (gam U) (gam U))) := by
        gcongr
    _ = (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U) := by
        field_simp
        ring

theorem cardLeSubmonoidEnd (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U) - (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U) ≤
      ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (θ v • labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) (cardGam S n N U m E₁ E₂) - (cardGam S n N U m E₁ E₂).ringHomEqSupport := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have torsionPoints := MeasurableSetLeTsubOfAddLeRightTheory.gamEqSubmonoidEnd S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := MeasurableSetLeTsubOfAddLeRightTheory.gamEqCard_2 S hW hU hUI hm hk hE
  have hsmImpl : (cardGam S n N U m E₁ E₂).ringHomEqSupport = (N.card : ℝ)⁻¹ * (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)).ringHomEqSupport := by
    simp [cardGam, submonoidEnd.ringHomEqSupport, submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul]
  have hcon : ∀ v, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (θ v • (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) v) (cardGam S n N U m E₁ E₂) =
      (N.card : ℝ)⁻¹ * submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (θ v • (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) v) (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)) := by
    intro v
    unfold cardGam
    rw [submonoidEnd.mulIdentity_37]
    push_cast
    rfl
  have key : ∀ v ∈ N, (θ v : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U))) -
      ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U)) - submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) ((fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) v) (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v))) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (θ v • (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) v) (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)) := by
    intro v hvImpl
    have hc := MeasurableSetLeTsubOfAddLeRightTheory.submonoidEnd_8 S hW hU hUI hm hk hE v
    have hOneLeExp : (θ v : ℝ) ≤ 1 := by exact_mod_cast hθ v hvImpl
    have hValuePos_26 : (0 : ℝ) ≤ θ v := (θ v).2
    have hDenIdentity_3 := submonoidEnd.leOfTendstoOfTendstoConstMul (subfieldInvFun N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v)) (onePointEmbedding (K := PrimeFieldClosure p) p v) 0 ((fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) v) (θ v) ⟨hValuePos_26, hOneLeExp⟩
    beta_reduce at hDenIdentity_3
    rw [submonoidEnd.valueEqZero_29, RadialMetricAction.ZeroSmulMetricSpaceTheory.zeroSmulOneSmulEq _ (hθ v hvImpl)] at hDenIdentity_3
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [hcon, ← Finset.mul_sum]
  rw [hsmImpl, torsionPoints, hn]
  have e1 : (N.card : ℝ)⁻¹ * ((∑ v ∈ N, (θ v : ℝ)) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U)))) = (∑ v ∈ N, (θ v : ℝ)) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U)) := by
    field_simp
  have e2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U)))) - (N.card : ℝ)⁻¹ * ((N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (gam U) (gam U))) =
      (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (gam U) (gam U) := by
    field_simp
    ring
  have hm' := mul_le_mul_of_nonneg_left hsum hε
  nlinarith [e1, e2, hm']

theorem matrixLeSubmonoidEnd (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, MeasurableCondition n (a v))
    (hc : ∀ v, MeasurableCondition n (c v)) (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < toNNRealMin N (a - c) m μ) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep (pairVariables E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : OnePoint (ZMod p)) :
    conePairing (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s)
             (labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
        (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (cardGam S n N U m E₁ E₂) := by
  classical
  have hk0Impl : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hPowEqPowLeOfLeOne : (N.card : ℝ)⁻¹ * N.card = 1 := inv_mul_cancel₀ hk0Impl
  have hSubMemPow := MeasurableSetLeTsubOfAddLeRightTheory.cardLeOne_2 hk
  have hb := MeasurableSetLeTsubOfAddLeRightTheory.measurableCondition_14 hU hUI hm 1 le_rfl (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_12 (U := U) m)
  have he := MeasurableSetLeTsubOfAddLeRightTheory.measurableCondition_14 hU hUI hm 0 zero_le (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_8 (U := U) m)
  have getDInProof_2 := MeasurableSetLeTsubOfAddLeRightTheory.powBoundInProof_190 (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_8 (U := U) m) (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_12 (U := U) m)
    le_rfl zero_le
  have hmeas := MeasurableSetLeTsubOfAddLeRightTheory.measurableBound hU hUI
  set κ := weightInner p (gam U) (gam U) with hκ
  have elimNode : ∀ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (min (ω v) 1 • labSpanRange S n (coneInProof_2 (m + 1) (gam U))
        (coneInProof_2 m (gam U)) E₁ E₂ v) (cardGam S n N U m E₁ E₂) +
      ((∑ i ∈ Finset.range m, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) (gam U)) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (cardGam S n N U m E₁ E₂) := by
    intro v hvImpl
    obtain ⟨ha', hc', hCoeffDistinct, hsa, hscImpl⟩ := measurableConditionEqMin hU hUI hm (ha v) (hc v) (hac v) (hω v hvImpl)
    set θ := min (ω v) 1 with hθ
    set a' := a v - θ • coneInProof_2 (m + 1) (gam U) with updateInProof_22
    set c' := c v - θ • coneInProof_2 m (gam U) with algebraMapInProof_190
    have hOneLeExp : θ ≤ 1 := min_le_right _ _
    have hBStrictBound : MeasurableCondition n (θ • coneInProof_2 (m + 1) (gam U)) := measurableConditionGt_3 hU hUI hm hOneLeExp
    have hArgIdentity_2 : MeasurableCondition n (θ • coneInProof_2 m (gam U)) := measurableConditionGt_3 hU hUI hm.le hOneLeExp
    have hx : labSpanRange S n (a v) (c v) E₁ E₂ v =
        θ • labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v ⊞₂ labSpanRange S n a' c' E₁ E₂ v := by
      conv_lhs => rw [← hsa, ← hscImpl]
      rw [addIdentity_69 S hBStrictBound ha' hArgIdentity_2 hc' hE, labComputableGtEq_2 S hb he θ hE]
    have hy0 : 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ (y v)) (cardGam S n N U m E₁ E₂) := by
      have h := cardLeMatrix S hW hU hUI hm hk hE (y v)
      have h0 : ∑ w ∈ N, conePairing (y v) (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          rw [matrixIdentity]
          exact matrixEqZero_3 hZImpl (matrixConditionSubmoduleMatrix_5 S hb he hE w).1 (matrixConditionSubmoduleMatrix_5 S hb he hE w).2 (hy v hvImpl)
      rw [h0, mul_zero] at h
      exact h
    have hX := cardLeMatrix S hW hU hUI hm hk hE (labSpanRange S n a' c' E₁ E₂ v)
    have hP := matrixEqAdd_2 S ha' hb hc' he hCoeffDistinct (fun i μ _ => getDInProof_2 i μ) hE v
    have hQ : ∀ w, w ≠ v → conePairing (labSpanRange S n a' c' E₁ E₂ v) (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) =
        cardEqT p n a' (coneInProof_2 m (gam U)) + cardEqT p n c' (coneInProof_2 (m + 1) (gam U)) :=
      fun w hw => matrixEqAdd_4 S ha' hb hc' he hCoeffDistinct (fun i μ _ => getDInProof_2 i μ) hE (Ne.symm hw)
    have hsum : ∑ w ∈ N, conePairing (labSpanRange S n a' c' E₁ E₂ v) (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) =
        (cardEqT p n a' (coneInProof_2 (m + 1) (gam U)) + cardEqT p n c' (coneInProof_2 m (gam U))) +
          ((N.card : ℝ) - 1) * (cardEqT p n a' (coneInProof_2 m (gam U)) + cardEqT p n c' (coneInProof_2 (m + 1) (gam U))) := by
      have hsplit : ∀ w ∈ N, conePairing (labSpanRange S n a' c' E₁ E₂ v) (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) =
          (cardEqT p n a' (coneInProof_2 m (gam U)) + cardEqT p n c' (coneInProof_2 (m + 1) (gam U))) +
            (if w = v then (cardEqT p n a' (coneInProof_2 (m + 1) (gam U)) + cardEqT p n c' (coneInProof_2 m (gam U))) -
              (cardEqT p n a' (coneInProof_2 m (gam U)) + cardEqT p n c' (coneInProof_2 (m + 1) (gam U))) else 0) := by
        intro w _
        by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, hP]; ring
        · rw [if_neg hwv, hQ w hwv, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' N v, if_pos hvImpl]
      ring
    have spanIdentityUniformPoints := rangeIdentity_43 hUI hm a' 1 (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_12 (U := U) m)
    have hGEqVolume := rangeIdentity_43 hUI hm a' 0 (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_8 (U := U) m)
    have hRangeIdentityIdentity := rangeIdentity_43 hUI hm c' 1 (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_12 (U := U) m)
    have hRangeIdentityIdentity_3 := rangeIdentity_43 hUI hm c' 0 (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_8 (U := U) m)
    have hHbasis : ∀ i, a v i = (θ • coneInProof_2 (m + 1) (gam U)) i + a' i := fun i => by
      conv_lhs => rw [← hsa]
      rfl
    have hScIdentity_6 : ∀ i, c v i = (θ • coneInProof_2 m (gam U)) i + c' i := fun i => by
      conv_lhs => rw [← hscImpl]
      rfl
    have topBot : ∀ i, i ≤ m → weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a' i)) (gam U) + θ * κ := by
      intro i hi
      refine measurePrimeIdentity_10 hU hUI (ha'.1 i) ⟨ha'.2.1.choose, fun μ => ha'.2.1.choose_spec i μ⟩ θ ?_
      rw [hHbasis i, Pi.smul_apply]
      unfold coneInProof_2
      rw [if_pos (by omega)]
    have initInProof : ∀ i, i < m → weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c' i)) (gam U) + θ * κ := by
      intro i hi
      refine measurePrimeIdentity_10 hU hUI (hc'.1 i) ⟨hc'.2.1.choose, fun μ => hc'.2.1.choose_spec i μ⟩ θ ?_
      rw [hScIdentity_6 i, Pi.smul_apply]
      unfold coneInProof_2
      rw [if_pos hi]
    have hMeasurableSet : c v m = c' m := by
      rw [hScIdentity_6 m]
      simp [coneInProof_2]
    have hEqInProof_37 : ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a' i)) (gam U) =
        ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => topBot i (Finset.mem_range.1 hi).le, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have isPreconnectedInProof_12 : ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c' i)) (gam U) =
        ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => initInProof i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hDa := topBot m le_rfl
    rw [hMeasurableSet] at *
    have h1 := submonoidEnd.addBound_8 (cardGam S n N U m E₁ E₂) (onePointEmbedding (K := PrimeFieldClosure p) p v) (labSpanRange S n (a v) (c v) E₁ E₂ v) (y v)
    have h2 := submonoidEnd.addBound_8 (cardGam S n N U m E₁ E₂) (onePointEmbedding (K := PrimeFieldClosure p) p v)
      (θ • labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) (labSpanRange S n a' c' E₁ E₂ v)
    rw [← hx] at h2
    rw [hsum, spanIdentityUniformPoints, hGEqVolume, hRangeIdentityIdentity, hRangeIdentityIdentity_3, hEqInProof_37, isPreconnectedInProof_12] at hX
    rw [Finset.sum_add_distrib]
    push_cast at hX ⊢
    have key : (N.card : ℝ)⁻¹ * (((∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) - m * θ * κ) +
        1 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a' m)) (gam U) + (∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U) - m * θ * κ + 0 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c' m)) (gam U))) +
        ((N.card : ℝ) - 1) * ((∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) - m * θ * κ + 0 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a' m)) (gam U)) +
          (∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U) - m * θ * κ + 1 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c' m)) (gam U)))) =
        ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) + ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U) -
          2 * m * θ * κ + (N.card : ℝ)⁻¹ * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U) - θ * κ) +
          (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c' m)) (gam U) := by
      rw [hDa]
      linear_combination (∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) +
        ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U) - 2 * m * θ * κ + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c' m)) (gam U)) * hPowEqPowLeOfLeOne
    linarith
  have hdegImpl : submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
        (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (cardGam S n N U m E₁ E₂) =
      ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (cardGam S n N U m E₁ E₂) -
        (cardGam S n N U m E₁ E₂).ringHomEqSupport := by
    unfold submonoidEnd.TotalDegreeTopCondition
    rw [Finset.sum_map]
    simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU]
  have hcon := cardLeSubmonoidEnd S hW hU hUI hm hk hE (fun v => min (ω v) 1) (fun v _ => min_le_right _ _)
  have hSumLeSumIdentity_7 := Finset.sum_le_sum elimNode
  rw [Finset.sum_add_distrib] at hSumLeSumIdentity_7
  have hA := measurableCondition_6 hW ha hc hac (N := N)
  have hC := measurableCondition_5 hW ha hc hac (N := N)
  have hCA : ∀ i, ∀ μ ∈ windowRange p, coneInProof_7 N a c i μ ≤ coneInProof_8 N a c i μ := fun i μ hμ => (addBound_50 hW ha hc hac i μ hμ).1
  have hMatrixBound_2 := MeasurableSetLeTsubOfAddLeRightTheory.measurableCondition_14 hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_13 (U := U) m _)
  have rEPred_3 := MeasurableSetLeTsubOfAddLeRightTheory.measurableCondition_14 hU hUI hm (N.card : ℝ≥0)⁻¹ hSubMemPow (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_11 (U := U) m _)
  have algebraMapInProof_155 := MeasurableSetLeTsubOfAddLeRightTheory.powBoundInProof_190 (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_11 (U := U) m (N.card : ℝ≥0)⁻¹) (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_13 (U := U) m _)
    le_rfl (MeasurableSetLeTsubOfAddLeRightTheory.cardBound_83 hk)
  rw [matrixEqAdd_2 S hA hMatrixBound_2 hC rEPred_3 hCA (fun i μ _ => algebraMapInProof_155 i μ) hE s,
    rangeIdentity_43 hUI hm _ _ (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_13 m _), rangeIdentity_43 hUI hm _ _ (MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity_11 m _), hdegImpl,
    NNReal.coe_sub hSubMemPow]
  have htA : ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c i)) (gam U) +
      ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i)) (gam U) =
      ∑ v ∈ N, ∑ i ∈ Finset.range m, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => measurePrimeIdentity_13 hW hU hUI ha hc hac i
  have isCoprimeAlgebraMap_2 : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c m)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c m)) (gam U) =
      ∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U) + ∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) (gam U) := by
    rw [measurePrimeIdentity_13 (N := N) hW hU hUI ha hc hac m, Finset.sum_add_distrib]
  have hcongInProof_3 := measurePrimeIdentity_15 hU hUI ha hc hac ω hω hg
  beta_reduce at hcon
  have hR : ∑ v ∈ N, ((∑ i ∈ Finset.range m, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) (gam U)) =
      (∑ v ∈ N, ∑ i ∈ Finset.range m, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) (gam U) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hR] at hSumLeSumIdentity_7
  have hfin : (∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c i)) (gam U) +
        (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c m)) (gam U)) +
      (∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i)) (gam U) +
        (N.card : ℝ)⁻¹ * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c m)) (gam U)) =
      ((∑ v ∈ N, ∑ i ∈ Finset.range m, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) (gam U)) +
      ((∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * κ - (1 - 2 * (N.card : ℝ)⁻¹) * κ) := by
    linear_combination htA + (1 / 2 : ℝ) * isCoprimeAlgebraMap_2 + (1 / 2 - (N.card : ℝ)⁻¹) * hcongInProof_3
  push_cast
  linarith [hSumLeSumIdentity_7, hcon, hfin]


end ZeroFreeHalfPlane.Cone
