module
public import P.LogMeasureWeights.WeightFamilyBounds.TsubLeSelfOnePoint
public import P.LogMeasureWeights.IntervalIndicatorWeights.ToNNRealIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {m : ℕ}

theorem measurableCondition_41 {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : MeasurableCondition n (coneInProof_2 j γ) := by
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold coneInProof_2; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold coneInProof_2; funext μ; simp [show ¬ i < j by omega]

theorem measurableCondition_50 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

theorem spanRangeEqToNNReal_2 {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hIcoInclusion : window η l ⊆ windowRange p) (L : GoodRuleTower D η l)
    (hm : m < n) {w : MixedSampleSpace → ZMod (p ^ n)} (hw : IsUniformLocal w) :
    spanRange S n (coneInProof_2 (m + 1) ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (lowDigits p (m + 1) ∘ w) := by
  obtain ⟨hmeas, hbdImpl, hvan⟩ := measurableEqZero hIcoInclusion
  rw [spanRangeIdentity_9 S hmeas ⟨_, hbdImpl⟩ hm hw, unfoldIndicatorOfMemEq hvan, S.powIdentity_10 (filterIndicatorBase hIcoInclusion) _ hm hw]
  congr 1
  show S.Z (windowIndicator η l) (m + 1) (lowDigits p (m + 1) ∘ w) = _
  rw [S.link η l h hIcoInclusion L (m + 1) _ (PrimeCharPCondition_3.polynomialIdentity_4 hm hw)]

theorem spanRangeEqToNNReal_3 {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hIcoInclusion : window η l ⊆ windowRange p) (L : GoodRuleTower D η l)
    (hm : m < n) {w : MixedSampleSpace → ZMod (p ^ n)} (hw : IsUniformLocal w) :
    spanRange S n (coneInProof_2 m ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (lowDigits p (m + 1) ∘ w) := by
  obtain ⟨hmeas, hbdImpl, hvan⟩ := measurableEqZero hIcoInclusion
  rw [spanRangeIdentity_9 S hmeas ⟨_, hbdImpl⟩ hm.le hw, unfoldIndicatorOfMemEq hvan, S.powIdentity_10 (filterIndicatorBase hIcoInclusion) _ hm.le hw]
  congr 1
  show S.Z (windowIndicator η l) m (lowDigits p m ∘ w) = L.G m (lowDigits p m ∘ (lowDigits p (m + 1) ∘ w))
  rw [S.link η l h hIcoInclusion L m _ (PrimeCharPCondition_3.polynomialIdentity_4 hm.le hw)]
  congr 1
  funext ω
  exact (polynomialIdentityIdentity_5 (Nat.le_succ m) hm _).symm

theorem spanRangeEqToNNReal {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hIcoInclusion : window η l ⊆ windowRange p) (L : GoodRuleTower D η l)
    (hm : m < n) {w : MixedSampleSpace → ZMod (p ^ n)} (hw : IsUniformLocal w) (ε ε' : ℝ≥0) :
    spanRange S n (ε • coneInProof_2 m ((lo η l).toNNReal • windowIndicator η l) + ε' • coneInProof_2 (m + 1) ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (lowDigits p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (lowDigits p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, hbdImpl, -⟩ := measurableEqZero hIcoInclusion
  have hb := measurableCondition_41 (n := n) hm.le hmeas hbdImpl
  have hb' := measurableCondition_41 (n := n) (j := m + 1) hm hmeas hbdImpl
  rw [addEqCastAdd S (measurableCondition_50 hb ε) (measurableCondition_50 hb' ε') hw, matrixMatrixMembershipMem S hb ε hw, matrixMatrixMembershipMem S hb' ε' hw,
    spanRangeEqToNNReal_3 S h hIcoInclusion L hm hw, spanRangeEqToNNReal_2 S h hIcoInclusion L hm hw, boxIdentity, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

theorem distLeMul_42 {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hIcoInclusion : window η l ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (fibZMod p N (coneInProof_17 S n m ((lo η l).toNNReal • windowIndicator η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • windowIndicator η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * windowMass η)) := by
  obtain ⟨L⟩ := strictMonoEqUniv (D := D) h
  obtain ⟨O, hL1Impl, -, -⟩ := L.step m
  have hEImpl : IsUniformLocal (pairVariables (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂)) := PrimeCharPCondition_3.polynomialIdentity_8 hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.expLeY; have := h.eta_lt
    nlinarith
  have hexpImpl : 2 * Real.exp (windowMass η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h0 := h.eta_pos
    have h4 := h.eta_lt
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold windowMass
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := LiftingModel.Lift.toNNRealLabGe h (L.good m) hEImpl N hL1Impl (α := 1) le_rfl hexpImpl s
  have hDistGtToNNReal_2 : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • fibZMod p N (fun v => (lo η l).toNNReal •
        lab (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂) v) s)
        (lab (fun E => (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂) s) ≤ η * √(2 * windowMass η) / N.card := key.2.2
  have hG1Impl : (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp [RadialMetricAction.zero_smul']
  rw [hG1Impl] at hDistGtToNNReal_2
  have hSubMemPow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le hSubMemPow] at hDistGtToNNReal_2
  have hlab : coneInProof_17 S n m ((lo η l).toNNReal • windowIndicator η l) E₁ E₂ = fun v => (lo η l).toNNReal •
      lab (L.G (m + 1)) ((L.G m).up (m + 1)) (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂) v := by
    funext v
    exact toNNRealIdentity_12 S h hIcoInclusion L hm hE v
  have hU := (zModInfty (p := p) hE s).1
  have hTargetEqMapSource : coneInProof_18 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • windowIndicator η l) E₁ E₂ s =
      (lo η l).toNNReal • lab (fun E => (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂) s := by
    unfold coneInProof_18 labSpanRange lab
    rw [spanRangeEqToNNReal S h hIcoInclusion L hm (IsUniformLocal.computableGt hU), spanRangeEqToNNReal S h hIcoInclusion L hm (IsUniformLocal.snd hU), ← boxIdentity,
      polynomialIdentityIdentity_19 hm, polynomialIdentityIdentity_17]
  rw [hlab, hTargetEqMapSource, smul_smul]
  set X := fibZMod p N (fun v => (lo η l).toNNReal •
    lab (L.G (m + 1)) ((L.G m).up (m + 1)) (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, RadialMetricAction.dist_smul_eq_mul]
  have hcrImpl : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have hkInProof : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * windowMass η) / N.card) :=
        mul_le_mul_of_nonneg_left hDistGtToNNReal_2 c.coe_nonneg
    _ = lo η l * (η * √(2 * windowMass η)) := by
        rw [hcrImpl, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hkInProof.ne'
        linear_combination (lo η l * (η * √(2 * windowMass η))) * hinv

end ZeroFreeHalfPlane.Cone
