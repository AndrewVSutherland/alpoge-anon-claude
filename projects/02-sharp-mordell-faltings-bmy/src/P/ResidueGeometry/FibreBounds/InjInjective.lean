import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_62

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem matrixInProof_297 {A : Type} (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) :
    OrthonormalCondition (matrixInProof_190 t w) := by
  unfold OrthonormalCondition at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixInProof_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixInProof_190, matrixInProof_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have bindEqAdd := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := bindEqAdd false
  have h1 := bindEqAdd true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem subMembershipIdentity_24 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMembership (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold subMembership arithmeticAllDegreesForm_4
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem subMembershipEqAdd_3 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMembership (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold subMembership arithmeticAllDegreesForm_4
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNeInProof : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNeInProof]

theorem falseEqTrueGt {n : ℕ} (j : Fin n) :
    SubMembershipCondition (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i => arithmeticAllDegreesForm_4 j (true, i) := by
  intro l
  rw [subMembershipIdentity_24, subMembershipIdentity_24, subMembershipEqAdd_3]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem subIdentity_169 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  have hX : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = (j : ℕ) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNeInProof : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNeInProof]
  rw [hX, hY]; ring

theorem gramHwEq {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittVectorSubfieldCarrier p)} (j : Fin n) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w) (hw' : OrthonormalCondition w') :
    radius (ξ Z w (arithmeticAllDegreesForm_4 j)) = radius (ξ Z w' (arithmeticAllDegreesForm_4 j)) := by
  have h := hR.gram Z w (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw
  have h' := hR.gram Z w' (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw'
  rw [ZeroSmulMetricSpaceTheory.matrixEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSmulMetricSpaceTheory.valueNonneg _) (ZeroSmulMetricSpaceTheory.valueNonneg _) two_ne_zero).1 h

theorem distEqMul_4 {X : Type*} [MetricSpace X] [RadialMetricAction X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RadialMetricAction.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RadialMetricAction.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end PrimeNeZeroCondition_62

open PrimeNeZeroCondition_62 in
theorem injInjective_3 : PrimeNeZeroCondition_62 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hZImpl hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hZImpl hw inj
    (fun _ => falseEqTrueGt j) hN hs
  have dualInProof_3 : ∀ t : WittVectorSubfieldCarrier p, radius (ξ Z (matrixInProof_190 t w) (arithmeticAllDegreesForm_4 j)) = radius (ξ Z w (arithmeticAllDegreesForm_4 j)) :=
    fun t => gramHwEq hR Z j hZImpl (matrixInProof_297 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, subIdentity_169]
  change _ = ∑ v, radius (ξ Z w (arithmeticAllDegreesForm_4 j)) * (radius (ξ Z w (arithmeticAllDegreesForm_4 j)) -
    dist (c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) (ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))) - κ
  simp only [distEqMul_4 (hc _), dualInProof_3, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
