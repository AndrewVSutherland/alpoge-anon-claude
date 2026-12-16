import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace ArithmeticAllDegreesFormCondition_69

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem matrixEqCoeff_8 (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (α : Bool) (l : A) :
    (matrixInProof_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixInProof_190, matrixInProof_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem matrixInProof_297 (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) :
    OrthonormalCondition (matrixInProof_190 t w) := by
  unfold OrthonormalCondition at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, matrixEqCoeff_8] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem isUnitInProof_20 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittVectorSubfieldCarrier p) - (b : WittVectorSubfieldCarrier p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p) (a : ZMod p) = algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective e'

end ArithmeticAllDegreesFormCondition_69

open ArithmeticAllDegreesFormCondition_69

theorem hunitDist : ArithmeticAllDegreesFormCondition_69 := by
  intro sigmaInProof_5 fderivInProof_19 hclosedInProof_3 argumentInProof_14 hunitInProof_11 p _ _ W n ζ ξ κ _ _ _ _ hSubMemIdeal extInProof_5 A _ _ Z w j k N c s hZImpl hw hinj hunit
    hc0 hc1 hcle
  show dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) (fun v => c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
      (onePointSubfield_2 s)) ((∑ v, c v) • ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j)) ≤ √(2 * κ)
  have hframe : ∀ t : WittVectorSubfieldCarrier p, OrthonormalCondition (matrixInProof_190 t w) := fun t => matrixInProof_297 t hw
  have sqrtLog_7 : ∀ v, radius (ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) =
      radius (ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j)) := by
    intro v
    have h1 := (fderivInProof_19 p W n ζ ξ κ hSubMemIdeal Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) j hZImpl (hframe _)).1
    have h2 := (fderivInProof_19 p W n ζ ξ κ hSubMemIdeal Z (matrixInProof_190 s w) j hZImpl (hframe s)).1
    exact (pow_left_inj₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, continuousLinearMapInProof⟩ := fderivInProof_19 p W n ζ ξ κ hSubMemIdeal Z (matrixInProof_190 s w) j hZImpl (hframe s)
  have hNeInProof : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have pairInProof_27 := sigmaInProof_5 p W n ζ ξ κ hSubMemIdeal Z w j (N 0) (N 1) s hZImpl hw (isUnitInProof_20 hNeInProof)
  have hspecHineq := hunitInProof_11 p W k N (fun v => c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hinj
  simp only [hc0, hc1, one_smul, pairInProof_27, RadialMetricAction.valuationIdentity_3, sqrtLog_7] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  have hPolynomialMembership := argumentInProof_14 p W n ζ ξ κ hSubMemIdeal extInProof_5 Z w j (k + 2) N c s hZImpl hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hMinEqCard] at hPolynomialMembership
  rw [hsum]
  exact hclosedInProof_3 p W _ _ _ _ κ hPolynomialMembership (by exact_mod_cast hspecHineq) g2 continuousLinearMapInProof

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
