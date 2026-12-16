import P.ResidueGeometry.WittVectorReduction.LamConditionCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace ArithmeticAllDegreesFormCondition_60

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

theorem distLeSum_11 (rule : BaseSubmoduleZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmoduleZModCondition_20 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (hZ' : IsUniformLocal fun ω α => Z' α ω) (hw : OrthonormalCondition w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have valuationCondition_11 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hNeInProof : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hNeInProof 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : OrthonormalCondition (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hZImpl hw valuationCondition_11, rule.sub Z' w i _ hZ' hw valuationCondition_11, restrict]
  exact one Z Z' _ x.2 hZImpl hZ' frame

theorem matrixIdentityEqOne_2 (rule : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hY : IsUniformLocal fun ω α => Y α ω) (hw : OrthonormalCondition w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem filterLeDist (rule : BaseSubmoduleZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmoduleZModCondition_20 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0)
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (hZ' : IsUniformLocal fun ω α => Z' α ω) (hw : OrthonormalCondition w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, matrixIdentityEqOne_2 rule Z w hZImpl hw, matrixIdentityEqOne_2 rule Z' w hZ' hw, RadialMetricAction.distIdentity]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hZImpl hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hZImpl hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [RadialMetricAction.distIdentity]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (distLeSum_11 rule one Z Z' w hZImpl hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end ArithmeticAllDegreesFormCondition_60

theorem ruleHZ : ArithmeticAllDegreesFormCondition_60 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hZImpl hZ' hw
  exact ArithmeticAllDegreesFormCondition_60.filterLeDist rule one Z Z' w a hZImpl hZ' hw

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
