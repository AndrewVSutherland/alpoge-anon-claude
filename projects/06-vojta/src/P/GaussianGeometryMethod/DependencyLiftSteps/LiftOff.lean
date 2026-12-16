import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace BaseLiftCondition

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity

theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.h := by
  have hJImpl : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftData.h
  positivity

theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1

theorem unfoldMulLeMulOfNonnegRight (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → submoduleInProof_16} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SubmoduleFinrankBoundCondition Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.SubmoduleFinrankBoundCondition Z w a y e' p' m' := by
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition SubReadSurjReadData.MatrixConditionZModCondition at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP logHeightInProof_8 => ⟨(hq P hP logHeightInProof_8).1, fun E hE => ((hq P hP logHeightInProof_8).2 E ?_).trans he⟩⟩
  unfold ZModCondition at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14.trans hD⟩, unfoldMulLeMulOfNonnegRight _ hr (mul_le_mul_of_nonneg_right hc' (valueNonneg_78 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (valueNonneg_10 hL))⟩

theorem aevalIff (hp : TypCondition_2) (L : LiftData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (hw : ∀ P, MatrixCondition_2 P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨SubmoduleMaskElimMaskData.RangeStepCondition.aevalIff, BinaryForms.IsIntegerStepWithin.mono ResidueGeometry.ExpectSumCommExpectConstTheory.ceilNonpos (Nat.zero_le _),
    by simp [A.depEqOne]⟩, ?_⟩
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition SubReadSurjReadData.MatrixConditionZModCondition
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have hptImpl := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : valuationLtOne L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [valuationLtOne, singleIdentityLeD]
  rw [h0, iffDistEqZeroDistIdentity] at hptImpl
  have hred : A.resInProof P 0 = 0 := iffDistEqZeroDistIdentity.1 (by rw [SubmoduleMaskElimMaskData.resIdentity_3]; exact iffDistEqZeroDistIdentity.2 rfl)
  rw [hptImpl, hred, dist_self]
  simp

theorem mvPolynomialIffEval (hp : TypCondition_2) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z hZImpl
  obtain ⟨y, hy, hr⟩ := h Z hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition SubReadSurjReadData.MatrixConditionZModCondition at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ⟨(hq P hP logHeightInProof_8).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP logHeightInProof_8).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP logHeightInProof_8).2 E hE

theorem liftInProof_4 (hm : SubmoduleDecCondition) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.idealMvPowerSeries) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, natDegreeIdentity w' α v = natDegreeIdentity w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hZImpl : LocMeasureCondition (Z' ∘ f) z 0 := by
    have := Arithmetic.E.arithmeticElimInr.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ?_⟩
  have off : subalgebraMvPolynomial (submoduleInProof_21 1 (Z' ∘ f)) (eNNRealIdentity (fun v => v ∘ f) Z') 0 := by
    change ResidueGeometry.eventProbability (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [ResidueGeometry.eventProbability]
  have shiftGt_2 : TopBotCondition (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP logHeightInProof_8)).carry Z' _ w' 1 0 (fun α => hZImpl.1 α) off shiftGt_2

theorem liftGtSingle (hf : SubmoduleSubgroupEquivCondition) (hb : SubmoduleFamCondition) {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hZImpl
  obtain ⟨y, R, ⟨xEqZero, -, hy⟩, hr⟩ := hB j Z hZImpl
  have hπ : 0 < L.π := hL.arithmeticOrder.1
  have hfam : L.S.FamImpl Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.arithmeticOrder.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hZImpl).1 L.S (fun _ => hz) P hP
    unfold ZModCondition at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.SubmoduleFinrankBoundCondition Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [valueNonneg_58 hL]
  have off : subalgebraMvPolynomial (submoduleInProof_21 1 (eNNRealIdentity id Z)) Z L.π := by
    change ResidueGeometry.eventProbability (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [ResidueGeometry.eventProbability] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos xEqZero hD hrep hfam
    (fun α => hZImpl.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.arithmeticOrder.2.2.2.2.1) hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [valueNonneg_10 hL]

end BaseLiftCondition

theorem aevalIffMono : HeightTransferCondition_21 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => BaseLiftCondition.liftGtSingle hf hb hL z hz hB j, fun z w =>
    ⟨BaseLiftCondition.aevalIff hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => BaseLiftCondition.mono hL h hD hc, fun f hf ha => BaseLiftCondition.mvPolynomialIffEval hp h f hf ha,
        fun f z' w' hf hz hw => BaseLiftCondition.liftInProof_4 hm h f z' w' hf hz hw⟩⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
