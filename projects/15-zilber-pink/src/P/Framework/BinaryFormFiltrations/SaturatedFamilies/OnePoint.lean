module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem matrixNeZero_4 (v : OnePoint K) : (toZeroMatrix v).det ≠ 0 := by
  induction v using OnePoint.rec <;> simp [toZeroMatrix, Matrix.det_fin_two]

theorem mulDistinct_5 {v w : OnePoint K} (h : v ≠ w) :
    toZeroMatrix v 0 0 * toZeroMatrix w 0 1 ≠ toZeroMatrix v 0 1 * toZeroMatrix w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [toZeroMatrix, eq_comm]

structure OnePointInjInjectiveData (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem cardGtEquivFin (N : Finset (OnePoint K)) : OnePointInjInjectiveData N fun i : Fin N.card => (N.equivFin.symm i).1 :=
  ⟨fun _ _ e => N.equivFin.symm.injective (Subtype.ext e),
    fun v => ⟨fun hvImpl => ⟨N.equivFin ⟨v, hvImpl⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem OnePointInjInjectiveData.supportEqHeight {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : OnePointInjInjectiveData N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

def dataInProof {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStepWithin (z v) (R v)) : Data M k where
  g v := toZeroMatrix (nd v)
  det _ := matrixNeZero_4 _
  pairwise_point_ne _ _ h := mulDistinct_5 (inj.ne h)
  z := z
  R := R
  int := int

def matrixInProof_240 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v, 𝔟.isIntegralToSubring (toZeroMatrix (nd v)) (z v) - 𝔟.degree

theorem dataEqMatrix {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStepWithin (z v) (R v)) (𝔟 : SaturatedFamily M) : (dataInProof inj z R int).matrixInProof_240 𝔟 = matrixInProof_240 nd z 𝔟 :=
  congrArg (· - 𝔟.degree) <| Finset.sum_congr rfl fun v _ =>
    (SaturatedFamily.natAbsInlBoundEq (matrixNeZero_4 (nd v)) 𝔟 (int v)).symm

def natAbsInlBound (θ : ℝ) (z : M.F) : M.F := (z.shift θ).discretize 1 0 one_pos

theorem stepIdentity_20 (θ : ℝ) (z : M.F) (a : ℝ) : (natAbsInlBound θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [natAbsInlBound]

theorem stepIdentityCeilIntCast {z : M.F} {R : ℝ} (h : z.LowStepFtopData R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStepWithin (natAbsInlBound θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by rw [stepIdentity_20, stepIdentity_20, Int.ceil_intCast], ?_, ?_⟩ <;> rw [stepIdentity_20]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem monotoneGtMatrix_2 (𝔟 : SaturatedFamily M) (v : OnePoint K) (z : M.F) :
    Monotone fun θ => 𝔟.isIntegralToSubring (toZeroMatrix v) (natAbsInlBound θ z) := fun θ θ' hθ =>
  SaturatedFamily.stepLeOfTendstoOfTendstoLe (matrixNeZero_4 v) 𝔟 fun a => by
    simpa only [stepIdentity_20] using z.anti (by linarith)

private theorem monotoneGtMatrix (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    Monotone fun θ => ∑ v, 𝔟.isIntegralToSubring (toZeroMatrix (nd v)) (natAbsInlBound θ (z v)) := fun _ _ hθ =>
  Finset.sum_le_sum fun v _ => monotoneGtMatrix_2 𝔟 (nd v) (z v) hθ

theorem intervalIntegrableGtMatrix_2 (𝔟 : SaturatedFamily M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.isIntegralToSubring (toZeroMatrix v) (natAbsInlBound θ z)) volume 0 1 :=
  (monotoneGtMatrix_2 𝔟 v z).intervalIntegrable

theorem intervalIntegrableGtMatrix_4 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.isIntegralToSubring (toZeroMatrix (nd v)) (natAbsInlBound θ (z v))) volume 0 1 :=
  (monotoneGtMatrix nd z 𝔟).intervalIntegrable

theorem intervalIntegrableGtMatrix_5 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => matrixInProof_240 nd (fun v => natAbsInlBound θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ => sub_le_sub_right (monotoneGtMatrix nd z 𝔟 hθ) _

theorem matrixIdentity_775 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    matrixInProof_240 nd z 𝔟 = ∫ θ in (0 : ℝ)..1, matrixInProof_240 nd (fun v => natAbsInlBound θ (z v)) 𝔟 := by
  simp [matrixInProof_240, intervalIntegral.integral_sub (intervalIntegrableGtMatrix_4 nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ => intervalIntegrableGtMatrix_2 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ => SaturatedFamily.natAbsIdentity_8 (matrixNeZero_4 _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 limInProof_3 : SaturatedFamily M}

theorem addBound_203 (inj : Function.Injective nd) (hz : ∀ v, (z v).LowStepFtopData R) (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    matrixInProof_240 nd z 𝔟 + matrixInProof_240 nd z limInProof_3 ≤ matrixInProof_240 nd z (𝔟.algebraicIndependentAlgebraic limInProof_3) + matrixInProof_240 nd z (𝔟.degreeOfLeN limInProof_3) := by
  have I := intervalIntegrableGtMatrix_5 nd z
  simp only [matrixIdentity_775 nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ => ?_
  simpa only [dataEqMatrix] using (dataInProof inj _ _ fun v => stepIdentityCeilIntCast (hz v) hθ).addBound_203 h h'

theorem finLeOfTendstoOfTendstoLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).LowStepFtopData R)
    (hz' : ∀ v, (d.mapFiltration (z v)).LowStepFtopData R) (h : 𝔟.HasFiniteDegree) :
    matrixInProof_240 nd z 𝔟 ≤ matrixInProof_240 nd (fun v => d.mapFiltration (z v)) (𝔟.valueNonnegPolynomialLe d) := by
  rw [matrixIdentity_775, matrixIdentity_775]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrableGtMatrix_5 _ _ _)
    (intervalIntegrableGtMatrix_5 _ _ _) fun θ hθ => ?_
  simpa only [dataEqMatrix] using (dataInProof inj _ _ fun v => stepIdentityCeilIntCast (hz v) hθ).finLeOfTendstoOfTendstoLe d
    (dataInProof inj _ _ fun v => stepIdentityCeilIntCast (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : Frobenius K)

omit [Infinite K] in
theorem oneIdentity_54 : Λ.Q 0 = 1 := by simp [Frobenius.Q]
omit [Infinite K] in
theorem addEqMul_6 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [Frobenius.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem injectiveInProof_24 (f : ℕ) : Function.Injective (Λ.down f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

def onePoint (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v ∈ N, 𝔟.submonoidEndSupportMonomial Λ f v (z v) - 𝔟.degree / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem OnePointInjInjectiveData.matrixIdentity_690 (hN : OnePointInjInjectiveData N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) :
    onePoint Λ N z f 𝔟 = matrixInProof_240 (Λ.down f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [onePoint, matrixInProof_240, SaturatedFamily.submonoidEndSupportMonomial, sub_div, Finset.sum_div, hN.supportEqHeight]
  rfl

theorem addBound_137 (hz : ∀ v, (z v).LowStepFtopData R) (f : ℕ) (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    onePoint Λ N z f 𝔟 + onePoint Λ N z f limInProof_3 ≤ onePoint Λ N z f (𝔟.algebraicIndependentAlgebraic limInProof_3) + onePoint Λ N z f (𝔟.degreeOfLeN limInProof_3) := by
  have hE := cardGtEquivFin N
  simp only [hE.matrixIdentity_690 Λ z f, ← add_div]
  gcongr ?_ / _
  exact addBound_203 ((injectiveInProof_24 Λ f).comp hE.inj) (fun _ => (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem lowBotIdentity {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') {y : M.F} (h : y.LowStepFtopData R) : (d.mapFiltration y).LowStepFtopData R :=
  ⟨fun a ha => (congrArg (d.app Unit) (h.low a ha)).trans (d.app_top Unit),
    fun a ha => (congrArg (d.app Unit) (h.high a ha)).trans d.subEqBot_9⟩

theorem matrixIdentityDivLeDivOfNonnegLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (hz : ∀ v, (z v).LowStepFtopData R) (f : ℕ) (h : 𝔟.HasFiniteDegree) :
    onePoint Λ N z f 𝔟 ≤ onePoint Λ N (fun v => d.mapFiltration (z v)) f (𝔟.valueNonnegPolynomialLe d) := by
  have hE := cardGtEquivFin N
  rw [hE.matrixIdentity_690 Λ z f, hE.matrixIdentity_690 Λ _ f]
  gcongr
  simpa only [FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2] using finLeOfTendstoOfTendstoLe d ((injectiveInProof_24 Λ f).comp hE.inj)
    (fun _ => (hz _).smul (Λ.Q f)) (fun _ => lowBotIdentity d ((hz _).smul (Λ.Q f))) h

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework
