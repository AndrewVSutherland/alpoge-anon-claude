module
public import P.ResidueConePoints.ProjectiveLinePoints.InrZMOD
import P.ResidueConePoints.CoordinateUpdates.ConeLeMatrix2
import P.ResidueConePoints.DigitShiftInvariance.ConeCarrier
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.GaloisReductionEstimates.EquivariantFamilies.MatrixDerivationCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem distLeMatrix_9 (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20)
    (E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) :
    dist (fibZMod p N (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.lNeCard S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * matrixInProof_20 * T := by
  have hNeInProof : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, coneSubmoduleZMod S n b E none (some (.inr j)) s = Cone.lNeCard S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold coneSubmoduleZMod submoduleZMod_3
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (hMatrixBound m μ h0).2
  have eNNRealOfReal_11 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v hvImpl h => hOnePointNotMemN (h ▸ hvImpl)
  have hZImpl : Indep (fun ω α => E α ω) (fun _ : MixedSampleSpace => ()) := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.indepGt hE.1
  have hy : ∀ v ∈ N, IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _
  have hL : ∀ r, fibZMod p N (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) r =
      fibZMod p N (fun v => Cone.lNeCard S n b (fun ω => Function.update
        (fun α => E α ω) none (onePointZMod (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.memMapInvFunEq N r fun v hvImpl => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd hvImpl hOnePointNotMemN
    | coe w =>
      rw [ArithmeticProofFramework.RadialMetricAction.boxEqTop]
      show coneSubmoduleZMod S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.toNNRealInProof_6 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have hSLeUniv : fibZMod p N (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.lNeCard S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.HunivSwapApplyRightTheory.updateEqCard_3 S hW hb hNeInProof hac hk hd eNNRealOfReal_11 hE hZImpl hy).trans ?_
    rw [ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.valueEqZero_38, ArithmeticProofFramework.RadialMetricAction.boxEqTop]
  have hA : ∀ β, MeasurableCondition n (A' β) := measurableConditionUpdate hW hb hNeInProof hk hsupp hac hd
  have hU : IsUniformLocal fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.HunivSwapApplyRightTheory.equivGt_2 hE _ _
  have key := Cone.distEqCone S hA hb hU
  have hsh := coneLeMatrix_3 hW hT hn hb hNeInProof hk hhi hac hMatrixBound hlo hlh
  rw [hSLeUniv, ArithmeticProofFramework.RadialMetricAction.distIdentity, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.lNeCard S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.lNeCard S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at hsh
  exact hsh

end ZeroFreeHalfPlane.Field
