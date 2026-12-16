module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctElim
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Bound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
open AnalyticOnNhdBallMapsToKroneckerData
variable (A : ArithmeticGaussianGeometry) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]


def SubElimCondition_2 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.stepSubspaces) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.SubNilIsEmptyNilCases (ι ⊕ μ) (directSumSubspace S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.binEntropyInProof U a₀ ≤ y' ∧
        A.SubNilIsEmptyNilCases (Fin n ⊕ μ) (directSumSubspace (BinaryForms.piSubspace U) S') (Sum.elim a₀ a') 0 X' y'

def SubSupportMonomialCondition (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.stepSubspaces) ∧
    A.SubNilIsEmptyNilCases (ι ⊕ Fin n) (directSumSubspace S (BinaryForms.piSubspace U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.binEntropyInProof U a)

variable {A}
private theorem iffHcEquivFin {S : A.M.Sub ι} {B : ℝ} : A.SubElimCondition_2 S B ↔ A.SubElimCondition S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (AbsoluteValueCastCondition.left (b := a₀ ∘ e.symm) e
      (AnalyticOnNhdBallMapsToKroneckerData.sIdentityEq_2 e U) fun i => congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := sumCompBinEntropyEq (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

private theorem equivFinHc {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.stepSubspaces)
    (hc : A.SubNilIsEmptyNilCases (ι ⊕ μ) (directSumSubspace S (BinaryForms.piSubspace U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.binEntropyInProof U a) : A.SubSupportMonomialCondition S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ => hU _, hc.reindexImpl ((Equiv.refl ι).sumCongr e)
    (by rw [AnalyticOnNhdBallMapsToKroneckerData.sumCongrIdentity, AnalyticOnNhdBallMapsToKroneckerData.equivEqS, AnalyticOnNhdBallMapsToKroneckerData.sIdentityEq_2]) (by simp), ?_⟩
  rw [sumCompBinEntropyEq]
  exact (em (X = ∞)).imp_right hs

theorem existsImpSub {S : A.M.Sub ι} (h : A.IsStepGenerated S) : ∃ B, A.SubElimCondition_2 S B :=
  (existsPolynomialIdentityEvalDistinct h).imp fun _ => iffHcEquivFin.2

theorem SubElimCondition_2.le {S : A.M.Sub ι} {B : ℝ} (h : A.SubElimCondition_2 S B) (n : ℕ) {s : ℝ}
    (hs : A.SubSupportMonomialCondition (existsMatrixDiagonal n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((iffHcEquivFin.1 h).existsMatrixDiagonal n).bound hU hc
  exact hs.elim (absurd · hX) fun hs => by linarith

theorem summableFinrankNe (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.globalImageDefectENNReal t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := existsPolynomialIdentityEvalDistinct h
  obtain ⟨B', hB'⟩ := hB.evalDistinct (g := Matrix.fromRows t 1) fun v w hvw => by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [Matrix.fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (Matrix.one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.primesENNRealDistinct (primesENNRealBound t S)

variable {α s s' : ℝ}
theorem SubSupportMonomialCondition.mono {S : A.M.Sub ι} (h : A.SubSupportMonomialCondition S α s) (hs : s' ≤ s) :
    A.SubSupportMonomialCondition S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem SubSupportMonomialCondition.cardLeFactorial {S : A.M.Sub ι} (h : A.SubSupportMonomialCondition S α s) (e : ι ≃ κ) :
    A.SubSupportMonomialCondition (reindexSubspace e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.reindexImpl (e.sumCongr (Equiv.refl _))
    (by rw [AnalyticOnNhdBallMapsToKroneckerData.sumCongrIdentity, AnalyticOnNhdBallMapsToKroneckerData.equivEqS]) (by simp), h⟩

theorem SubSupportMonomialCondition.mulGt_3 (S : A.M.Sub ι) (α : ℝ) : A.SubSupportMonomialCondition S α (α * FiniteMassSubmoduleSystem.rank S) := by
  obtain ⟨X, hc⟩ := SubNilIsEmptyNilCases.mulGt_3 S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j => j.elim0, hc.reindexImpl
    (Equiv.sumEmpty ι (Fin 0)).symm (AnalyticOnNhdBallMapsToKroneckerData.sIdentity_14 AnalyticOnNhdBallMapsToKroneckerData.equivEqS_2) fun _ => rfl, .inr ?_⟩
  rw [binEntropyEqZero]
  linarith [ENNReal.toReal_nonneg (a := X)]

theorem SubSupportMonomialCondition.primesENNRealLeX {S : A.M.Sub (ι ⊕ κ)} (h' : A.SubSupportMonomialCondition (flat S) α s')
    (h : A.SubSupportMonomialCondition (firstProjection S) α s) :
    A.SubSupportMonomialCondition S α (s + s' + (A.globalImageDefectENNReal (projLeftMatrix ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, hcImpl⟩ := SubNilIsEmptyNilCases.addLeX hc' hc
  rw [← AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5, Sum.elim_lam_const_lam_const] at hcImpl
  refine equivFinHc (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) hcImpl
    fun hfin => ?_
  obtain ⟨h12, h0⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h12
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h12 h0, ENNReal.toReal_add h1 h2] at this
  rw [elimEqAdd_2]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

theorem SubSupportMonomialCondition.evalDistinctElim {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.SubSupportMonomialCondition (rationalImage g S) β s) :
    A.SubSupportMonomialCondition S α (s + (A.globalImageDefectENNReal g S).toReal - logRowSupportCost g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := SubNilIsEmptyNilCases.evalDistinctElim (a := fun _ => α) (b := fun _ => β) hg hab hc
  refine equivFinHc (U := Sum.elim (fun _ : κ => ⊥) U) (a := Sum.elim (fun _ => β) a)
    (Sum.forall.2 ⟨fun _ => A.subMembership_3, hU⟩) (hc'.reindexImpl (Equiv.sumAssoc ι κ (Fin n))
      (by rw [AnalyticOnNhdBallMapsToKroneckerData.equivIdentity_6, AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5, AnalyticOnNhdBallMapsToKroneckerData.subEqBot_6]) (by simp))
    fun hfin => ?_
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h0 h1] at this
  rw [elimEqAdd_2, binEntropyEqZero_2]
  linarith [hs.resolve_left h0]

theorem SubSupportMonomialCondition.indepFunGt {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.stepSubspaces)
    (h : A.SubSupportMonomialCondition (directSumSubspace S (BinaryForms.piSubspace U)) α s) :
    A.SubSupportMonomialCondition S α (s - A.binEntropyInProof U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine equivFinHc (U := Sum.elim U V) (a := Sum.elim (fun _ => α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.reindexImpl (Equiv.sumAssoc ι μ (Fin n)) (by rw [AnalyticOnNhdBallMapsToKroneckerData.equivIdentity_6, AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5])
      (by simp)) fun hfin => ?_
  rw [elimEqAdd_2]
  linarith [hs.resolve_left hfin]

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
