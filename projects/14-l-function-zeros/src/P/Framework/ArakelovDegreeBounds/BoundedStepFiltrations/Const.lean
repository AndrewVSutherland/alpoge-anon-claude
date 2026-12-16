module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace BinaryForms.IsIntegerStepWithin
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z : M.F} {r r' : ℕ}

theorem existsComputableEffectiveCase (h : IsIntegerStepWithin z r) : z.LowStepFtopData r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem lowLeRfl (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.LowStepFtopData r) : IsIntegerStepWithin z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (by linarith)⟩
theorem lamInProof_2 (h : IsIntegerStepWithin z r) (le : r ≤ r') : IsIntegerStepWithin z r' :=
  h.mono le
theorem stepEqIoc (h : IsIntegerStepWithin z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.existsComputableEffectiveCase
  simpa using integralEqIoc (f := fun a => χ (z.step a)) one_pos (r := r)
    (fun a => by simp [← h.1 a]) (fun a ha => by simp [hW.low a (by simpa using ha), h₁])
    fun a ha => by simp [hW.high a (by simpa using ha), h₀]
theorem castAddBox {y : M.F} (hy : IsIntegerStepWithin y r) (hz : IsIntegerStepWithin z r') : IsIntegerStepWithin (y ⊞₂ z) (r + r') :=
  hy.box hz
end BinaryForms.IsIntegerStepWithin

namespace ArithmeticGaussianGeometry.SubmoduleSubmoduleConditionCondition_2
variable {A : ArithmeticGaussianGeometry} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem lamInProof_2 (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (le : c ≤ c') : A.SubmoduleSubmoduleConditionCondition_2 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.lamInProof_2 (by gcongr)⟩
theorem box (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c' z) :
    A.SubmoduleSubmoduleConditionCondition_2 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, by rw [add_mul]; exact (hy J).2.castAddBox (hz J).2⟩
private theorem mapTopMapBot {w : A.M.F} {r : ℕ} (h : BinaryForms.IsIntegerStepWithin w r) (g : renamingGroup MixedAlphabetIndex) :
    BinaryForms.IsIntegerStepWithin (A.toGaussianGeometry.actFiltration g w) r := by
  have e b := congrArg (L2Filtration.step · b) (A.toGaussianGeometry.existsFilter g)
  refine ⟨fun a => by simp only [GaussianGeometry.stepEqAct, ← h.1 a], ?_, ?_⟩
  · simpa [GaussianGeometry.stepEqAct, L2Filtration.stepEqBot, h.2.1] using e 0
  · simpa [GaussianGeometry.stepEqAct, L2Filtration.stepEqBot, h.2.2] using e 1
theorem valuationStrictBound (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (g : ℕ → renamingGroup MixedAlphabetIndex) :
    A.SubmoduleSubmoduleConditionCondition_2 lam c fun J => A.toGaussianGeometry.actFiltration (g J) (y J) :=
  fun J => ⟨(hy J).1.valuationStrictBound _, mapTopMapBot (hy J).2 _⟩
theorem const (A : ArithmeticGaussianGeometry) (lam : ℕ → ℕ) : A.SubmoduleSubmoduleConditionCondition_2 lam 1 fun J => L2Filtration.const (lam J) := fun J =>
  ⟨by simpa [L2Filtration.natAbsEqConst] using IsFiniteStepGenerated.aevalIff.natAbsInProof (A := A) (lam J : ℝ),
    by simpa [L2Filtration.natAbsEqConst] using BinaryForms.IsIntegerStepWithin.aevalIff.natAbsInProof (lam J : ℤ)⟩
theorem existsComputableEffectiveCase (h : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).LowStepFtopData c := by
  refine ((h J).2.existsComputableEffectiveCase.smul _).mono ?_
  rcases eq_or_ne (lam J : ℝ) 0 with h0 | h0 <;> simp [h0, mul_comm (c : ℝ)]
end ArithmeticGaussianGeometry.SubmoduleSubmoduleConditionCondition_2

theorem L2Filtration.stepIdentity_33 {L : Type*} [CompleteRankLattice L] {n : ℕ} (hn : n ≠ 0) (y : L2Filtration L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  simp [L2Filtration.stepBoundInProof, hn]
end ArithmeticProofFramework
