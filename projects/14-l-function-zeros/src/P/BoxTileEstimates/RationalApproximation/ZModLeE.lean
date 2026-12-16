module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.DistSmulCoreTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FullImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem zModLeE {sc : UltrafilterTendstoAtTopRepData} {τ' e : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hE : ∀ P, Eqv (yp P))
    (h : ArithmeticSearchHeightsCondition sc τ' y yp e) :
    sc.ω.EvalGtNcardCondition e fun P => ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → ∀ E : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      (∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.reduceFiltration P (y.Y X)) ((w.core P).evalEqZero_2 (yp P E)) ≤ e := by
  classical
  obtain ⟨xNeZeroIsHomogeneousXNotMem, hClosedBallMembership, -⟩ := isRatLeSqrt (∀ α, ZMod (q α)) (Z := fun _ : MixedSampleSpace => ()) ⟨∅, fun _ _ _ => rfl⟩
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (h xNeZeroIsHomogeneousXNotMem hClosedBallMembership) le_rfl fun P _ hP => ?_
  intro X hX E squarefreeInProof_10 hτ
  obtain ⟨g, rfl⟩ := IsUniformLocal.conj hClosedBallMembership hX
  have hE0 : IsUniformLocal (moveVar g⁻¹ E) := squarefreeInProof_10.locInProof g⁻¹
  have inlInProof_57 : ∀ α, eventProbability (fun o => moveVar g⁻¹ E o α ≠ submoduleInProof_2 _ (fun o' => ((xNeZeroIsHomogeneousXNotMem o' α).val : ℤ)) o) ≤ τ' := by
    intro α
    have hA : Loc fun o => E o α ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (fun o' => ((moveVar g xNeZeroIsHomogeneousXNotMem o' α).val : ℤ)) o := by
      refine Loc.rootSharpMordellConjecture (Loc.evalEqZero squarefreeInProof_10.1 hX.1) fun o o' ho => ?_
      simp only [Prod.mk.injEq] at ho
      simp only [submoduleInProof_2, ho.1, ho.2]
    have e : (fun o => moveVar g⁻¹ E o α ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (fun o' => ((xNeZeroIsHomogeneousXNotMem o' α).val : ℤ)) o) =
        moveVar g⁻¹ (fun o => E o α ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (fun o' => ((moveVar g xNeZeroIsHomogeneousXNotMem o' α).val : ℤ)) o) := by
      conv_lhs => rw [← ILeSqrtOfSqLeTheory.eIdentity g xNeZeroIsHomogeneousXNotMem]
      rfl
    rw [e, locIdentity_2 _ hA]
    exact hτ α
  have key := hP (moveVar g⁻¹ E) hE0 inlInProof_57
  have hy : y.Y (moveVar g xNeZeroIsHomogeneousXNotMem) = g • y.Y xNeZeroIsHomogeneousXNotMem := (y.eqv g xNeZeroIsHomogeneousXNotMem hClosedBallMembership).symm
  have hyp : yp P E = g • yp P (moveVar g⁻¹ E) := by
    rw [hE P g _ hE0, ← ILeSqrtOfSqLeTheory.locIdentity_4, mul_inv_cancel, ILeSqrtOfSqLeTheory.locEqZ_2]
  rw [hy, hyp, Core.submoduleLocEq, resIdentity_7, _root_.dist_smul]
  exact key

end ArtinLSeries.FullImpl.DistSmulCoreTheory
