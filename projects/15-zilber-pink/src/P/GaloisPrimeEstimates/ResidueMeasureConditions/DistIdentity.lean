module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem DigitsCondition.locInProof {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : MixedSampleSpace → 𝓞 L} (h : w.DigitsCondition P n τ E V) (hV : Loc V) (g : mixedRenamingGroup) :
    w.DigitsCondition P n τ (moveVar g E) (moveVar g V) := by
  refine ⟨h.1.locInProof g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w.fractionRingAlgebraMap P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hJImpl⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := hJImpl fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω => ArithmeticProofFramework.ResidueGeometry.moveVar g E ω ≠ w.fractionRingAlgebraMap P n (ArithmeticProofFramework.ResidueGeometry.moveVar g V ω)) =
      ArithmeticProofFramework.ResidueGeometry.moveVar g (fun ω => E ω ≠ w.fractionRingAlgebraMap P n (V ω)) := rfl
  rw [e, locIdentity_2 g hA]
  exact h.2

private theorem polynomialIdentityIdentity_27 (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (g : mixedRenamingGroup) (y : w.W.M.F) :
    w.polynomialIdentity P (g • y) = g • w.polynomialIdentity P y := by
  simp only [PairMemDomUpperData.polynomialIdentity, dif_pos hP, SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof]
  refine L2Filtration.xEqY_3 (D := Set.univ) dense_univ fun a _ => ?_
  rw [L2Filtration.stepIdentity_2, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct,
    L2Filtration.stepIdentity_2]
  simp only [w.finrankBoundEqPolynomialIdentity]
  exact w.polynomialIdentityEqFinrankBound P (w.valuationCondition P hP) (w.ι P hP) g (y.step a)

theorem distIdentity_44 (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (g : mixedRenamingGroup) (y : w.W.M.F)
    {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight (P : ℕ) (aevalEqRange P γ)) {e : MixedSampleSpace → ZMod (P : ℕ)} (he : IsUniformLocal e) :
    dist (w.polynomialIdentity P (g • y)) (w.derivationInProof.indicatorIdentity P γ e) = dist (w.polynomialIdentity P y) (w.derivationInProof.indicatorIdentity P γ (moveVar g⁻¹ e)) := by
  have hb : g⁻¹ • w.derivationInProof.indicatorIdentity P γ e = w.derivationInProof.indicatorIdentity P γ (moveVar g⁻¹ e) := by
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.indicatorIdentity
    rw [← Core.submoduleLocEq, (w.derivationInProof.digits P).eqv _ hγ g⁻¹ e he]
  rw [polynomialIdentityIdentity_27 w P hP g y, ← smul_inv_smul g (w.derivationInProof.indicatorIdentity P γ e), hb]
  exact _root_.dist_smul g _ _

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
