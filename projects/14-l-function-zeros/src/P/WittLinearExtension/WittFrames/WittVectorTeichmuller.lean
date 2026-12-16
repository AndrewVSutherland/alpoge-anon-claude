module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArtinLSeries.WittLinearExtension

namespace ArithmeticAllDegreesFormCondition_3

variable {p : ℕ} [Fact p.Prime]

theorem zDivisibility {x : WittVectorSubfieldCarrier p} (hx : x.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ x := by
  have hkerImpl : x ∈ RingHom.ker (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hkerImpl

def subfieldInProof_84 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (ResidueGeometry.PrimeFieldClosure p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p)).unit

theorem subfieldEqCoeff {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (subfieldInProof_84 hu : ResidueGeometry.PrimeFieldClosure p) = u.coeff 0 := by
  simp [subfieldInProof_84, WittVector.constantCoeff_apply]

def wittVectorTeichmuller_4 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : WittVectorSubfieldCarrier p :=
  WittVector.teichmuller p (((subfieldInProof_84 hu)⁻¹ : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p) * u

theorem wittVectorEqU {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) :
    WittVector.teichmuller p (subfieldInProof_84 hu : ResidueGeometry.PrimeFieldClosure p) * wittVectorTeichmuller_4 hu = u := by
  rw [wittVectorTeichmuller_4, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem coeffEqOne_8 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (wittVectorTeichmuller_4 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittVectorTeichmuller_4, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← subfieldEqCoeff hu, Units.inv_mul]

theorem subDivisibility_6 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (p : WittVectorSubfieldCarrier p) ∣ wittVectorTeichmuller_4 hu - 1 := by
  apply zDivisibility
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, coeffEqOne_8, sub_self]

theorem isUnitInProof_36 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : IsUnit (wittVectorTeichmuller_4 hu) :=
  ((subfieldInProof_84 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem matrixDiagonal_2 {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittVectorSubfieldCarrier p}
    (hvImpl : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) : OrthonormalCondition (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, hvImpl, one_mul,
      WittVector.constantCoeff_apply]
  unfold OrthonormalCondition
  rw [hrows]
  exact hw

end ArithmeticAllDegreesFormCondition_3

open ArithmeticAllDegreesFormCondition_3 in
theorem subfieldMatrix : ArithmeticAllDegreesFormCondition_3 := by
  intro hNlt lamInProof_84 constantCoeffApply hOne p _ _ W n ζ ξ κ hn hp2 hex hdescInProof hT A σ _ _ _ Z w a u hZImpl hw hu
  classical
  set t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ := fun α => subfieldInProof_84 (hu α)
  set v : σ → WittVectorSubfieldCarrier p := fun α => wittVectorTeichmuller_4 (hu α)
  have hmat : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, wittVectorEqU]
  have matrixInProof_964 : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hIsUnitEqBy_2 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnitInProof_36 (hu α)
  rw [hmat, lamInProof_84 hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT _ a matrixInProof_964
      (fun E hE => constantCoeffApply hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT E a t hE) Z _ hZImpl
      (matrixDiagonal_2 (fun α => coeffEqOne_8 (hu α)) hw),
    lamInProof_84 hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT _ a hIsUnitEqBy_2
      (fun E hE => hOne hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT E a v hE fun α => subDivisibility_6 (hu α)) Z w hZImpl hw]

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
