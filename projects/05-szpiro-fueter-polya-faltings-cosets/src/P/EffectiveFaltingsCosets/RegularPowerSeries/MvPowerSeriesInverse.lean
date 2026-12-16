module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.MvPowerSeriesHf

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem RegAt.mprInProof {m : Type} (s : Finset m) {f : m → MvPowerSeries T F}
    (hf : ∀ i ∈ s, RegAt x w (f i)) : RegAt x w (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (subalgebraMvPowerSeries x w) hf

variable {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m (MvPowerSeries T F)}

private theorem toRingHomEqM (hM : ∀ i j, RegAt x w (M i j)) :
    ∃ N : Matrix m m (subalgebraMvPowerSeries x w),
      (subalgebraMvPowerSeries x w).val.toRingHom.mapMatrix N = M :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

theorem RegAt.det (hM : ∀ i j, RegAt x w (M i j)) : RegAt x w M.det := by
  obtain ⟨N, rfl⟩ := toRingHomEqM hM
  rw [← RingHom.map_det]
  exact N.det.2

theorem isUnitDet_9 (h : MvPowerSeries.constantCoeff M.det ≠ 0) :
    IsUnit M.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem RegAt.regAt_3 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hM : ∀ i j, RegAt x w (M i j)) (h : MvPowerSeries.constantCoeff M.det ≠ 0) (i j : m) :
    RegAt x w (M⁻¹ i j) := by
  have hinv : Ring.inverse M.det = M.det⁻¹ := by
    rw [← mul_one (Ring.inverse M.det), ← MvPowerSeries.mul_inv_cancel _ h, ← mul_assoc,
      Ring.inverse_mul_cancel _ (isUnitDet_9 h), one_mul]
  have hadj : RegAt x w (M.adjugate i j) := by
    obtain ⟨N, rfl⟩ := toRingHomEqM hM
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact ((RegAt.det hM).fderivIdentity hw0 h).mul hadj

end Corollaries.GeneratedCotangent
