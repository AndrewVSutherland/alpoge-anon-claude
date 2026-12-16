import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.RangeSToSubsemiringTheory

variable {R : Type} [CommRing R]

def subalgebraInProof_108 (R : Type) [CommRing R] : Subalgebra R R⸨X⸩ where
  toSubsemiring := (HahnSeries.ofPowerSeries ℤ R).rangeS
  algebraMap_mem' r := ⟨PowerSeries.C r, by
    rw [GenusImpl.algebraMapEqHahnSeries, HahnSeries.ofPowerSeries_C]; rfl⟩

theorem subalgebraIffCoeff {y : R⸨X⸩} : y ∈ subalgebraInProof_108 R ↔ ∀ n < 0, y.coeff n = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  · intro hy
    refine ⟨PowerSeries.mk fun m => y.coeff m, ?_⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (hy n h).symm
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega

private lemma powerSeriesIdentity_45 (p : PowerSeries R) : ((p : PowerSeries R) : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff p := by
  simp [PowerSeries.coeff_coe]

private lemma yIdentity_66 {y : R⸨X⸩} (hy : y ∈ subalgebraInProof_108 R) : ∃ p : PowerSeries R, (p : R⸨X⸩) = y := hy

theorem coeffIdentity_92 {x y : R⸨X⸩} (hx : x ∈ subalgebraInProof_108 R) (hy : y ∈ subalgebraInProof_108 R) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p, rfl⟩ := yIdentity_66 hx
  obtain ⟨q, rfl⟩ := yIdentity_66 hy
  rw [← PowerSeries.coe_mul, powerSeriesIdentity_45, powerSeriesIdentity_45, powerSeriesIdentity_45, map_mul]

private lemma aevalIdentity_159 {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    aeval (fun i => ((p i : PowerSeries R) : R⸨X⸩)) P = ((aeval p P : PowerSeries R) : R⸨X⸩) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private lemma powerSeriesEqV {σ : Type} {v : σ → R⸨X⸩} (hvImpl : ∀ i, v i ∈ subalgebraInProof_108 R) :
    ∃ p : σ → PowerSeries R, (fun i => ((p i : PowerSeries R) : R⸨X⸩)) = v := by
  choose p hp using fun i => yIdentity_66 (hvImpl i)
  exact ⟨p, funext hp⟩

theorem aevalMemSubalgebra {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (hvImpl : ∀ i, v i ∈ subalgebraInProof_108 R) : aeval v P ∈ subalgebraInProof_108 R := by
  obtain ⟨p, rfl⟩ := powerSeriesEqV hvImpl
  rw [aevalIdentity_159]
  exact ⟨_, rfl⟩

theorem aevalEqEval_28 {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (hvImpl : ∀ i, v i ∈ subalgebraInProof_108 R) : (aeval v P).coeff 0 = eval (fun i => (v i).coeff 0) P := by
  obtain ⟨p, rfl⟩ := powerSeriesEqV hvImpl
  simp only [aevalIdentity_159, powerSeriesIdentity_45]
  rw [aeval_def, MvPolynomial.eval₂_comp_left, eval]
  have h : PowerSeries.constantCoeff.comp (algebraMap R (PowerSeries R)) = RingHom.id R :=
    RingHom.ext fun r => by simp
  rw [h]
  rfl

theorem mulEqOne_51 {y : R⸨X⸩} (hy : y ∈ subalgebraInProof_108 R)
    (h : IsUnit (y.coeff 0)) : ∃ z ∈ subalgebraInProof_108 R, y * z = 1 := by
  obtain ⟨p, rfl⟩ := yIdentity_66 hy
  rw [powerSeriesIdentity_45] at h
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_mul, ← hu, Units.mul_inv, map_one]

end Arithmetic.MilnorWood.PlaneCurves.RangeSToSubsemiringTheory
