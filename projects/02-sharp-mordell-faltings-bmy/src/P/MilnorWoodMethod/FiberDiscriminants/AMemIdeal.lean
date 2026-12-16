import P.MilnorWoodMethod.HolomorphicFormNorms.Forms
import P.MilnorWoodMethod.LaurentPlaneModels.NormStrictBound
import P.MilnorWoodMethod.FiberDiscriminants.PtsLeK
import P.MilnorWoodMethod.GenericSimpleBranching.CountEqLinearMap

noncomputable section

open Set Filter Topology
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm
open PointedCurveAlgebra

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A}

theorem valueEqZero_533 (hb : BijectiveOfRealCondition φ b) (hk : 0 < k)
    (logHeightLeFinrank : ∀ᶠ T in cofinite, (pts φ T).ncard = k) {β : ℂ}
    (h : ∀ y, Tendsto (fun T => ∑ᶠ x ∈ pts φ T, x y * x a) (𝓝[≠] β) (𝓝 0)) : ∀ x ∈ pts φ β, x a = 0 := by
  intro x hx
  by_contra hxa
  have hβ := hb.pts_2 β
  obtain ⟨y, hy, hy'⟩ := existsInductionOnEmpty (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  set v : A := algebraMap ℂ A (x a)⁻¹ * y with hvImpl
  have h₁ : x (v * a) = 1 := by simp [hvImpl, hy, hxa]
  have h₀ : ∀ q ∈ pts φ β, 0 ≤ (q (v * a)).re := fun q hq => by
    rcases eq_or_ne q x with rfl | hNeInProof
    · simp [h₁]
    · simp [hvImpl, hy' q ⟨hq, hNeInProof⟩]
  have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
  have hreImpl : ∀ w q : A →ₐ[ℂ] ℂ, ‖w (v * a) - q (v * a)‖ < 1 / (2 * k) →
      (q (v * a)).re ≤ (w v * w a).re + 1 / (2 * k) := fun w q hw => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [Complex.sub_re, map_mul w] at this
    linarith
  obtain ⟨T, hT, hcard, hallImpl, hex⟩ := ((((Complex.continuous_re.tendsto 0).comp (h v)).eventually
    (eventually_lt_nhds (show (0 : ℂ).re < 1 / 2 by simp))).and ((logHeightLeFinrank.filter_mono (nhdsNE_le_cofinite β)).and
      (((hb.ptsStrictBound β (fun _ : Unit => v * a) hε).and
        (hb.normStrictBound_6 hk hβ hx (fun _ : Unit => v * a) hε)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w₀, hw₀, valuationAlgebraMap_5⟩ := hex hcard
  have hfin := hb.pts_2 T
  rw [Function.comp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.re_sum] at hT
  have hsum := Finset.single_le_sum (f := fun w : A →ₐ[ℂ] ℂ => (w v * w a).re + 1 / (2 * k)) (fun w hw => by
    obtain ⟨q, hq, hq'⟩ := hallImpl w (hfin.mem_toFinset.1 hw)
    exact (h₀ q hq).trans (hreImpl w q (hq' ()))) (hfin.mem_toFinset.2 hw₀)
  have honeImpl := hreImpl w₀ x (valuationAlgebraMap_5 ())
  rw [Finset.sum_add_distrib, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul,
    show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at hsum
  rw [h₁, Complex.one_re] at honeImpl
  linarith

theorem aMemIdeal_2 (hb : BijectiveOfRealCondition φ b) {β : ℂ} (h : ∀ x ∈ pts φ β, x a = 0) :
    a ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} hP => ?_
  obtain ⟨x, hx, rfl⟩ := hb.countEqLinearMap β P hP.2 (hP.1 (Ideal.mem_span_singleton_self _))
  exact h x hx

end Arithmetic.MilnorWood.FormsL2Norm
