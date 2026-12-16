import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
import P.ShafarevichVarieties.HolomorphicMaps.MapSourceEventuallyNhds
set_option autoImplicit false

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge
namespace hMap_61
variable {m n N : ℕ} {p : E n → E N} {τ : E m → E n} {q : E m → E N} {y : E m}

theorem sMemEval (h : AnalyticAtFderivCondition_2 p (τ y)) (hq : AnalyticAt ℂ q y) (q0 : q y ≠ 0) (algebraMapIdentity_3 : ContinuousAt τ y)
    (e : ∀ᶠ z in 𝓝 y, ∃ t : ℂ, q z = t • p (τ z)) :
    AnalyticAt ℂ τ y ∧ ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (injectiveNeSubmatrix.nz h)
  have c' : ContinuousAt (fun z => p (τ z) i) y := (continuous_apply i).continuousAt.comp (h.1.continuousAt.comp algebraMapIdentity_3)
  obtain ⟨r, hr⟩ : ∃ r : E m → ℂ, r = fun z => q z i / p (τ z) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y := hr ▸ ((continuous_apply i).continuousAt.comp hq.continuousAt).div c' hi
  have erImpl : ∀ᶠ z in 𝓝 y, r z • p (τ z) = q z := by
    filter_upwards [e, c'.eventually_ne hi] with z ⟨t, ht⟩ n0
    have : r z = t := by
      rw [hr]
      show q z i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have tendstoGtAtTop : r y ≠ 0 := fun z => q0 (by rw [← erImpl.self_of_nhds, z, zero_smul])
  have a := injectiveNeSubmatrix.lift (F := fun u : ℂ × E n => u.1 • p u.2) (g := fun z => (r z, τ z))
    (analyticAt_fst.smul (h.1.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk algebraMapIdentity_3) hq erImpl
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, (rc.eventually_ne tendstoGtAtTop).and (erImpl.mono fun _ => Eq.symm)⟩
  intro v hvImpl
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y, τ y))).smul
    (HasFDerivAt.comp (r y, τ y) (f := Prod.snd) h.1.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := h.2 v.1 (r y • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans hvImpl)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left tendstoGtAtTop)

open xNeZeroIsHomogeneousXNotMem in
theorem aevalNeElim (h : AnalyticAtFderivCondition_2 p (τ y)) (hq : AnalyticAt ℂ q y) (hτ : AnalyticAt ℂ τ y)
    (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) :
    AnalyticAt ℂ (fun z => evalEqZero_12 p (fun _ => q z) (τ z)) y := by
  have hp : AnalyticAt ℂ (fun z => p (τ z)) y := h.1.comp hτ
  let M : E m → FlipCondition n := fun z => Matrix.of fun j l => subringInProof_4 (p (τ y)) (p (τ z)) (natAbsEqFactorial p (τ y) l) (natAbsEqFactorial p (τ z) j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j =>
    contDiffAtGtSubring hp (nz h) (f := fun z => natAbsEqFactorial p (τ z) i) ((analyticAtInProof_15 h.1 i).comp hτ) _
  have d : (M y).det ≠ 0 := vandermondeGtDet h
  have a : ContDiffAt ℂ ω (fun z => (fun l => subringInProof_4 (p (τ y)) (p (τ z)) (natAbsEqFactorial p (τ y) l) (q z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (contDiffAtGt_5 hM d (b := fun z l => subringInProof_4 (p (τ y)) (p (τ z)) (natAbsEqFactorial p (τ y) l) (q z)) fun l => contDiffAtGtSubring hp (nz h) hq _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, hτ.continuousAt.eventually (xNeZeroIsHomogeneousXNotMem.ev h), (contDiffAtGtDet hM).continuousAt.eventually_ne d,
    (contDiffAtGtMatrix_3 (p (τ y)) hp).continuousAt.eventually_ne (matrixPos_6 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((zModMatrix d _ u).2 (funext fun l => ?_)).trans ((zModMatrix (vandermondeGtDet i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact subringIdentity_22 r _ _ c u
  · show matrixInProof_140 (p (τ z)) (q z) _ = _
    rw [e]
    exact subringIdentity_22 (matrixPos_6 (nz i)).ne' _ _ c u

end hMap_61

theorem continuousAtEventuallyNeMap : PosDefMatrixCondition → ConeIsCompactCondition → AnalyticAtContinuousAtCondition := fun _ _ _ _ _ _ _ _ _ h hq =>
  ⟨fun algebraMapIdentity_3 q0 e => hMap_61.sMemEval h hq q0 algebraMapIdentity_3 (((hq.continuousAt.eventually_ne q0).and e).mono fun _ a => injectiveNeSubmatrix.diagonalEqZero a.1 a.2),
    hMap_61.aevalNeElim h hq⟩

end ProjectiveVarieties.Hodge
