import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.OfFnLinearIsometry
import P.ShafarevichVarieties.PeriodMaps.LinesCompAdd
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace hDataConditionGt_2
theorem submoduleEqTop {Ψ toAffinePoint_50 : ℂ → ℝ} {t₀ : ℂ} {κ : ℝ} (h : AnalyticAtExpCondition Ψ t₀ κ) (e : ∀ᶠ t in 𝓝 t₀, Ψ t = toAffinePoint_50 t) : AnalyticAtExpCondition toAffinePoint_50 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  exact ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun _ h => h.1.trans_eq h.2⟩
theorem valuationLtOne {k m : ℕ} (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier) (u : Fin m → EuclideanSpace ℂ (Fin k)) :
    matrixGram (fun a => ι (u a)) = matrixGram u :=
  congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.det.re) (Matrix.ext fun _ _ => ι.inner_map_map _ _)
end hDataConditionGt_2

open hDataConditionGtPolynomialIdentity hDataConditionGt_2 in
theorem dataConditionGt_2 : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.algebraMapMemEval J D.ϑ ∧ submoduleResidueField.first J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy j m v z pos w => ?_, fun p U G G' P hc y hy n0 w => ?_⟩
  all_goals
    obtain ⟨k, O, θ, x, derivationGtGt, hi, h⟩ := o.ContainsSpecialLinearCardCondition_8 σ J J' D hD p U G G' P hc y hy
    obtain ⟨-, -, ι, hι⟩ := h y derivationGtGt
  · have e0 : y + (0 : ℂ) • w = y := by simp
    simp only [hι, valuationLtOne] at pos
    refine submoduleEqTop (o.C2Impl _ _ k O θ _ (o.C1 _ _ k O θ _ hi).1 m (fun t => y + t • w) 0
      (fun a t => (List.ofFn fun i => θ t (v a i)).prod *ᵥ x t) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (by simpa only [e0] using derivationGtGt) (fun a => ⟨hDataConditionGtPolynomialIdentity.gen θ x _ j (v a), fun v₀ => ?_⟩) (by simpa only [e0] using pos))
      ((hMap_33.isOpenMemTarget hi.isOpen derivationGtGt w).mono fun t ht => ?_)
    · have q := z a v₀
      rw [hι, succImpl] at q
      simp only [e0]
      exact congrArg WithLp.ofLp (ι.injective (q.trans (map_zero ι).symm))
    · obtain ⟨-, -, ι, hι⟩ := h _ ht
      simp only [hι, valuationLtOne]
  · have x0 : x y ≠ 0 := fun e => n0 (by
      rw [hι, aevalIff, e]
      exact map_zero ι)
    have s := o.hMap_75 _ _ k O θ _ hi y derivationGtGt x rfl x0 w
    rw [hι, hι, succImpl, aevalIff, aevalIff, LinearIsometry.norm_map, LinearIsometry.norm_map, ← instValuationSubringMax, ← instValuationSubringMax]
    refine submoduleEqTop s ((hMap_33.isOpenMemTarget hi.isOpen derivationGtGt w).mono fun t ht => ?_)
    obtain ⟨-, -, ι, hι⟩ := h _ ht
    simp only [hι, aevalIff, LinearIsometry.norm_map, instValuationSubringMax]

end ProjectiveVarieties.Hodge
