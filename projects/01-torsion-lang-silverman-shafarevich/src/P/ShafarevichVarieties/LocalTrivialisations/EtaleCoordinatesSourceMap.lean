import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.LocalTrivialisations.OpenPartialHomeomorphEqTarget

noncomputable section
open Filter Topology
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

theorem etaleCoordinatesSourceMap_2 : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition := by
  intro _ n a Z Γ Y π Ω v
  have ex : ∀ (c : EtaleCoordinates n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ mvPolynomialInProof_6 π c' c := fun c y m => IsOpenConvexCondition.intermediateFieldEqTrdeg (v.chartImpl y) (mem_chart_source _ y) m
  have fb := fun x => IsOpenConvexCondition.ringHomBound (π := π) (x := x) v.inrGt_2.1 (v.inrGt_2.2 x).1 (fun y e => (v.pow y).trans (congrArg Γ e)) (v.bij x)
  have ho : ∀ c' (c : EtaleCoordinates n Z.M), mvPolynomialInProof_6 π c' c → SourceChartAtCondition c → SourceChartAtCondition c' := fun c' c h k y₀ y m => by
    obtain ⟨p, q⟩ := k (π y₀) (π y) ⟨(h y m.1).1, (v.chartImpl y₀ y m.2).1⟩
    rw [← (h y m.1).2] at p
    rw [← (v.chartImpl y₀ y m.2).2] at q
    exact ⟨p.congr_of_eventuallyEq (IsOpenConvexCondition.idealIdentity_6 h (v.chartImpl y₀) m.1 m.2), q.congr_of_eventuallyEq (IsOpenConvexCondition.idealIdentity_6 (v.chartImpl y₀) h m.2 m.1)⟩
  have tg : ∀ c' (c : EtaleCoordinates n Z.M), mvPolynomialInProof_6 π c' c → ∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ chartAtInProof c' z = chartAtInProof c z := fun c' c h z m => by
    obtain ⟨p, q⟩ := IsOpenConvexCondition.yMemTarget h m
    have a1 := (IsOpenConvexCondition.idealIdentity_6 h (v.chartImpl _) (c'.map_target m) (mem_chart_source _ _)).fderiv_eq (𝕜 := ℝ)
    have a2 := (IsOpenConvexCondition.idealIdentity_6 (v.chartImpl _) h (mem_chart_source _ _) (c'.map_target m)).fderiv_eq (𝕜 := ℝ)
    rw [c'.right_inv m] at a1
    refine ⟨p, q, ?_, ?_⟩
    · rw [toP, toP, ← q]
      exact a1
    · rw [chartAtInProof, chartAtInProof, ← q, ← (v.chartImpl _ _ (mem_chart_source _ (c'.symm z))).2]
      exact a2
  have nb : ∀ (c' : EtaleCoordinates n Y.M), ∀ y ∈ c'.source, ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target := fun c' y m => c'.open_target.mem_nhds (c'.map_source m)
  have li : ∀ c' (c : EtaleCoordinates n Z.M), mvPolynomialInProof_6 π c' c → ∀ μ W W', ∀ y ∈ c'.source, W' =ᶠ[𝓝 (c' y)] W → AbsoluteValueCastCondition μ c W (π y) → AbsoluteValueCastCondition (μ ∘ π) c' W' y := fun c' c h μ W W' y m e k => by
    refine ⟨ho c' c h k.1, m, ?_⟩
    have w := k.2.2
    rw [← (h y m).2] at w
    filter_upwards [w, nb c' y m, e.eventuallyEq_nhds] with z p q r
    obtain ⟨-, t1, t2, t3Impl⟩ := tg c' c h z q
    refine ⟨p.1.congr_of_eventuallyEq r, ?_⟩
    rw [r.fderiv_eq, ← p.2, chartAtToP, chartAtToP, t2, t3Impl, Function.comp_apply, t1]
  refine ⟨continuous_iff_continuousAt.2 fun y => IsOpenConvexCondition.mvPolynomialEqSubtype (v.chartImpl y) (mem_chart_source _ y), fun x => (fb x).elim fun f p => ⟨f ⟨0, v.inrGt_2.1⟩, p.1 (Set.mem_univ _)⟩, ex,
    fun c' c h => ⟨ho c' c h, tg c' c h, fun μ W y m => li c' c h μ W W y m EventuallyEq.rfl⟩, fun μ => ⟨fun k y => ?_, fun ⟨w, k⟩ => ⟨w ∘ π, fun y => ?_⟩, fun k y => ?_⟩,
    fun c x m => IsOpenConvexCondition.openPartialHomeomorphEqTarget fb (ex c) m⟩
  · obtain ⟨c, W, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    exact ⟨c', W, li c' c h μ W W y m EventuallyEq.rfl p⟩
  · obtain ⟨c, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    refine ⟨c', li c' c h μ _ _ y m ((nb c' y m).mono fun z q => ?_) p⟩
    obtain ⟨-, t1, -, t3Impl⟩ := tg c' c h z q
    rw [chartAtEtaleCoordinates, chartAtEtaleCoordinates, t3Impl, Function.comp_apply, t1]
  · obtain ⟨c, W, θ, φ, p, q, r⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    have e : ∀ᶠ z in 𝓝 (c' y), pullToP Y.g c' z = pullToP Z.g c z := (nb c' y m).mono fun z u => by
      obtain ⟨-, t1, t2, -⟩ := tg c' c h z u
      rw [pullToP, pullToP, t2, v.g, t1]
    rw [← (h y m).2] at q r
    refine ⟨c', W, θ, φ, li c' c h μ W W y m EventuallyEq.rfl p, (e.and q).mono fun z u => ?_, (e.and r).mono fun z u => ?_⟩
    · rw [u.1]
      exact u.2
    · rw [u.1]
      exact u.2

end ProjectiveVarieties.Hodge
