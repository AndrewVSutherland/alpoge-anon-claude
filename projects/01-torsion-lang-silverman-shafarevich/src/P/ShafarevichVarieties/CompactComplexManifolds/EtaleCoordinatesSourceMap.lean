import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.FderivContDiffAt

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties.Hodge

theorem etaleCoordinatesSourceMap : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidEtaleCoordinatesCondition := by
  intro L cl n Z
  obtain ⟨h1, -, -, h3, -⟩ := cl n Z
  have h4 := fun (c c' : EtaleCoordinates n Z.M) (a : SourceChartAtCondition c) (b : SourceChartAtCondition c') => h3 c c' (h1 c a).1 (h1 c' b).1
  have G := L.EvalEvalCondition n
  have smImpl : ∀ c c' : EtaleCoordinates n Z.M, SourceChartAtCondition c → SourceChartAtCondition c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℂ ∞ (c' ∘ c.symm) (c x) := fun c c' a b x hx => by
    have o := c.isOpen_inter_preimage_symm c'.open_source
    refine (L.A0Impl _ _ (c' ∘ c.symm) _ o fun y hy => ?_).contDiffAt (o.mem_nhds ⟨c.map_source hx.1, ?_⟩)
    · have := ((h4 c c' a b (c.symm y) ⟨c.map_target hy.1, hy.2⟩).2.2.2.2.2 a b).1
      rw [c.right_inv hy.1] at this
      exact this.differentiableWithinAt
    · rw [Set.mem_preimage, c.left_inv hx.1]
      exact hx.2
  have nb : ∀ c c' : EtaleCoordinates n Z.M, ∀ x ∈ c.source ∩ c'.source, ∀ p : E n → Prop, (∀ᶠ y in 𝓝 (c x), p y) →
      ∀ᶠ y in 𝓝 (c' x), ∃ x' ∈ c.source ∩ c'.source, y = c' x' ∧ p (c x') := fun c c' x hx p h => by
    rw [← c'.map_nhds_eq hx.2, eventually_map]
    filter_upwards [(c.open_source.inter c'.open_source).mem_nhds hx, (c.continuousAt hx.1).eventually h] with x' u v using ⟨x', u, rfl, v⟩
  intro c c' x a b hx hx'
  have one : ∀ μ W, AbsoluteValueCastCondition μ c W x → AbsoluteValueCastCondition μ c' (fun y => algebraicIndependentEqZero c c' (c (c'.symm y)) (W (c (c'.symm y)))) x := fun μ W l => by
    refine ⟨b, hx', (nb c c' x ⟨hx, hx'⟩ _ l.2.2).mono ?_⟩
    rintro _ ⟨x', m, rfl, w1Impl, w2Impl⟩
    have k := h4 c c' a b x' m
    have k' := h4 c' c b a x' ⟨m.2, m.1⟩
    obtain ⟨s, T, locInProof_64, natDegreeLeIffCoeffEqZeroCoeffEq⟩ := hMap_46.aevalIdentity_5 (smImpl c c' a b x' m) w1Impl k'.1 (congrArg c (c'.left_inv m.2))
    refine ⟨s, Eq.trans ?_ (congrArg normLeSingle natDegreeLeIffCoeffEqZeroCoeffEq).symm⟩
    have r : chartAtToP μ c' (c' x') = (algebraicIndependentEqZero c c' (c x') ∘L chartAtToP μ c (c x')) ∘L algebraicIndependentEqZero c' c (c' x') := by
      rw [chartAtToP, chartAtToP, c.left_inv m.1, c'.left_inv m.2, k.2.2.2.1, k'.2.2.1]
      rfl
    have submoduleSubfield_3 := fun X => ((G.1 _ (k.2.2.2.2.2 a b).2).2.2.2.1 X).1
    have linearIndependentInProof_56 := fun X => ((G.1 _ (k'.2.2.2.2.2 b a).2).2.2.2.1 X).2
    show _ = normLeSingle (((1 : ℂ) • T + algebraicIndependentEqZero c c' (c x') ∘L fderiv ℝ W (c x')) ∘L algebraicIndependentEqZero c' c (c' x'))
    rw [r, linearIndependentInProof_56, linearIndependentInProof_56, (G.2.2 1 T _).1, (G.1 T locInProof_64).2.2.2.2.1, smul_zero, zero_add, submoduleSubfield_3, submoduleSubfield_3, w2Impl]
  refine ⟨one, fun μ w l => ?_, fun Ω t => ?_, ?_⟩
  · have e : chartAtEtaleCoordinates w c' =ᶠ[𝓝 (c' x)] fun y => algebraicIndependentEqZero c c' (c (c'.symm y)) (chartAtEtaleCoordinates w c (c (c'.symm y))) := by
      refine (nb c c' x ⟨hx, hx'⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show chartAtEtaleCoordinates w c' (c' x') = algebraicIndependentEqZero c c' (c (c'.symm (c' x'))) (chartAtEtaleCoordinates w c (c (c'.symm (c' x'))))
      rw [c'.left_inv m.2, chartAtEtaleCoordinates, chartAtEtaleCoordinates, c'.left_inv m.2, c.left_inv m.1, (h4 c c' a b x' m).2.2.2.1]
      rfl
    exact ⟨b, hx', ((one μ _ l).2.2.and e.eventuallyEq_nhds).mono fun y h => ⟨h.1.1.congr_of_eventuallyEq h.2, h.1.2.trans (congrArg normLeSingle h.2.fderiv_eq.symm)⟩⟩
  · obtain ⟨c₁, a₁, m₁, differentiableAtGtTop⟩ := t x
    have e : toPDet_2 Ω c =ᶠ[𝓝 (c x)] fun y => (arithmeticEqMvPolynomial (algebraicIndependentEqZero c c₁ y)).det * toPDet_2 Ω c₁ (c₁ (c.symm y)) := by
      refine (nb c₁ c x ⟨m₁, hx⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show toPDet_2 Ω c (c x') = (arithmeticEqMvPolynomial (algebraicIndependentEqZero c c₁ (c x'))).det * toPDet_2 Ω c₁ (c₁ (c.symm (c x')))
      rw [c.left_inv m.2, toPDet_2, toPDet_2, c.left_inv m.2, c₁.left_inv m.1, (h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.1,
        (G.1 _ ((h1 c₁ a₁).2 _ (c₁.map_source m.1)).1).2.2.1, Matrix.det_mul]
      ring
    refine ((nb c₁ c x ⟨m₁, hx⟩ _ differentiableAtGtTop).and e.eventuallyEq_nhds).mono ?_
    rintro _ ⟨⟨x', m, rfl, d⟩, e'⟩
    have d' : DifferentiableAt ℂ (toPDet_2 Ω c₁ ∘ c₁ ∘ c.symm) (c x') :=
      DifferentiableAt.comp (c x') (by rw [Function.comp_apply, c.left_inv m.2]; exact d) ((h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.2.2.2 a a₁).1
    exact ((hMap_46.jd (smImpl c c₁ a a₁ x' ⟨m.2, m.1⟩)).mul d').congr_of_eventuallyEq e'
  · rw [pullToP, pullToP, c.left_inv hx, c'.left_inv hx', (h4 c c' a b x ⟨hx, hx'⟩).2.2.1, ((G.1 _ ((h1 c' b).2 _ (c'.map_source hx')).1).2.2.2.2.2 _).1]

end ProjectiveVarieties.Hodge
