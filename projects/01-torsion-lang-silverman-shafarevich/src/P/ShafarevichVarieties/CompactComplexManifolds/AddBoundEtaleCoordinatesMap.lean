import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.HolomorphicMaps.ClmCompContDiffId

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace ProjectiveVarieties.Hodge

theorem addBoundEtaleCoordinatesMap : MvPolynomialEvalCondition_2 → CommuteGrpOverCondition := by
  intro C n V _ _ _ G Z K μ hμ
  obtain ⟨oneMemPow, -, -, -, -, -, -, lamToNNReal, rangeLeStar⟩ := C.repCondition n V G Z K
  obtain ⟨t1, t2, t3Impl, univPiFinset, -⟩ := C.MatrixIntermediateFieldCondition_2 n V G Z
  obtain ⟨r1, -, addBound, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, continuousLinearMapInProof⟩ := C.MvPolynomialIdealCondition n V G
  have smImpl : ∀ {c : EtaleCoordinates n Z.M}, SourceChartAtCondition c → SourceChartAtCondition_2 c := fun h => ((C.D1 n Z).1 _ h).1
  have tg : ∀ {c : EtaleCoordinates n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} h => c.open_target.mem_nhds (c.map_source h)
  have ev : ∀ {c W x}, AbsoluteValueCastCondition μ c W x → ∀ᶠ y in 𝓝 (c x), G.toPChartAt (fun x => G.flipCondition (μ x)) c y = G.flipCondition (fderiv ℝ W y) ∧ G.toPChartAt (fun x => G.flipCondition_2 (μ x)) c y = G.flipCondition_2 (fderiv ℝ W y) :=
    fun {c _ _} h => ((tg h.2.1).and h.2.2).mono fun y q => ⟨((t3Impl c h.1 y q.1).2.2.2.2.2.2.1 μ).1.trans (submoduleMatrix_9.unfoldFderivEqEq_2 G q.2.2).1,
      ((t3Impl c h.1 y q.1).2.2.2.2.2.2.1 μ).2.trans (submoduleMatrix_9.unfoldFderivEqEq_2 G q.2.2).2⟩
  have a1 : ∀ s x, K.ι (K.flipCondition μ s) x = G.flipCondition (μ x) (K.ι s x) := oneMemPow _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, smImpl h.1, h.2.1, ((submoduleMatrix_9.contDiffInProof_3 G).contDiffAt.comp _ (submoduleMatrix_9.fderivIdentity_3 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.1)⟩)
  have a2 : ∀ s x, K.ι (K.flipCondition_2 μ s) x = G.flipCondition_2 (μ x) (K.ι s x) := oneMemPow _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, smImpl h.1, h.2.1, ((submoduleMatrix_9.contDiffInProof_10 G).contDiffAt.comp _ (submoduleMatrix_9.fderivIdentity_3 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.2)⟩)
  have matrixInProof_63 : ∀ s x, K.ι (K.P.N s) x = G.N (K.ι s x) := oneMemPow _ (univPiFinset _ List.mem_cons_self)
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (smImpl hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (smImpl hc) hx).1.symm))
  have act : ∀ {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V}, (∀ s x, K.ι (X s) x = a x (K.ι s x)) → ∀ s (c : EtaleCoordinates n Z.M), SourceChartAtCondition c → ∀ y ∈ c.target,
      G.rep (K.ι (X s)) c y = G.toPChartAt a c y (G.rep (K.ι s) c y) := fun {X a} h s c hc y hy => by
    rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
    exact ((t2 c (smImpl hc) y hy).1 a).2.1 _
  have e1 := fun s (c : EtaleCoordinates n Z.M) (hc : SourceChartAtCondition c) y (hy : y ∈ c.target) =>
    (C.E1Impl n V G _ y ((addBound _ ((K.range _).1 ⟨s, rfl⟩)).2 c (smImpl hc) y hy).1).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨a1, a2, LinearMap.ext fun s => ext _ _ fun x => ?_, ContinuousLinearMap.ext fun s => K.inj (funext fun x => ?_), fun u v => ?_, ?_⟩
  · obtain ⟨c, W, h⟩ := hμ x
    have m := c.map_source h.2.1
    refine ⟨c, h.1, h.2.1, ?_⟩
    show G.rep (K.ι (K.flipCondition μ (K.P.grpOver s))) c (c x) = G.rep (K.ι (K.P.grpOver (K.flipCondition μ s))) c (c x)
    rw [act (a := fun x => G.flipCondition (μ x)) a1 _ c h.1 _ m, (rangeLeStar c _ h.1 _ m).1, (rangeLeStar c _ h.1 _ m).1, (ev h).self_of_nhds.1, ← (e1 s c h.1 _ m W h.2.2.self_of_nhds.1).2]
    exact submoduleMatrix_9.unfoldFderivEqEq G (((tg h.2.1).and (ev h)).mono fun y q => by rw [act (a := fun x => G.flipCondition (μ x)) a1 s c h.1 y q.1, q.2.1])
  · show K.ι (K.P.N (K.flipCondition μ s) - K.flipCondition μ (K.P.N s)) x = K.ι ((-2 : ℂ) • K.flipCondition μ s) x
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, matrixInProof_63, a1, a1, matrixInProof_63]
    exact DFunLike.congr_fun (continuousLinearMapInProof (μ x)).1 (K.ι s x)
  · rw [lamToNNReal, lamToNNReal]
    exact congrArg (integral K.μ) (funext fun x => by rw [a1, a2, (continuousLinearMapInProof (μ x)).2.1 _ _])
  rintro ⟨w, hw⟩
  have lieLeNorm := fun (c : EtaleCoordinates n Z.M) (hc : SourceChartAtCondition c) y (hy : y ∈ c.target) => (t3Impl c hc y hy).2.2.2.2.2.2.2.1 w
  have a3 : ∀ s x, K.ι (K.optionEquivLeftEqAeval_3 (fun x => G.lieLeNorm (w x)) s) x = G.lieLeNorm (w x) (K.ι s x) := oneMemPow _ (t1 _ fun x => by
    obtain ⟨c, h⟩ := hw x
    exact ⟨c, smImpl h.1, h.2.1, ((submoduleMatrix_9.contDiffInProof_6 G).contDiffAt.comp _ h.2.2.self_of_nhds.1).congr_of_eventuallyEq ((tg h.2.1).mono (lieLeNorm c h.1))⟩)
  refine ⟨K.optionEquivLeftEqAeval_3 fun x => G.lieLeNorm (w x), LinearMap.ext fun s => ext _ _ fun x => ?_⟩
  generalize K.optionEquivLeftEqAeval_3 (fun x => G.lieLeNorm (w x)) = Y at a3 ⊢
  obtain ⟨c, h⟩ := hw x
  have m := c.map_source h.2.1
  refine ⟨c, h.1, h.2.1, ?_⟩
  show G.rep (K.ι (K.flipCondition μ s)) c (c x) = G.rep (K.ι (K.P.grpOver (Y s) + Y (K.P.grpOver s))) c (c x)
  have ad : ∀ u v : Z.M → V, G.rep (u + v) c (c x) = G.rep u c (c x) + G.rep v c (c x) := fun u v => map_add _ _ _
  rw [map_add, ad, act (a := fun x => G.flipCondition (μ x)) a1 _ c h.1 _ m, act (a := fun x => G.lieLeNorm (w x)) a3 _ c h.1 _ m, (rangeLeStar c _ h.1 _ m).1, (rangeLeStar c _ h.1 _ m).1, (ev h).self_of_nhds.1,
    lieLeNorm c h.1 _ m, ← (e1 s c h.1 _ m _ h.2.2.self_of_nhds.1).1]
  exact congrArg (· + _) (submoduleMatrix_9.unfoldFderivEqEq G ((tg h.2.1).mono fun y q => by rw [act (a := fun x => G.lieLeNorm (w x)) a3 s c h.1 y q, lieLeNorm c h.1 y q]))
end ProjectiveVarieties.Hodge
