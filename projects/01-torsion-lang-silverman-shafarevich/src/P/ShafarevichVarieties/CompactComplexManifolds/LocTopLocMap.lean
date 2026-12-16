import P.ShafarevichVarieties.CompactComplexManifolds.ContDiffAtRep
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
open valuationSubringInProof_15

theorem topLoc_2 (H : BinaryPolynomialSourceConditionSub) (T2Impl : CompletionSubmoduleCompletion) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n} (K : ModelInProof G Z) {r : ℕ} {b : Fin r → Completion K.S}
    (hb : K.P.OrthonormalCondition b) {μ : Z.M → E n →L[ℝ] E n} {Ω : Z.M → ℂ} (mvPowerSeriesPderiv : PosTopCardEventuallyCurryIffData (n := n) Ω) (h0 : ∀ x, Ω x ≠ 0)
    (hm : matrixInProof_100 b (K.flipCondition μ) *ᵥ co b (K.top Ω) = 0)
    (loc : ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, AbsoluteValueCastCondition μ c W x ∧ ContDiffAtCondition (pullToP Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, isPullbackSpec k φ y = ∑ j, W y j * pullToP Z.g c y j k) :
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, SourceChartAtCondition c → x ∈ c.source → AbsoluteValueCastCondition μ c (chartAtEtaleCoordinates w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, isPullbackSpec k (f ∘ c.symm) (c x) = ∑ j, chartAtEtaleCoordinates w c (c x) j * pullToP Z.g c (c x) j k := by
  have flipCondition : ModelCondition_2 μ := fun x => let ⟨c, W, _, _, l, _⟩ := loc x; ⟨c, W, l⟩
  obtain ⟨ac, -, cm, -⟩ := H.K1 n V G Z K μ flipCondition
  obtain ⟨hTopIdentity_17, -, prodEvalIdentity, -⟩ := H.hMap_34 n V G Z K Ω mvPowerSeriesPderiv
  obtain ⟨-, -, iterateAttributeLe, -, -, -, -, logInProof_21, -, gMemIdeal, -⟩ := H.SubmoduleSpanCondition_5 K.S K.P ((H.IdealMvPolynomialCondition_5 n V G Z).2 K).1 r b hb
  obtain ⟨aevalIff_3, -, -, -, -, -, -, -, -, -, quotientCarrier, lin, -⟩ := H.MvPolynomialIdealCondition n V G
  obtain ⟨-, -, -, hValueNeZero_39, hContDiffAt_8, hContDiffAt_10, hContDiffAt_7, -⟩ := H.MinpolyIdentitySubDepCondition n V G
  have lieLeNorm := fun w => (aevalIff_3 0 w).2.2.2
  generalize K.top Ω = t at hTopIdentity_17 prodEvalIdentity hm
  have hTopIdentity_57 : ∀ x, K.ι t x = Ω x • G.top := congrFun hTopIdentity_17
  have nb : ∀ {c : EtaleCoordinates n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} hx =>
    c.open_target.mem_nhds (c.map_source hx)
  have aevalMemSubmodule : ∀ {c : EtaleCoordinates n Z.M}, SourceChartAtCondition c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι (K.flipCondition μ t)) c y = G.flipCondition (chartAtToP μ c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [repIdentity_14 K H hc hy _ (ac t), (((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.1 μ).1]
  have ty1 : ∀ x, degreeOfEqMinpoly n 1 (G.N - G.h) (K.ι (K.flipCondition μ t) x) = K.ι (K.flipCondition μ t) x ∧
      degreeOfEqMinpoly n 1 (G.N + G.h) (K.ι (K.flipCondition μ t) x) = K.ι (K.flipCondition μ t) x := fun x => by
    have : K.ι (K.flipCondition μ t) x = Ω x • G.flipCondition (μ x) G.top := (ac t x).trans (by rw [hTopIdentity_57]; exact map_smul _ _ _)
    rw [this, map_smul, map_smul, (hContDiffAt_7 _).1, (hContDiffAt_7 _).2.1]
    exact ⟨rfl, rfl⟩
  have evalLePow_2 : ∀ x, ∃ (c : EtaleCoordinates n Z.M) (f : E n → V), SourceChartAtCondition c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.linearEquivOfLinearMap f y = G.rep (K.ι (K.flipCondition μ t)) c y := fun x => by
    obtain ⟨c, W, hc, hx, ev⟩ := flipCondition x
    refine ⟨c, fun z => G.lieLeNorm (W z) (G.rep (K.ι t) c z), hc, hx, ?_⟩
    filter_upwards [ev, nb hx] with y ⟨toSubringMembership, artinLSeriesCutOutInWeight_3⟩ hy
    refine ⟨contDiffAtGt_8 G lieLeNorm toSubringMembership (smImpl K H hc hy t), fun j => ?_, ?_⟩
    · rw [repEqTop K H hc hy hTopIdentity_17, map_smul, map_smul, (hContDiffAt_10 _ j).2, smul_zero]
    · rw [repEqFderiv K H hc hy prodEvalIdentity toSubringMembership, aevalMemSubmodule hc hy, unfoldFderivEqEq_2 G artinLSeriesCutOutInWeight_3]
  obtain ⟨s, onePointValuationBound, bs, ty⟩ := T2Impl n V G Z K 1 (K.flipCondition μ t)
    ((logInProof_21 _).2.2.1 (((gMemIdeal _ (.tail _ (.tail _ (.head _)))).2.2 _ t cm prodEvalIdentity).trans hm)) ty1 evalLePow_2
  have ex : ∀ x, ∃ w : E n, K.ι s x = G.lieLeNorm w (K.ι t x) := fun x => by
    refine ⟨(Ω x)⁻¹ • fun j => G.q G.top (G.a j (K.ι s x)), (hContDiffAt_8 _ (ty x).1 (ty x).2).trans ?_⟩
    rw [hTopIdentity_57, map_smul, aevalIffSmulSumEq G lieLeNorm]
    exact (smul_inv_smul₀ (h0 x) _).symm
  choose w hw using ex
  have submoduleInProof_2 : ∀ {c : EtaleCoordinates n Z.M}, SourceChartAtCondition c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι s) c y = G.lieLeNorm (chartAtEtaleCoordinates w c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [repIdentity_14 K H hc hy (fun x => G.lieLeNorm (w x)) hw, ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.1 w]
  have equivPerm : ∀ {c : EtaleCoordinates n Z.M}, SourceChartAtCondition c → ∀ {y}, y ∈ c.target → ContDiffAt ℝ ∞ (chartAtEtaleCoordinates w c) y := fun {c} hc {y} hy =>
    contDiffAt_pi.2 fun j => aevalEqZero_4 K H hc hy hTopIdentity_17 h0 (G.a j) s fun z hz => by
      rw [submoduleInProof_2 hc hz, repEqTop K H hc hz hTopIdentity_17, map_smul, map_smul, (hContDiffAt_10 _ j).1, smul_comm]
  have subringInProof_25 : ∀ {c : EtaleCoordinates n Z.M}, SourceChartAtCondition c → ∀ {y}, y ∈ c.target →
      normLeSingle (chartAtToP μ c y) = normLeSingle (fderiv ℝ (chartAtEtaleCoordinates w c) y) := fun {c} hc {y} hy => by
    have e : G.flipCondition (chartAtToP μ c y) (G.rep (K.ι t) c y) = G.flipCondition (fderiv ℝ (chartAtEtaleCoordinates w c) y) (G.rep (K.ι t) c y) := by
      rw [← repEqFderiv K H hc hy prodEvalIdentity (equivPerm hc hy), ← aevalMemSubmodule hc hy, ← bs, ← repIdentity_17 K H hc hy]
      exact unfoldFderivEqEq G (Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => submoduleInProof_2 hc hz)
    rw [repEqTop K H hc hy hTopIdentity_17, map_smul, map_smul] at e
    have e' := (Ne.isUnit (toPDetNeZero H hc hy h0)).smul_left_cancel.1 e
    have := (hContDiffAt_7 (chartAtToP μ c y - fderiv ℝ (chartAtEtaleCoordinates w c) y)).2.2 (by rw [subIdentity_173]; exact sub_eq_zero.2 e')
    rwa [subIdentity_109, sub_eq_zero] at this
  have reprInProof : K.SubmoduleCondition_5 K.P.L fun x => G.L (Z.g x) :=
    (H.repCondition n V G Z K).1 _ ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  have ι2 : ∀ x, K.ι (I • K.P.L s) x = ∑ k, (∑ j, w x j * Z.g x j k) • G.b k (Ω x • G.top) := fun x => by
    rw [map_smul, ← topIdentity_9 G H.MinpolyIdentitySubDepCondition, ← hTopIdentity_57, ← hw]
    exact congrArg (I • ·) (reprInProof s x)
  have r2 : ∀ {c : EtaleCoordinates n Z.M}, SourceChartAtCondition c → ∀ {y}, y ∈ c.target → G.rep (K.ι (I • K.P.L s)) c y =
      ∑ k, (∑ j, chartAtEtaleCoordinates w c y j * pullToP Z.g c y j k) • G.b k (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    have e : G.rep (K.ι (I • K.P.L s)) c y = I • G.rep (K.ι (K.P.L s)) c y := by
      rw [map_smul]
      exact map_smul (G.Γ _) I _
    rw [e, repIdentity_14 K H hc hy _ (reprInProof s), ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c hc y hy).2.2.2.1, submoduleInProof_2 hc hy, repEqTop K H hc hy hTopIdentity_17, topIdentity_9 G H.MinpolyIdentitySubDepCondition]
  have H2 : ((I • K.P.L s : K.S) : Completion K.S) ∈ K.P.submoduleCompletion_3ᗮ := by
    rw [Completion.coe_smul]
    refine Submodule.smul_mem _ _ ((logInProof_21 _).2.2.1 ?_)
    have := (iterateAttributeLe K.P.L (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))).2 s
    rw [(logInProof_21 _).2.2.2 onePointValuationBound, mulVec_zero] at this
    simpa using this
  have fderivLeNonnegative : ∀ x, ∃ (c : EtaleCoordinates n Z.M) (f : E n → V), SourceChartAtCondition c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.linearEquivOfLinearMap f y = G.rep (K.ι (I • K.P.L s)) c y := fun x => by
    obtain ⟨c, W, θ, φ, ⟨hc, hx, ev⟩, pt, piTensorProductInProof⟩ := loc x
    unfold ContDiffAtCondition at pt
    refine ⟨c, fun z => (φ z - ∑ j, θ z j * (W z - chartAtEtaleCoordinates w c z) j) • G.rep (K.ι t) c z, hc, hx, ?_⟩
    filter_upwards [ev, nb hx, pt, piTensorProductInProof] with y ⟨toSubringMembership, artinLSeriesCutOutInWeight_3⟩ hy ⟨mulRightInProof_2, filterUpwardsInProof_5⟩ ⟨subalgebraInProof_272, hInlIdentity_11⟩
    have injectiveIdentity : ContDiffAt ℝ ∞ (fun z => W z - chartAtEtaleCoordinates w c z) y := toSubringMembership.sub (equivPerm hc hy)
    have du : DifferentiableAt ℂ (fun z => W z - chartAtEtaleCoordinates w c z) y := by
      refine ((H.E8 n V G).2.2 _ y (injectiveIdentity.differentiableAt (by simp))).1.2 ?_
      have : fderiv ℝ (fun z => W z - chartAtEtaleCoordinates w c z) y = fderiv ℝ W y - fderiv ℝ (chartAtEtaleCoordinates w c) y :=
        ((toSubringMembership.differentiableAt (by simp)).hasFDerivAt.sub ((equivPerm hc hy).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [this, subIdentity_109, ← artinLSeriesCutOutInWeight_3, ← subringInProof_25 hc hy, sub_self]
    have hContDiffAtIdentity_6 : ContDiffAt ℝ ∞ (fun z => φ z - ∑ j, θ z j * (W z - chartAtEtaleCoordinates w c z) j) y :=
      subalgebraInProof_272.sub (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 mulRightInProof_2 j).mul (contDiffAt_pi.1 injectiveIdentity j))
    refine ⟨hContDiffAtIdentity_6.smul (smImpl K H hc hy t), fun j => ?_, (repIdentity_16 K H hc hy prodEvalIdentity hContDiffAtIdentity_6).trans ?_⟩
    · rw [repEqTop K H hc hy hTopIdentity_17, map_smul, map_smul, (quotientCarrier j).2, smul_zero, smul_zero]
    rw [r2 hc hy]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    refine (sumIdentity_395 (subalgebraInProof_272.differentiableAt (by simp)) (mulRightInProof_2.differentiableAt (by simp)) du k).trans ?_
    rw [hInlIdentity_11, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(filterUpwardsInProof_5 j k).1, Pi.sub_apply]
    ring
  obtain ⟨s₂, -, bs₂, ty₂⟩ := T2Impl n V G Z K 0 _ H2 (fun x => by rw [ι2]; exact topIdentity_48 G H.A1 H.MvPolynomialIdealCondition H.MinpolyIdentitySubDepCondition _ _) fderivLeNonnegative
  have ex : ∀ x, ∃ a : ℂ, K.ι s₂ x = a • K.ι t x := fun x => by
    obtain ⟨a, ha⟩ := lin _ fun j => ⟨(hValueNeZero_39 _).1 (ty₂ x).2 j, (ty₂ x).1 j⟩
    exact ⟨a * (Ω x)⁻¹, by rw [ha, hTopIdentity_57, mul_smul, inv_smul_smul₀ (h0 x)]⟩
  choose f hf using ex
  have ratFuncEqTop : ∀ c : EtaleCoordinates n Z.M, G.rep (K.ι s₂) c = fun z => (f ∘ c.symm) z • G.rep (K.ι t) c z := fun c => funext fun z => by
    unfold NormedAddCommGroupNormedSpaceCond.rep
    rw [hf, map_smul]
    rfl
  refine ⟨w, f, fun c x hc hx => ?_⟩
  have hy := c.map_source hx
  have sf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := aevalEqZero_4 K H hc hy hTopIdentity_17 h0 1 s₂ fun z _ => congrFun (ratFuncEqTop c) z
  refine ⟨⟨hc, hx, (nb hx).mono fun y hy => ⟨equivPerm hc hy, subringInProof_25 hc hy⟩⟩, sf, fun k => ?_⟩
  have e := repIdentity_17 K H hc hy s₂
  rw [ratFuncEqTop, repIdentity_16 K H hc hy prodEvalIdentity sf, bs₂, r2 hc hy, repEqTop K H hc hy hTopIdentity_17] at e
  exact adjoinEqTop G H.MvPolynomialIdealCondition (u := fun k => isPullbackSpec k (f ∘ c.symm) (c x)) (v := fun k => ∑ j, chartAtEtaleCoordinates w c (c x) j * pullToP Z.g c (c x) j k)
    (toPDetNeZero H hc hy h0) e k

theorem locTopLocMap : BinaryPolynomialSourceConditionSub → CompletionSubmoduleCompletion → CompletionMatrixCondition_2 := fun H T2Impl _ _ _ _ _ _ _ K _ _ hb _ _ mvPowerSeriesPderiv h0 hm loc =>
  topLoc_2 H T2Impl K hb mvPowerSeriesPderiv h0 (by rw [hm, zero_mulVec]) loc

end ProjectiveVarieties.Hodge
