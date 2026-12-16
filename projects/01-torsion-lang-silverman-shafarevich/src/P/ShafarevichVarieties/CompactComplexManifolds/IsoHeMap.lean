import P.ShafarevichVarieties.CompactComplexManifolds.Regular

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.Hodge
namespace ModelSpecCondition
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) {y : E n}

theorem fderivFderivEqEq {f f' : E n → V} (h : f =ᶠ[𝓝 y] f') : G.contDiffAtInProof f y = G.contDiffAtInProof f' y := by
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, primrecGtEncode, isPullbackSpec, h.fderiv_eq]

theorem addIdentity_537 {f₁ f₂ f₃ : E n → V} (h₁ : ContDiffAt ℝ ∞ f₁ y) (h₂ : ContDiffAt ℝ ∞ f₂ y) (h₃ : ContDiffAt ℝ ∞ f₃ y) :
    G.contDiffAtInProof (fun z => f₁ z - f₂ z + f₃ z) y = G.contDiffAtInProof f₁ y - G.contDiffAtInProof f₂ y + G.contDiffAtInProof f₃ y := by
  have h : fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z) y = fderiv ℝ f₁ y - fderiv ℝ f₂ y + fderiv ℝ f₃ y :=
    (((h₁.differentiableAt (by simp)).hasFDerivAt.sub (h₂.differentiableAt (by simp)).hasFDerivAt).add
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
  have a : ∀ j, primrecGtEncode j (fun z => f₁ z - f₂ z + f₃ z) y = primrecGtEncode j f₁ y - primrecGtEncode j f₂ y + primrecGtEncode j f₃ y := fun j => by
    simp only [primrecGtEncode, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  have b : ∀ j, isPullbackSpec j (fun z => f₁ z - f₂ z + f₃ z) y = isPullbackSpec j f₁ y - isPullbackSpec j f₂ y + isPullbackSpec j f₃ y := fun j => by
    simp only [isPullbackSpec, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, a, b, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem contDiffAtGt_16 {ξ : E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ ξ y) : ContDiffAt ℝ ∞ (fun z => G.e (ξ z)) y :=
  (G.e.contDiff.restrict_scalars ℝ).contDiffAt.comp y h

theorem contDiffAtGt_13 {ξ : E n → E n →L[ℝ] ℂ} {f : E n → V} (h : ContDiffAt ℝ ∞ ξ y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.e (ξ z) (f z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y ((contDiffAtGt_16 G h).prodMk hf)

theorem contDiffAtGtSum {θ : E n → Fin n → ℂ} {ζ : Fin n → E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ θ y) (h' : ∀ j, ContDiffAt ℝ ∞ (ζ j) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, θ z j • ζ j z) y := ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h j).smul (h' j)

theorem contDiffAtFderiv_5 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E n → F} (h : ContDiffAt ℝ ∞ τ y) : ContDiffAt ℝ ∞ (fderiv ℝ τ) y :=
  h.fderiv_right (by simp)

theorem contDiffAtEqFderiv_2 (A : E n →L[ℝ] E n) (θ : Fin n → ℂ) (v : V) : G.e (∑ j, θ j • (totalDegreeEqElim j ∘L A)) (G.Γ A v) = G.Γ A (G.e (∑ j, θ j • totalDegreeEqElim j) v) := by
  rw [show ∑ j, θ j • (totalDegreeEqElim j ∘L A) = (∑ j, θ j • totalDegreeEqElim j) ∘L A by ext; simp]
  exact (congrArg (· v) (G.hMulIdentity_3 A _)).symm

theorem sMemEval [FiniteDimensional ℂ V] (e1 : ContDiffAtCondition_2) (e2 : ContDiffAtFderivCondition) (e8 : ContDiffAtCondition_5) {τ : E n → E n} {f f' : E n → V} {g g₀ : E n → FlipCondition n}
    {θ realInProof_3 : E n → Fin n → ℂ} {ψ : E n → ℂ} {ξ : E n → E n →L[ℝ] ℂ} (hτ : ContDiffAt ℝ ∞ τ y) (hf' : ContDiffAt ℝ ∞ f' (τ y))
    (hf : ∀ᶠ z in 𝓝 y, f z = G.Γ (fderiv ℝ τ z) (f' (τ z))) (p : ContDiffAtCondition g θ (τ y)) (p₀ : ContDiffAtCondition g₀ realInProof_3 y) (hψ : ContDiffAt ℝ ∞ ψ y)
    (hξ : ∀ᶠ z in 𝓝 y, ξ z = ∑ j, θ (τ z) j • (totalDegreeEqElim j ∘L fderiv ℝ τ z) - ∑ j, realInProof_3 z j • totalDegreeEqElim j + fderiv ℝ ψ z) :
    G.contDiffAtInProof (fun z => G.e (ξ z) (f z)) y + G.e (ξ y) (G.contDiffAtInProof f y) =
      I • (G.Γ (fderiv ℝ τ y) (G.L (g (τ y)) (f' (τ y))) - G.L (g₀ y) (f y)) := by
  obtain ⟨s1, d1⟩ := e2 n V G f' τ y hτ hf'
  have sf : ContDiffAt ℝ ∞ f y := s1.congr_of_eventuallyEq hf
  obtain ⟨s2, d2⟩ := e2 n V G _ τ y hτ (contDiffAtGt_13 G (contDiffAtGtSum p.self_of_nhds.1 fun j => contDiffAt_const (c := totalDegreeEqElim j)) hf')
  have a := ((((e8 n V G).1 g θ _ p).self_of_nhds).2 f' hf').1
  have a₀ := ((((e8 n V G).1 g₀ realInProof_3 _ p₀).self_of_nhds).2 f sf).1
  have b := ((e1 n V G f y sf).2.2.2.2.2.2.2.2.2.1 ψ hψ).2
  have l := addIdentity_537 G s2 (contDiffAtGt_13 G (contDiffAtGtSum p₀.self_of_nhds.1 fun j => contDiffAt_const (c := totalDegreeEqElim j)) sf) (contDiffAtGt_13 G (contDiffAtFderiv_5 hψ) sf)
  have c : G.e (∑ j, θ (τ y) j • (totalDegreeEqElim j ∘L fderiv ℝ τ y)) (G.contDiffAtInProof f y) = _ := (congrArg _ ((fderivFderivEqEq G hf).trans d1)).trans (contDiffAtEqFderiv_2 G _ _ _)
  rw [fderivFderivEqEq G ((hf.and hξ).mono fun z h => ?_), l, d2, b, hξ.self_of_nhds, smul_sub, ← map_smul, ← a, ← a₀, map_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, c]
  · abel
  · beta_reduce
    rw [h.2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← contDiffAtEqFderiv_2, ← h.1]

end ModelSpecCondition
open ModelSpecCondition

theorem isoHeMap : MvPolynomialEvalCondition_2 → SourceRepCondition → DepCondition_15 := by
  intro C iso n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he heImpl ⟨η, hη⟩
  have rtImpl := (iso n V G Z K Z₀ K₀ Φ hΦ e e' he heImpl).1.right
  have tau : ∀ {c₀ : EtaleCoordinates n Z₀.M} {c : EtaleCoordinates n Z.M} {x}, SourceChartAtCondition c₀ → SourceChartAtCondition c → x ∈ c₀.source → Φ x ∈ c.source →
      ContDiffAt ℝ ∞ (pNeNatDegree_2 Φ c ∘ c₀.symm) (c₀ x) ∧ (pNeNatDegree_2 Φ c ∘ c₀.symm) (c₀ x) = c (Φ x) := fun {c₀ c x} h₀ h m₀ m =>
    ⟨((C.D1 n Z₀).2.2.2.1 c₀ _ ((C.D1 n Z₀).1 c₀ h₀).1 (((C.colIdentityMemValuationSubring n Z₀ Z Φ).1 hΦ).2 c ((C.D1 n Z).1 c h).1) x ⟨m₀, trivial, m⟩).1,
      congrArg (fun z => c (Φ z)) (c₀.left_inv m₀)⟩
  have leCiSupBddAboveRangeLe : SourceContDiffAtCondition_2 (G.toPChartAt fun x => G.e (η x)) := (C.MatrixIntermediateFieldCondition_2 n V G Z₀).1 _ fun x => by
    obtain ⟨c₀, c, realInProof_3, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    refine ⟨c₀, s₀, m₀, (contDiffAtGt_16 G (((contDiffAtGtSum (ContDiffAt.comp (c₀ x) (t2 ▸ p.self_of_nhds.1) t1) fun j => (contDiffAt_const (c := totalDegreeEqElim j)).clm_comp (contDiffAtFderiv_5 t1)).sub
      (contDiffAtGtSum p₀.self_of_nhds.1 fun j => contDiffAt_const (c := totalDegreeEqElim j))).add (contDiffAtFderiv_5 q.self_of_nhds.1))).congr_of_eventuallyEq ?_⟩
    filter_upwards [q, c₀.open_target.mem_nhds (c₀.map_source m₀)] with z a b
    rw [((C.MatrixIntermediateFieldCondition_2 n V G Z₀).2.1 c₀ s₀ z b).2.2.2, a.2]
    rfl
  have act : ∀ {Z : submonoidInProof_2 n} (K : ModelInProof G Z) a, SourceContDiffAtCondition_2 (G.toPChartAt a) → ∀ s c, SourceChartAtCondition_2 c → ∀ z ∈ c.target,
      G.rep (K.ι (K.optionEquivLeftEqAeval_3 a s)) c z = G.toPChartAt a c z (G.rep (K.ι s) c z) := fun {Z} K a l s c h z m => by
    rw [show K.ι (K.optionEquivLeftEqAeval_3 a s) = _ from funext ((C.repCondition n V G Z K).1 a l s)]
    exact (((C.MatrixIntermediateFieldCondition_2 n V G Z).2.1 c h z m).1 a).2.1 _
  have hModelTarget : ∀ {Z : submonoidInProof_2 n} (K : ModelInProof G Z) s c, SourceChartAtCondition c → ∀ z ∈ c.target,
      G.rep (K.ι (K.P.L s)) c z = G.L (pullToP Z.g c z) (G.rep (K.ι s) c z) := fun {Z} K s c h z m => by
    rw [← ((C.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c h z m).2.2.2.1]
    exact act K _ ((C.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ (by simp)) s c ((C.D1 n Z).1 c h).1 z m
  have smImpl : ∀ {Z : submonoidInProof_2 n} (K : ModelInProof G Z) s c, SourceChartAtCondition_2 c → ∀ z ∈ c.target, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) z ∧
      G.rep (K.ι (K.d s)) c z = G.contDiffAtInProof (G.rep (K.ι s) c) z := fun {Z} K s c h z m => by
    rw [K.d_eq]
    exact ((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c h z m
  obtain ⟨W, hW⟩ : ∃ W, W = K₀.optionEquivLeftEqAeval_3 fun x => G.e (η x) := ⟨_, rfl⟩
  have key : ∀ s, K₀.d (W s) + W (K₀.d s) = I • (e (K.P.L (e' s)) - K₀.P.L s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c₀, c, realInProof_3, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    have s₁ := ((C.D1 n Z).1 c h).1
    have y₀ := c₀.map_source m₀
    have y₁ : (pNeNatDegree_2 Φ c ∘ c₀.symm) (c₀ x) ∈ c.target := t2 ▸ c.map_source m
    have pl : ∀ t, ∀ᶠ z in 𝓝 (c₀ x), G.rep (K₀.ι (e t)) c₀ z =
        G.Γ (fderiv ℝ (pNeNatDegree_2 Φ c ∘ c₀.symm) z) (G.rep (K.ι t) c ((pNeNatDegree_2 Φ c ∘ c₀.symm) z)) := fun t => by
      have o : (pNeNatDegree_2 Φ c).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
        rw [c₀.left_inv m₀]
        exact (pNeNatDegree_2 Φ c).open_source.mem_nhds ⟨trivial, m⟩
      filter_upwards [c₀.open_target.mem_nhds y₀, (c₀.continuousAt_symm y₀).preimage_mem_nhds o] with z a b
      have := (((C.D2 n V G Z₀).1 (K₀.ι (e t)) (c₀.symm z)).2 c₀ s₀ (c₀.map_target a)).2 _ (((C.colIdentityMemValuationSubring n Z₀ Z Φ).1 hΦ).2 c s₁) b
      rw [c₀.right_inv a] at this
      exact this.trans (congrArg _ (he c s₁ t _ (c.map_source b.2)))
    have w : ∀ t, ∀ z ∈ c₀.target, G.rep (K₀.ι (W t)) c₀ z = G.e (toPEtaleCoordinates η c₀ z) (G.rep (K₀.ι t) c₀ z) := fun t z a => by
      rw [hW, act K₀ _ leCiSupBddAboveRangeLe t c₀ s₀ z a, ((C.MatrixIntermediateFieldCondition_2 n V G Z₀).2.1 c₀ s₀ z a).2.2.2]
    have w' : G.rep (K₀.ι (W s)) c₀ =ᶠ[𝓝 (c₀ x)] fun z => G.e (toPEtaleCoordinates η c₀ z) (G.rep (K₀.ι s) c₀ z) := by
      filter_upwards [c₀.open_target.mem_nhds y₀] using w s
    have p' : ContDiffAtCondition (pullToP Z.g c) θ ((pNeNatDegree_2 Φ c ∘ c₀.symm) (c₀ x)) := by rw [t2]; exact p
    have k := sMemEval G C.E1Impl C.E2 C.E8 (ξ := toPEtaleCoordinates η c₀) (f := G.rep (K₀.ι (e (e' s))) c₀) t1 (smImpl K (e' s) c s₁ _ y₁).1 (pl (e' s)) p' p₀
      q.self_of_nhds.1 (q.mono fun z a => a.2)
    rw [← hModelTarget K _ c h _ y₁, ← (pl _).self_of_nhds, rtImpl, ← hModelTarget K₀ s c₀ h₀ _ y₀, ← (smImpl K₀ s c₀ s₀ _ y₀).2, ← w _ _ y₀,
      ← fderivFderivEqEq G w', ← (smImpl K₀ _ c₀ s₀ _ y₀).2] at k
    have r := fun u => (((C.D2 n V G Z₀).1 (K₀.ι u) x).2 c₀ s₀ m₀).1
    refine (r _).trans ((congrArg _ ?_).trans (r _).symm)
    simpa only [NormedAddCommGroupNormedSpaceCond.rep, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using k)
  refine ⟨-I • W, LinearMap.ext fun s => ?_⟩
  change e (K.P.L (e' s)) - K₀.P.L s = K₀.d (-I • W s) + -I • W (K₀.d s)
  rw [map_smul, ← smul_add, key, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end ProjectiveVarieties.Hodge
