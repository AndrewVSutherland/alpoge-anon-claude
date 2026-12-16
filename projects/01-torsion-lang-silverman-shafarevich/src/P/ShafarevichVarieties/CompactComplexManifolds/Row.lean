import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.EvalMemMul
set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace ProjectiveVarieties.Hodge

namespace ContainsSpecialLinearCardCondition_9
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def row (j : Fin n) : (E n →L[ℝ] E n) →L[ℂ] E n →L[ℝ] ℂ where
  toFun X := totalDegreeEqElim j ∘L X
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  cont := continuous_const.clm_comp continuous_id

theorem differentiableAtGtTop (G : NormedAddCommGroupNormedSpaceCond n V) {A : B → E n →L[ℝ] E n} {s : B} (h : DifferentiableAt ℂ A s) :
    DifferentiableAt ℂ (fun t => G.Γ (A t) G.top) s := by
  rw [NormedAddCommGroupNormedSpaceCond.top, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp [G.hEqInProof_13]
  | cons j l ih =>
    have := ((G.e.comp (row j)).differentiableAt.comp s h).clm_apply ih
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [List.map_cons, List.prod_cons]
    exact DFunLike.congr_fun (G.hMulIdentity_3 (A t) (totalDegreeEqElim j)) _

theorem linearIndependentIdentity [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (d2 : SubmonoidConditionRepCondition) (eventuallyMem : ContinuousEtaleCoordinatesCondition) {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n}
    (K : ModelInProof G Z) (σ : B → K.S) (s : B) (loc : ∀ x : Z.M, ∃ (D : Set (E n × B)) (c : EtaleCoordinates n Z.M) (R : E n × B → V),
      IsOpen D ∧ SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ (c x, s) ∈ D ∧ ContDiffOn ℝ ∞ R D ∧
        (∀ q ∈ D, DifferentiableAt ℂ (fun t => R (q.1, t)) q.2) ∧ ∀ q ∈ D, G.rep (K.ι (σ q.2)) c q.1 = R q) :
    DifferentiableAt ℂ σ s := by
  choose D c R hD smImpl xs subfieldInProof_10 R1Impl R2Impl SubmoduleEvalCondition using loc
  have cd : ∀ x, ∀ q ∈ D x, ContDiffAt ℝ ∞ (R x) q := fun x q h => (R1Impl x).contDiffAt ((hD x).mem_nhds h)
  have isOpenMemTarget : ∀ x y, (y, s) ∈ D x → ∀ᶠ t in 𝓝 s, (y, t) ∈ D x := fun x y h =>
    ((by fun_prop : Continuous fun t : B => (y, t)).tendsto s).eventually ((hD x).eventually_mem h)
  have valuationIff_2 : ∀ x, ∀ᶠ y in 𝓝 (c x x), (y, s) ∈ D x := fun x =>
    ((by fun_prop : Continuous fun y : E n => (y, s)).tendsto _).eventually ((hD x).eventually_mem (subfieldInProof_10 x))
  have aevalDistinct : ∀ x, DifferentiableAt ℂ (fun t => K.ι (σ t) x) s := fun x =>
    ((G.Γ (chartAtInProof (c x) (c x x))).differentiableAt.comp s (R2Impl x _ (subfieldInProof_10 x))).congr_of_eventuallyEq
      ((isOpenMemTarget x _ (subfieldInProof_10 x)).mono fun t h =>
        (((d2 n V G Z).1 (K.ι (σ t)) x).2 _ (smImpl x) (xs x)).1.trans (congrArg _ (SubmoduleEvalCondition x _ h)))
  have powIdentity_6 : ∀ x v y, (y, s) ∈ D x →
      G.rep (fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v) (c x) y = fderiv ℝ (R x) (y, s) (0, v) := fun x v y h => by
    have h2 : HasFDerivAt (fun t => R x (y, t)) _ s :=
      ((G.Γ (toP (c x) y)).hasFDerivAt.comp s (aevalDistinct ((c x).symm y)).hasFDerivAt).congr_of_eventuallyEq
        ((isOpenMemTarget x y h).mono fun t m => (SubmoduleEvalCondition x _ m).symm)
    rw [← zMemRange (cd x _ h) (R2Impl x _ h), h2.fderiv]
    rfl
  choose L hL using fun v => (K.range fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v).2 ((d2 n V G Z).2.1 _ fun x =>
    ⟨c x, smImpl x, xs x, ((aevalEqPolynomial (cd x _ (subfieldInProof_10 x))).clm_apply contDiffAt_const).congr_of_eventuallyEq ((valuationIff_2 x).mono (powIdentity_6 x v))⟩)
  let L' : B →ₗ[ℂ] K.S :=
    { toFun := L
      map_add' := fun a b => K.inj (by
        rw [map_add, hL, hL, hL]
        exact funext fun x => map_add _ _ _)
      map_smul' := fun a b => K.inj (by
        rw [map_smul, hL, hL]
        exact funext fun x => map_smul _ _ _) }
  have o := ((eventuallyMem n V G Z K).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) fun _ => norm_nonneg _).2 (fun t => σ t - σ s - L (t - s))
    fun x => ⟨c x, smImpl x, xs x, fun ε e => by
      rw [← nhds_prod_eq]
      filter_upwards [evalMemMul (cd x _ (subfieldInProof_10 x)) e, (hD x).eventually_mem (subfieldInProof_10 x),
        (continuous_fst.tendsto (c x x, s)).eventually (valuationIff_2 x)] with q a b d
      rw [← SubmoduleEvalCondition x _ b, ← SubmoduleEvalCondition x _ d, ← powIdentity_6 x _ _ d, ← hL] at a
      simpa only [NormedAddCommGroupNormedSpaceCond.rep, map_sub, Pi.sub_apply] using a⟩
  exact (HasFDerivAt.of_isLittleO (f' := LinearMap.toContinuousLinearMap L') o.of_norm_right).differentiableAt

end ContainsSpecialLinearCardCondition_9

theorem differentiableWithinAtLocMap : BinaryPolynomialSourceConditionSub → DifferentiableOnTopCondition := by
  intro H n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' finsuppAntidiagIffDegree pl Ω mvPowerSeriesPderiv s hs
  refine (ContainsSpecialLinearCardCondition_9.linearIndependentIdentity H.D2 H.hMap_22 K₀ _ s fun x => ?_).differentiableWithinAt
  obtain ⟨D, c₀, c, φ, L, xs, subfieldInProof_10⟩ := finsuppAntidiagIffDegree.loc x s hs
  obtain ⟨F, hcoordEach, NumberFieldLamCondition, hscalarImpl⟩ := L.top Ω mvPowerSeriesPderiv
  obtain ⟨A1, A2⟩ := H.valueEqZero_27 n B D φ L.isOpen L.smooth L.holo
  have smImpl := ((H.D1 n Z₀).1 c₀ L.sourceInProof_4).1
  refine ⟨D, c₀, fun q => F q • G.Γ (fderiv ℝ (fun y => φ (y, q.2)) q.1) G.top, L.isOpen, smImpl, xs, subfieldInProof_10,
    hcoordEach.smul ((((ContinuousLinearMap.apply ℂ V G.top).contDiff.restrict_scalars ℝ).comp (H.G2 n V G).2.2.1).comp_contDiffOn A1),
    fun q m => (NumberFieldLamCondition q m).smul (ContainsSpecialLinearCardCondition_9.differentiableAtGtTop G (A2 q m).1), ?_⟩
  rintro ⟨y, t⟩ m
  obtain ⟨isSymmOneUnivIdentity, evalAtomInProof⟩ := L.sub m
  obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, evalAtomInProof⟩, rfl⟩
  obtain ⟨e1, e2⟩ := L.eq t y m
  have cs := ((H.D1 n (Z t)).1 _ (L.differentiableAtGtTop t)).1
  have bs := ((H.colIdentityMemValuationSubring n Z₀ (Z t) (Φ t)).1 (H.Vleft n Z₀ B O Z Φ μ 𝓢 finsuppAntidiagIffDegree t).1).2 _ cs
  have tg : φ (y, t) ∈ (c t).target := e2 ▸ (c t).map_source e1
  have b1Impl : pNeNatDegree_2 (Φ t) (c t) (c₀.symm y) = φ (y, t) := e2
  have b2Impl : algebraicIndependentEqZero c₀ (pNeNatDegree_2 (Φ t) (c t)) y = fderiv ℝ (fun y => φ (y, t)) y := EventuallyEq.fderiv_eq
    ((((by fun_prop : Continuous fun y : E n => (y, t.1)).tendsto y).eventually (L.isOpen.eventually_mem m)).mono
      fun y' h => (L.eq t y' h).2)
  have r1 := (((H.D2 n V G Z₀).1 (K₀.ι (e t ((K t).top (Ω t)))) (c₀.symm y)).2 c₀ smImpl (c₀.map_target isSymmOneUnivIdentity)).2 _ bs (by
    rw [pNeNatDegree_2, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, e1⟩)
  rw [c₀.right_inv (show y ∈ c₀.target from isSymmOneUnivIdentity), b1Impl, b2Impl, (pl t).1 _ cs _ _ tg, (H.hMap_34 n V G (Z t) (K t) (Ω t) (finsuppAntidiagIffDegree.top Ω mvPowerSeriesPderiv t t.2)).1,
    ((H.MatrixIntermediateFieldCondition_2 n V G (Z t)).2.2.1 _ (L.differentiableAtGtTop t) _ tg).2.2.2.2.2.2.2.2, hscalarImpl t y m, map_smul] at r1
  exact r1

end ProjectiveVarieties.Hodge
