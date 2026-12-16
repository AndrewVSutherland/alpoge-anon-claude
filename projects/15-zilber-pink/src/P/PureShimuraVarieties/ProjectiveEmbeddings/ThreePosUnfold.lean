import P.PureShimuraVarieties.ProjectiveEmbeddings.SubmoduleSpanInterSubsetInterLeft
import P.PureShimuraVarieties.ProjectiveEmbeddings.MatrixHcritCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (wSubsetX)
variable {D D' E : Dt} {Γ : Subgroup (memPts D.n)} {𝓕 : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ)} (v : padicAlgCl)
include v

theorem subringInProof.arithmeticActionIdentity_38 (h : subringInProof D Γ 𝓕) {γ p} (g : γ ∈ Γ) (u : p ∈ D.X) : D.sd (arithmeticAction γ p) ≤ D.sd p :=
  have k := h.natDegreeEqQ _ p (L.submoduleSpanInduction (L.subDep_2 u))
  (h.dimBound_3 v (h.natDegreeEqZeroLocus v u).1.1 (h.fderivIdentity k.1.1 g (h.natDegreeEqZeroLocus v u).1.2)).trans k.2.le
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : MatrixMvPolynomialCondition D.n ℝ} (h : SubgroupZModCondition_2 e) (u : x ∈ D.X)
include h u
theorem minpolyIdentityIdentity_6 {K y z} (k : D'.SubSubmoduleCondition K y) (m : z ∈ D'.submoduleSubmodule K y) : E.sd (elimBound_2 e x z) ≤ E.sd (elimBound_2 e x y) + D'.minpolyIdentity K y := by
  have r : submoduleInProof_2 (K.map ((toFunElimBound ℚ e).comp (LinearMap.inr ℚ _ _))) = (submoduleInProof_2 K).map ((toFunElimBound ℝ e).comp (LinearMap.inr ℝ _ _)) := by
    simp only [submoduleInProof_2, Submodule.map_span, Submodule.map_coe, image_image]
    exact congrArg _ (image_congr fun a _ => (elimBoundIdentity_11 0 a).trans (congrArg (elimBound_2 e · _) (funext fun _ => Rat.cast_zero)))
  have n : E.SubSubmoduleCondition (K.map ((toFunElimBound ℚ e).comp (LinearMap.inr ℚ _ _))) (elimBound_2 e x y) := ⟨(elimBoundIff h x y).2 ⟨u, k.1⟩, by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, k.2.1 a i b j, ((elimBoundIdentity_2 h 0 0 a b).trans (congrArg (elimBound_2 e · _) (mulVec_zero _))).symm⟩, fun a i => by
    obtain ⟨b, j, o⟩ := r.le (L.submoduleMembership i)
    exact r.ge ⟨_, L.wMembership k.2.2 b j, o ▸ ((elimBoundIdentity_2 h x 0 y b).trans (congrArg (elimBound_2 e · _) (mulVec_zero _))).symm⟩⟩
  obtain ⟨a, b⟩ := (v.dimInProof_5 E _ _).2 n
  have w : elimBound_2 e x z ∈ E.submoduleSubmodule _ (elimBound_2 e x y) := ⟨(elimBoundIff h x z).2 ⟨u, m.1⟩, L.submoduleIff_2.2 (le_sup_left (b := E.subDep (elimBound_2 e x y)))
    (r.ge ⟨_, m.2, ((elimBoundIdentity_4 _ _ _ _).trans (congrArg (elimBound_2 e · _) (sub_self x))).symm⟩)⟩
  have c := (minpolyIdentityLeFinrank (subDepLeU (((v.dimInProof_5 E _ _).1 a).1 _ w))).trans ((v.dimInProof_3 E _ _ (L.submoduleSpanInduction a)).1 _ w).2.le
  have d : E.minpolyIdentity (K.map ((toFunElimBound ℚ e).comp (LinearMap.inr ℚ _ _))) (elimBound_2 e x y) ≤ D'.minpolyIdentity K y := by
    refine Nat.div_le_div_right (le_trans (Submodule.finrank_mono fun t s => ?_)
      (Submodule.finrank_map_le ((toFunElimBound ℝ e).comp (LinearMap.inr ℝ _ _)) (submoduleInProof_2 K ⊓ D'.pp y)))
    obtain ⟨p, i, rfl⟩ := r.le s.1
    exact ⟨p, ⟨i, ((elimBoundIff_3 h (a := 0)).1 s.2).2⟩, rfl⟩
  change E.sd _ ≤ _ at c
  omega
theorem mvPolynomialDistinct_3 (zp : ZilberPink) {Γ' Δ 𝓕' 𝓖} (g : EquivMapOfInjectiveCondition e Γ Γ' Δ) (a : subringInProof D Γ 𝓕) (a' : subringInProof D' Γ' 𝓕') (b : subringInProof E Δ 𝓖) {V S}
    (w : SiegelModularVarieties.F.Subvariety D'.X 𝓕' V) (l : ∀ U y, D'.SubSubmoduleCondition U y → V ⊆ fixedFieldMemIcc Γ' (D'.submoduleSubmodule U y) → S ⊆ fixedFieldMemIcc Γ' (D'.submoduleSubmodule U y)) :
    ∃ W, SiegelModularVarieties.F.ClosedImpl D'.X 𝓕' W ∧ ¬ V ⊆ W ∧ ∀ T, (∃ U y, D'.SubSubmoduleCondition U y ∧ T = fixedFieldMemIcc Γ' (D'.submoduleSubmodule U y)) →
      (T ∩ submoduleSpanInProof_9 D'.L D.L x).Nonempty → SiegelModularVarieties.F.dim D'.X 𝓕' V + SiegelModularVarieties.F.dim D'.X 𝓕' T < SiegelModularVarieties.F.dim D'.X 𝓕' S → V ∩ T ⊆ W := by
  obtain ⟨s, s1, s2⟩ := wInclusion_7 v h g a a' b u w
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := b.existsMvPolynomialAeval v zp s
  refine ⟨_, closedIdeal h v g a' b z1Impl u, fun l => z2Impl (s2 Z z1Impl l), ?_⟩
  rintro _ ⟨K, y, k, rfl⟩ ⟨_, ⟨β, i, p, j, rfl⟩, f⟩ d _ ⟨y2, γ, i', q, j', rfl⟩
  by_contra hRLeY
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, elimBound_2 e x y ∈ powBoundCastInjective e (fixedFieldMemIcc Γ {x}) V := fun y m => degreeIff.2 ⟨xInclusion _ _ rfl, m⟩
  have mvPolynomialInProof := powMemAddSubmonoid _ (o _ y2) hRLeY
  rw [dimIdentity v.n1 b.n t] at mvPolynomialInProof
  obtain ⟨G, m, rfl, c⟩ := centerInvariant h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.natDegreeEqQ _ _ (L.submoduleSpanInduction m)).2, minpolyIdentityIdentity_4 h m] at mvPolynomialInProof
  rw [(a'.natDegreeEqQ _ _ k).2] at d
  have k1Impl : D.sd x ≤ _ := minpolyIdentityLeFinrank (subDepLeU (iffElimElimBound h m))
  have k2Impl := (dimBound_4 v.n1 a'.n (l _ _ (idealEqSubmoduleSubmodule h m).1 c)).trans (a'.natDegreeEqQ _ _ (idealEqSubmoduleSubmodule h m).1).2.le
  have mv : ∀ γ ∈ Γ', ∀ y ∈ D'.X, E.sd (elimBound_2 e x (arithmeticAction γ y)) ≤ E.sd (elimBound_2 e x y) := fun γ i y j => by
    have := b.arithmeticActionIdentity_38 v ((g _).2 ⟨1, one_mem _, γ, i, rfl⟩) ((elimBoundIff h x y).2 ⟨u, j⟩)
    rwa [arithmeticActionEqElimBound, arithmeticActionEqEval] at this
  have k3 := mv γ i' q j'.1
  have k4 := mv _ (inv_mem i) _ (arithmeticActionMembership v.lv (a'.g1 i) j.1)
  have k5 := elimBoundBound h u (arithmeticActionMembership v.lv (a'.g1 i) j.1) f
  obtain ⟨n, k6⟩ := (v.dimInProof_3 D' K y k).1 p j
  have frameInProof_6 := minpolyIdentityIdentity_6 v h u n (z := q) ⟨j'.1, by simpa using sub_mem j'.2 j.2⟩
  rw [arithmeticActionIdentity_2] at k4
  omega
omit h u in
theorem threePosUnfold (zp : ZilberPink) (h : subringInProof D Γ 𝓕) : PtsClosedConditionCondition_2 D.L D.y₀ Γ := fun m L' P p V S w s => by
  obtain ⟨E, e, valuationLtOne_3⟩ := pderivEqTotalDegree ⟨m, L', P, p⟩ D
  have a := isIntegralDistinct v.lv ((v.ixImpl ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := existsThreePosProd valuationLtOne_3 v a h.ar
  unfold Subvariety at w
  unfold IsLeastCondition_2 at s ⊢
  unfold dim chains Subvariety
  rw [h.e] at w ⊢
  rw [submoduleSubmoduleIdentity_5] at s ⊢
  exact mvPolynomialDistinct_3 v valuationLtOne_3 (algebraMapIdentity _) zp g (maxIdentity v a) h (maxIdentity v b) w fun U y k l => s.2 ⟨⟨U, y, k, rfl⟩, l⟩

end PureShimura.ProjectiveEmbedding
