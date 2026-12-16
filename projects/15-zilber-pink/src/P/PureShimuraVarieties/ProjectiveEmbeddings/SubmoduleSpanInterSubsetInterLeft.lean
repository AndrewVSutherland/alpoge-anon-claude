import P.PureShimuraVarieties.ProjectiveEmbeddings.CenterInvariant
import P.PureShimuraVarieties.ProjectiveEmbeddings.Uniform

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial wSubsetX)
variable {D D' E : Dt} {Γ : Subgroup (memPts D.n)} {𝓕 : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ)} (v : padicAlgCl) (zp : ZilberPink)
include v

include zp in
theorem ackInProof_3 (h : subringInProof D Γ 𝓕) : ClosedConditionFormsCondition_2 D.L D.y₀ Γ ∧ ClosedConditionFormsCondition_4 D.L D.y₀ Γ := by
  have k : ∀ V S, SiegelModularVarieties.F.Subvariety D.X 𝓕 V → IsLeast {S | Special D.L D.y₀ Γ S ∧ V ⊆ S} S → ∃ W, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 W ∧
      ¬ V ⊆ W ∧ ∀ T, Special D.L D.y₀ Γ T → SiegelModularVarieties.F.dim D.X 𝓕 V + SiegelModularVarieties.F.dim D.X 𝓕 T < SiegelModularVarieties.F.dim D.X 𝓕 S → V ∩ T ⊆ W :=
    fun V S w s => (h.existsMvPolynomialAeval v zp w).imp fun W a => ⟨a.1, a.2.1, fun T t d p u => by_contra fun z => by
      have b := a.2.2 p u.1 z
      have := h.dimBound_3 v t u.2
      rw [dimIdentity v.n1 h.n s] at b
      omega⟩
  have c : ∀ V S, SiegelModularVarieties.F.Subvariety D.X 𝓕 V → SiegelModularVarieties.F.dim D.X 𝓕 V = 1 → IsLeast {S | Special D.L D.y₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (MatrixMvPolynomialCondition D.n ℝ), F.Finite ∧ ∀ T, Special D.L D.y₀ Γ T → T ⊆ S → SiegelModularVarieties.F.dim D.X 𝓕 T + 2 ≤ SiegelModularVarieties.F.dim D.X 𝓕 S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F := fun V S w d s => by
    obtain ⟨W, a, b, c⟩ := k V S w s
    obtain ⟨i, cp, -, -, st⟩ := v.n1 _ _ _ h.n
    obtain ⟨f, u⟩ := cp _ (i V W w.1 a)
    refine ⟨_, f.image fun Y => Classical.epsilon (· ∈ Y), fun T t _ l J j => ?_⟩
    obtain ⟨Y, y, m⟩ := u.le ⟨j.1, c T t (by omega) j⟩
    have := (st Y y.1.1).2 V w ⟨y.1.2.trans inter_subset_left, fun z => b (z.trans (y.1.2.trans inter_subset_right))⟩
    obtain ⟨γ, g, _, rfl, z⟩ := (totalDegreeIdentity v.n1 h.n (h.mvPolynomialEqAeval (wSubsetX w.1 j.1)).1 y.1.1
      (h.wInclusion_3 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
    exact ⟨γ, g, Y, y, z⟩
  unfold ClosedConditionFormsCondition_2 ClosedConditionFormsCondition_4 dim chains Subvariety
  rw [h.e]
  exact ⟨fun V S w s => (k V S w s).imp fun _ a => ⟨a.1, a.2.1, fun T t _ => a.2.2 T t⟩, c⟩

section
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : MatrixMvPolynomialCondition D.n ℝ} (h : SubgroupZModCondition_2 e) {Γ' : Subgroup (memPts D'.n)} {Δ : Subgroup (memPts E.n)}
  {𝓕' : Set (MatrixMvPolynomialCondition D'.n ℝ → ℂ)} {𝓖 : Set (MatrixMvPolynomialCondition E.n ℝ → ℂ)} (g : EquivMapOfInjectiveCondition e Γ Γ' Δ) (a : subringInProof D Γ 𝓕) (a' : subringInProof D' Γ' 𝓕') (b : subringInProof E Δ 𝓖)
  {V : Set (MatrixMvPolynomialCondition D'.n ℝ)} (u : x ∈ D.X) (w : SiegelModularVarieties.F.Subvariety D'.X 𝓕' V)
include h g a a' b u w
theorem wInclusion_7 : SiegelModularVarieties.F.Subvariety E.X 𝓖 (powBoundCastInjective e (fixedFieldMemIcc Γ {x}) V) ∧ SiegelModularVarieties.F.dim E.X 𝓖 (powBoundCastInjective e (fixedFieldMemIcc Γ {x}) V) ≤ SiegelModularVarieties.F.dim D'.X 𝓕' V ∧
    ∀ W, SiegelModularVarieties.F.ClosedImpl E.X 𝓖 W → V ⊆ idealInProof e x W → powBoundCastInjective e (fixedFieldMemIcc Γ {x}) V ⊆ W := by
  have mv : ∀ W, SiegelModularVarieties.F.ClosedImpl E.X 𝓖 W → ∀ γ ∈ Γ, ∀ s t, elimBound_2 e s t ∈ W → elimBound_2 e (arithmeticAction γ s) t ∈ W := fun W c γ m s t k => by
    have := b.fderivIdentity c ((g _).2 ⟨γ, m, 1, one_mem _, rfl⟩) k
    rwa [arithmeticActionEqElimBound, arithmeticActionEqEval] at this
  have le : ∀ Y W, SiegelModularVarieties.F.ClosedImpl E.X 𝓖 W → Y ⊆ idealInProof e x W → powBoundCastInjective e (fixedFieldMemIcc Γ {x}) Y ⊆ W := by
    rintro Y W c l _ ⟨_, ⟨γ, m, _, rfl, rfl⟩, y, t, rfl⟩
    exact mv W c γ m _ y (l t)
  have ge : ∀ W, SiegelModularVarieties.F.ClosedImpl E.X 𝓖 W → W ⊆ powBoundCastInjective e (fixedFieldMemIcc Γ {x}) V → W ⊆ powBoundCastInjective e (fixedFieldMemIcc Γ {x}) (idealInProof e x W) := fun W c l z t => by
    obtain ⟨_, ⟨γ, m, s, rfl, rfl⟩, y, -, rfl⟩ := l t
    have := mv W c _ (inv_mem m) _ y t
    rw [arithmeticActionIdentity_2] at this
    exact degreeIff.2 ⟨⟨γ, m, _, rfl, rfl⟩, this⟩
  have o : x ∈ fixedFieldMemIcc Γ {x} := xInclusion _ _ rfl
  have cl := fun Y => closedInProof_9 h v g a a' b (V := Y) (a.mvPolynomialEqAeval u).1.1
  have s : SiegelModularVarieties.F.Subvariety E.X 𝓖 (powBoundCastInjective e (fixedFieldMemIcc Γ {x}) V) := ⟨cl V w.1, w.2.1.elim fun y t => ⟨_, degreeIff.2 ⟨o, t⟩⟩,
    fun A B p q l => (w.2.2 _ _ (closedIdeal h v g a' b p u) (closedIdeal h v g a' b q u) fun y t => l (degreeIff.2 ⟨o, t⟩)).imp
      (le V A p) (le V B q)⟩
  obtain ⟨c, c1, c2⟩ := ((v.n1 _ _ _ b.n).2.2.2.2 _ s).1.1
  refine ⟨s, ((v.n1 _ _ _ a'.n).2.2.2.2 _ w).1.2 ⟨fun i => idealInProof e x (c i), fun i j l => lt_of_le_not_ge (fun _ t => (c1 l).le t)
    fun t => (c1 l).not_ge ((ge _ (c2 j).1.1 (c2 j).2).trans (le _ _ (c2 i).1.1 t)), fun i => ⟨⟨closedIdeal h v g a' b (c2 i).1.1 u,
      (c2 i).1.2.1.elim fun _ t => let ⟨_, _, y, t, _⟩ := ge _ (c2 i).1.1 (c2 i).2 t; ⟨y, t⟩, fun A B p q l => ?_⟩,
      fun y t => (degreeIff.1 ((c2 i).2 t)).2⟩⟩, le V⟩
  exact ((c2 i).1.2.2 _ _ (cl A p) (cl B q) fun z t => let ⟨s, m, y, t, k⟩ := ge _ (c2 i).1.1 (c2 i).2 t
    (l t).imp (fun t => ⟨s, m, y, t, k⟩) fun t => ⟨s, m, y, t, k⟩).imp (fun l y t => (degreeIff.1 (l t)).2) fun l y t => (degreeIff.1 (l t)).2
include zp
theorem submoduleEqAdjoin (d : ∀ W, SiegelModularVarieties.F.ClosedImpl D'.X 𝓕' W → {y | E.sd (elimBound_2 e x y) ≤ D.sd x} ∩ V ⊆ W → V ⊆ W) :
    ∃ U y, D'.SubSubmoduleCondition U y ∧ V = fixedFieldMemIcc Γ' (D'.submoduleSubmodule U y) := by
  obtain ⟨s, s1, s2⟩ := wInclusion_7 v h g a a' b u w
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := b.existsMvPolynomialAeval v zp s
  obtain ⟨y, ⟨y1Impl, y2⟩, hRLeY⟩ := not_subset.1 fun l => z2Impl (s2 Z z1Impl (d _ (closedIdeal h v g a' b z1Impl u) l))
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, elimBound_2 e x y ∈ powBoundCastInjective e (fixedFieldMemIcc Γ {x}) V := fun y m => degreeIff.2 ⟨xInclusion _ _ rfl, m⟩
  have k := powMemAddSubmonoid _ (o y y2) hRLeY
  rw [dimIdentity v.n1 b.n t] at k
  obtain ⟨G, m, rfl, l⟩ := centerInvariant h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.natDegreeEqQ _ _ (L.submoduleSpanInduction m)).2, minpolyIdentityIdentity_4 h m] at k
  have : D.sd x ≤ _ := minpolyIdentityLeFinrank (subDepLeU (iffElimElimBound h m))
  have y1Impl : E.sd (elimBound_2 e x y) ≤ D.sd x := y1Impl
  obtain ⟨f1, f2⟩ := a'.natDegreeEqQ _ _ (idealEqSubmoduleSubmodule h m).1
  exact ⟨_, y, (idealEqSubmoduleSubmodule h m).1, totalDegreeIdentity v.n1 a'.n w f1 l (by omega)⟩
end

omit v in
theorem submoduleSpanInclusion {n m : ℕ} (L : LieLattice n) (L' : LieLattice m) (P) : subringEqOver L L' P ⊆ submoduleSpanInProof_9 L L' P := by
  rintro _ ⟨U, φ, ⟨a, b⟩, c, rfl⟩
  refine ⟨U.map (LinearMap.id.prod φ.mulVecLin), ?_, ?_, fun t ⟨s, _, k⟩ => ?_⟩
  · rintro _ ⟨s, u, rfl⟩ _ ⟨t, w, rfl⟩
    exact ⟨_, a s u t w, Prod.ext rfl (c s u t w)⟩
  · refine (PureShimura.L.submoduleIff (W := (Submodule.span ℝ _).comap (LinearMap.id.prod (matrixInProof_4 φ).mulVecLin))).2
      (fun s u => Submodule.subset_span ?_) b
    exact ⟨_, ⟨s, u, rfl⟩, Prod.ext rfl (PureShimura.L.matrixIdentity_8 φ s)⟩
  · obtain rfl : s = 0 := congrArg Prod.fst k
    obtain rfl : t = 0 := (congrArg Prod.snd k).symm.trans (mulVec_zero φ)
    exact (congrArg _ (funext fun _ => Rat.cast_zero)).trans (mulVec_zero _)
omit v in
theorem elimBoundBound {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) {x y} (u : x ∈ D.X) (w : y ∈ D'.X) (a : y ∈ submoduleSpanInProof_9 D'.L D.L x) :
    E.sd (elimBound_2 e x y) ≤ D.sd x := by
  obtain ⟨G, a, b, c⟩ := a
  refine (elimBoundLeMinpolyIdentity h (G := G.map (toFunElimBound ℚ e)) ⟨(elimBoundIff h x y).2 ⟨u, w⟩, ?_, (Submodule.span_le (p := (submoduleInProof_2 _).comap (toFunElimBound ℝ e))).2 ?_ b⟩).trans
    (add_le_of_nonpos_right ((minpolyIdentityLeFinrank inf_le_left).trans ?_))
  · rintro _ ⟨p, s, rfl⟩ _ ⟨q, t, rfl⟩
    exact ⟨_, a p s q t, (elimBoundIdentity_2 h _ _ _ _).symm⟩
  · rintro _ ⟨p, s, rfl⟩
    exact (congrArg (· ∈ submoduleInProof_2 _) (elimBoundIdentity_11 p.1 p.2)).mp (L.submoduleMembership ⟨p, s, rfl⟩)
  · suffices k : submoduleInProof_2 (kroneckerMapEqTrace e (G.map (toFunElimBound ℚ e))) ⊓ D'.pp y = ⊥ from le_of_eq (by rw [Dt.minpolyIdentity, k, finrank_bot]; rfl)
    refine eq_bot_iff.2 fun t s => ?_
    have : ad D'.L ℝ y *ᵥ t = 0 := L.wMembership (W := ⊥) (U := kroneckerMapEqTrace e (G.map (toFunElimBound ℚ e))) (fun r ⟨p, i, j⟩ => c r (by
      obtain ⟨j1Impl, j2Impl⟩ : p.1 = 0 ∧ p.2 = r := (elimBoundIff_2 _ _ _ _).1 j
      rw [← j1Impl, ← j2Impl]
      exact i)) t s.1
    exact neg_eq_zero.1 ((L.mulVecLinApplyMulVecMulVecEq w s.2).symm.trans (by rw [this, mulVec_zero]))
include zp in
theorem submoduleSpanInterSubsetInterLeft (h : subringInProof D Γ 𝓕) : PtsClosedConditionCondition D.L D.y₀ Γ := fun m L' P p V w => by
  suffices k : MvPolynomialEvalCondition_8 D.L D.y₀ Γ (submoduleSpanInProof_9 D.L L' P) V → IsLeastCondition_2 D.L D.y₀ Γ V from
    ⟨fun d => k fun W c l => d W c ((inter_subset_inter_left _ (submoduleSpanInclusion _ _ P)).trans l), k⟩
  obtain ⟨E, e, valuationLtOne_3⟩ := pderivEqTotalDegree ⟨m, L', P, p⟩ D
  have a := isIntegralDistinct v.lv ((v.ixImpl ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := existsThreePosProd valuationLtOne_3 v a h.ar
  unfold Subvariety at w
  unfold MvPolynomialEvalCondition_8 IsLeastCondition_2
  rw [h.e] at w ⊢
  rw [submoduleSubmoduleIdentity_5]
  exact fun d => submoduleEqAdjoin v zp valuationLtOne_3 g (maxIdentity v a) h (maxIdentity v b) (algebraMapIdentity _) w fun W c l => d W c fun y t =>
    l ⟨elimBoundBound valuationLtOne_3 (algebraMapIdentity _) (wSubsetX w.1 t.2) t.1, t.2⟩

end PureShimura.ProjectiveEmbedding
