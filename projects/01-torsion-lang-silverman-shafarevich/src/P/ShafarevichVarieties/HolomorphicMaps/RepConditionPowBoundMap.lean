import P.ShafarevichVarieties.HolomorphicMaps.ToPChartAt
import P.ShafarevichVarieties.HolomorphicMaps.ClmCompContDiffId
import P.ShafarevichVarieties.HolomorphicMaps.ContDiffAtRestrictScalarsL

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Matrix
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge

theorem repConditionPowBoundMap : BinaryPolynomialSourceConditionSub → PosDefStarCondition → SubmonoidConditionSubmonoidCondition → SubmonoidCompletionCondition := by
  intro C op optionEquivLeftEqPolynomial n V _ _ _ G Z K X ψ F io r b fr l
  obtain ⟨it, li, -, optionEquivLeftEqPolynomial⟩ := optionEquivLeftEqPolynomial n V G Z X ψ F io
  obtain ⟨-, op⟩ := op n V G
  obtain ⟨-, -, -, -, -, -, -, -, rangeLeStar⟩ := C.repCondition n V G Z K
  obtain ⟨-, t2, t3Impl, -⟩ := C.MatrixIntermediateFieldCondition_2 n V G Z
  obtain ⟨-, x2Impl, powBoundInProof_2, -⟩ := C.MatrixIntermediateFieldCondition_2 n V G X
  obtain ⟨r1, r2, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, continuousLinearMapInProof, -, -, liftExistsNatGe⟩ := C.G2 n V G
  obtain ⟨m1, -, prodEqMul⟩ := (C.SubmoduleSpanCondition_5 K.S K.P ((C.IdealMvPolynomialCondition_5 n V G Z).2 K).1 r b fr).2.2.2.2.2.2.2.2.2.1 K.P.grpOver (by simp)
  have smImpl : ∀ {Y : submonoidInProof_2 n} {c : EtaleCoordinates n Y.M}, SourceChartAtCondition c → SourceChartAtCondition_2 c := fun {Y _} h => ((C.D1 n Y).1 _ h).1
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (smImpl hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (smImpl hc) hx).1.symm))
  have hMap_291 : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : E n → B) y, AnalyticAtCondition_2 f y → ContDiffAt ℂ ∞ f y := fun B _ _ _ f y h => by
    obtain ⟨O, p, o, m⟩ := eventually_nhds_iff.1 h
    exact (C.A0Impl _ B f O o fun z u => (p z u).differentiableWithinAt).contDiffAt (o.mem_nhds m)
  have mvPolynomialInProof_15 : ∀ {c c' z}, Pair ψ c c' z → detLog ψ c c' (c z) = c' (ψ z) := fun {c c' _} h => congrArg (fun x => c' (ψ x)) (c.left_inv h.2.2.1)
  have ev : ∀ {c c' z}, Pair ψ c c' z → ∀ᶠ y in 𝓝 (c z), detLog ψ c c' y ∈ c'.target ∧ ∀ (a : Z.M → V →L[ℂ] V) (A : X.M → V →L[ℂ] V), a (c.symm y) = A (ψ (c.symm y)) →
      G.rep (G.over ψ F a) c y = ((arithmeticEqMvPolynomial (toP c' (detLog ψ c c' y))).det * F (c.symm y)) • G.Γ (fderiv ℝ (detLog ψ c c') y) (G.toPChartAt A c' (detLog ψ c c' y) G.top) := fun {c c' z} h => by
    filter_upwards [c.open_target.mem_nhds (c.map_source h.2.2.1), ((io.1.tendsto z).comp (c.tendsto_symm h.2.2.1)).eventually (c'.open_source.mem_nhds h.2.2.2)] with y p q
    have q : ψ (c.symm y) ∈ c'.source := q
    refine ⟨c'.map_source q, fun a A e => ?_⟩
    have := (optionEquivLeftEqPolynomial c c' (c.symm y) ⟨h.1, h.2.1, c.map_target p, q⟩).2.2.1 a
    rw [c.right_inv p, e.trans (congrArg A (c'.left_inv q).symm)] at this
    exact this
  have pt : ∀ {c c' z}, Pair ψ c c' z → ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, ModelCondition_2 ν) → ContDiffAt ℝ ∞ (fun y => G.toPChartAt (G.powBoundInProof_222 k) c' y G.top) (detLog ψ c c' (c z)) ∧
      G.linearEquivOfLinearMap (fun y => G.toPChartAt (G.powBoundInProof_222 k) c' y G.top) (detLog ψ c c' (c z)) = 0 := fun {c c' z} h k p => by
    rw [mvPolynomialInProof_15 h]
    exact ((optionEquivLeftEqPolynomial c c' z h).2.2.2 k p).self_of_nhds
  have mulBoundInProof : ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, ModelCondition_2 ν) → ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.powBoundInProof_222 k (ψ z)) ∧ K.P.grpOver s = 0 := fun k p => by
    obtain ⟨s, e⟩ := (K.range _).2 (r2 (G.over ψ F fun z => G.powBoundInProof_222 k (ψ z)) fun z => by
      obtain ⟨c, c', h, h1, h2⟩ := io.2 z
      exact ⟨c, smImpl h.1, h.2.2.1, (SubmoduleFinrankCondition.smImpl continuousLinearMapInProof ((hMap_291 _ _ _ h1).restrict_scalars ℝ) ((hMap_291 _ _ _ h2).restrict_scalars ℝ) (pt h k p).1).congr_of_eventuallyEq
        ((ev h).mono fun y q => q.2 _ (G.powBoundInProof_222 k) rfl)⟩)
    refine ⟨s, e, ext _ _ fun z => ?_⟩
    obtain ⟨c, c', h, h1, h2⟩ := io.2 z
    refine ⟨c, h.1, h.2.2.1, ?_⟩
    rw [(rangeLeStar c s h.1 _ (c.map_source h.2.2.1)).1, e, map_zero]
    exact ((submoduleMatrix_9.unfoldFderivEqEq G ((ev h).mono fun y q => q.2 _ (G.powBoundInProof_222 k) rfl)).trans (op _ 0 0 0 _ _ _ h1 h2 (pt h k p).1 (pt h k p).2).1).trans (map_zero _).symm
  induction l with
  | nil =>
    refine fun _ => ⟨_, (C.hMap_34 n V G Z K _ it).1.trans (funext fun z => ?_), (C.hMap_34 n V G Z K _ it).2.2.1, (one_mulVec _).symm⟩
    show _ = F z • G.Γ (matrixIdentity_110 ψ z) G.top
    rw [(liftExistsNatGe _ (li z)).1, smul_smul]
  | cons q l ih =>
    intro h
    obtain ⟨μ, ν⟩ := q
    obtain ⟨s, s1, s2, s3Impl⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨s', s4Impl, cardGt⟩ := mulBoundInProof (((μ, ν) :: l).map Prod.snd) (List.forall_mem_map.2 fun q m => (h q m).1)
    have p : ∀ ν ∈ l.map Prod.snd, ModelCondition_2 ν := List.forall_mem_map.2 fun q m => (h q (List.mem_cons_of_mem _ m)).1
    obtain ⟨-, w, hw⟩ : SubringMulVecCondition ψ μ ν := h (μ, ν) List.mem_cons_self
    obtain ⟨a1, -, a2, -⟩ := C.K1 n V G Z K μ fun z => by
      obtain ⟨c, -, W, -, u, -⟩ := hw z
      exact ⟨c, W, u⟩
    have key : ∀ z, ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ∧ z ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep (G.over ψ F fun x => G.lieLeNorm (w x) * G.powBoundInProof_222 (l.map Prod.snd) (ψ x)) c) (c z) ∧
        G.linearEquivOfLinearMap (G.rep (G.over ψ F fun x => G.lieLeNorm (w x) * G.powBoundInProof_222 (l.map Prod.snd) (ψ x)) c) (c z) = G.rep (K.ι (K.flipCondition μ s)) c (c z) - G.rep (K.ι s') c (c z) := fun z => by
      obtain ⟨c, c', W, W', u, u', v⟩ := hw z
      have o : Pair ψ c c' z := ⟨u.1, u'.1, u.2.1, u'.2.1⟩
      have d := u'.2.2.self_of_nhds
      rw [← mvPolynomialInProof_15 o] at d
      obtain ⟨k1Impl, k2Impl⟩ := (op _ W (fun y => chartAtInProof c' (detLog ψ c c' y) (w (c.symm y))) W' _ _ _ (optionEquivLeftEqPolynomial c c' z o).1 (optionEquivLeftEqPolynomial c c' z o).2.1 (pt o _ p).1 (pt o _ p).2).2 u.2.2.self_of_nhds.1 d.1 v
      have e : G.rep (G.over ψ F fun x => G.lieLeNorm (w x) * G.powBoundInProof_222 (l.map Prod.snd) (ψ x)) c =ᶠ[𝓝 (c z)] fun y => ((arithmeticEqMvPolynomial (toP c' (detLog ψ c c' y))).det * F (c.symm y)) •
          G.Γ (fderiv ℝ (detLog ψ c c') y) (G.lieLeNorm (chartAtInProof c' (detLog ψ c c' y) (w (c.symm y))) (G.toPChartAt (G.powBoundInProof_222 (l.map Prod.snd)) c' (detLog ψ c c' y) G.top)) := (ev o).mono fun y q => by
        rw [q.2 _ ((fun _ => G.lieLeNorm (w (c.symm y))) * G.powBoundInProof_222 (l.map Prod.snd)) rfl, ((x2Impl c' (smImpl u'.1) _ q.1).1 _).2.2, (powBoundInProof_2 c' u'.1 _ q.1).2.2.2.2.2.2.2.1 fun _ => w (c.symm y)]
        rfl
      obtain ⟨q1Impl, q2Impl⟩ := (ev o).self_of_nhds
      have m := c.map_source u.2.1
      refine ⟨c, u.1, u.2.1, k1Impl.congr_of_eventuallyEq e, (submoduleMatrix_9.unfoldFderivEqEq G e).trans (k2Impl.trans ?_)⟩
      rw [show K.ι (K.flipCondition μ s) = fun x => G.flipCondition (μ x) (K.ι s x) from funext (a1 s), ((t2 c (smImpl u.1) _ m).1 fun x => G.flipCondition (μ x)).2.1, ((t3Impl c u.1 _ m).2.2.2.2.2.2.1 μ).1,
        (submoduleMatrix_9.unfoldFderivEqEq_2 G u.2.2.self_of_nhds.2).1, s1, s4Impl, q2Impl _ (G.powBoundInProof_222 (l.map Prod.snd)) rfl, q2Impl _ ((fun x => G.flipCondition (ν x)) * G.powBoundInProof_222 (l.map Prod.snd)) rfl,
        ((x2Impl c' (smImpl u'.1) _ q1Impl).1 _).2.2, ((powBoundInProof_2 c' u'.1 _ q1Impl).2.2.2.2.2.2.1 ν).1, (submoduleMatrix_9.unfoldFderivEqEq_2 G d.2).1]
      rfl
    obtain ⟨t, t1⟩ := (K.range _).2 (r2 _ fun z => (key z).imp fun c u => ⟨smImpl u.1, u.2.1, u.2.2.1⟩)
    have e : K.P.grpOver t = K.flipCondition μ s - s' := ext _ _ fun z => (key z).imp fun c u => ⟨u.1, u.2.1, by
      rw [(rangeLeStar c t u.1 _ (c.map_source u.2.1)).1, t1, u.2.2.2, map_sub]
      exact (map_sub _ _ _).symm⟩
    refine ⟨s', s4Impl, cardGt, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ← s3Impl, ← prodEqMul _ s a2 s2]
    refine funext fun i => ?_
    have := congrFun (m1 t) i
    rw [e, Completion.coe_sub, co, inner_sub_right] at this
    exact (sub_eq_zero.1 this).symm

end ProjectiveVarieties.Hodge
