import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
import P.ShafarevichVarieties.ProjectiveImmersions.AnalyticAtGt
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge.hMap_20
variable {n N d k : ℕ} {J : Type}
section
variable {Z : submonoidInProof_2 n} {G ξ : J → addSubmonoidInProof N} {ε : Z.M → FlipCondition N} {κ : Z.M → ℝ → FlipCondition N} {c c' : EtaleCoordinates n Z.M} {W W' : E n → E n} {p Y p' Y' : E n → E N} {x : Z.M}

def Dt (G ξ : J → addSubmonoidInProof N) (ε : Z.M → FlipCondition N) (κ : Z.M → ℝ → FlipCondition N) (c : EtaleCoordinates n Z.M) (W : E n → E n) (p Y : E n → E N) (x : Z.M) : Prop := Loc G ξ ε c p Y x ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ ∃ γ : ℝ → E N, γ 0 = p y ∧ HasDerivAt γ (Y y + fderiv ℂ p y (W y)) 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), continuousLinearMapProj (γ τ) = κ (c.symm y) τ

theorem idealMembership_2 (pt : TopologicalSpaceAddSubmonoid) (h : Dt G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), Dt G ξ ε κ c W p Y (c.symm y) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  filter_upwards [((pt n N 0 J Z.M G ε c c p p x).1 h2).2, h3.eventually_analyticAt, h4.eventually_nhds, h5.eventually_nhds, c.eventually_right_inverse' h2.1] with y a1 a2 a3 a4Impl e
  refine ⟨⟨h1, a1, ?_, ?_⟩, ?_⟩ <;> rw [e]
  exacts [a2, a3, a4Impl]

theorem filterUpwardsContinuousAt_2 (pt : TopologicalSpaceAddSubmonoid) (h : Dt G ξ ε κ c W p Y x) : ∀ᶠ x' in 𝓝 x, Dt G ξ ε κ c W p Y x' := by
  filter_upwards [(c.continuousAt h.1.2.1.1).eventually (idealMembership_2 pt h), c.eventually_left_inverse h.1.2.1.1] with z a e
  rwa [e] at a

theorem smImpl (fl : PosDefMatrixCondition) (h : Dt G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (evalEqZero_12 p Y) y := by
  filter_upwards [h.1.2.1.2, h.1.2.2.1.eventually_analyticAt] with y a b
  exact (fl n N p Y y a.1).2.2.2.2.2.1 (b.contDiffAt.restrict_scalars ℝ)

theorem fderivEqAdd (fl : PosDefMatrixCondition) {y : E n} (i : AnalyticAtFderivCondition_2 p y) (w : E n) : evalEqZero_12 p (fun _ => Y y + fderiv ℂ p y w) y = w + evalEqZero_12 p Y y := by
  refine ((fl n N p _ y i).2.2.2.2.1 _).2 fun u => ?_
  have e : Y y + fderiv ℂ p y w - fderiv ℂ p y (w + evalEqZero_12 p Y y) = Y y - fderiv ℂ p y (evalEqZero_12 p Y y) := by
    rw [map_add]
    abel
  exact (congrArg (matrixInProof_140 (p y) · (fderiv ℂ p y u)) e).trans (((fl n N p Y y i).2.2.2.2.1 _).1 rfl u)

theorem valuationSubringIffValuation (fl : PosDefMatrixCondition) (pt : TopologicalSpaceAddSubmonoid) (h : Dt G ξ ε κ c W p Y x) (h' : Dt G ξ ε κ c' W' p' Y' x) :
    (W' + evalEqZero_12 p' Y') (c' x) = algebraicIndependentEqZero c c' (c x) ((W + evalEqZero_12 p Y) (c x)) := by
  obtain ⟨-, a, s, mulBoundInProof, hs⟩ := (pt n N 0 J Z.M G ε c c' p p' x).2 ((pt n N 0 J Z.M G ε c c p p x).1 h.1.2.1).1 ((pt n N 0 J Z.M G ε c' c' p' p' x).1 h'.1.2.1).1
  have l := c.left_inv h.1.2.1.1
  have l' := c'.left_inv h'.1.2.1.1
  have i := h.1.2.1.2.self_of_nhds
  have i' := h'.1.2.1.2.self_of_nhds
  obtain ⟨-, γ, g0Impl, g1, g2⟩ := h.2.self_of_nhds
  obtain ⟨-, γ', mInProof_2, subalgebraCoreCondition, hMulLeMulOfNonnegRightIdentity_2⟩ := h'.2.self_of_nhds
  rw [l] at g2
  rw [l'] at hMulLeMulOfNonnegRightIdentity_2
  have z := hs.self_of_nhds.2
  rw [l] at z
  obtain ⟨b, hb⟩ := diagonalEqZero (s := s (c x)) g1 subalgebraCoreCondition (mInProof_2.trans_ne i'.2.1.1) (by rw [g0Impl, mInProof_2, z])
    ((g2.and hMulLeMulOfNonnegRightIdentity_2).mono fun τ u i j => congrFun (congrFun (u.1.trans u.2.symm) i) j)
  have e : (c' ∘ c.symm) (c x) = c' x := congrArg c' l
  have := ((fl n N p (fun _ => Y (c x) + fderiv ℂ p (c x) (W (c x))) (c x) i.1).2.2.2.2.2.2.2 p' (fun _ => Y' (c' x) + fderiv ℂ p' (c' x) (W' (c' x))) (c' ∘ c.symm) s b
    (by rw [e]; exact i'.1) a mulBoundInProof (hs.mono fun _ u => u.2)).2 (hb.trans (by rw [g0Impl]))
  rw [e, fderivEqAdd fl i.1, fderivEqAdd fl i'.1] at this
  exact this

theorem andMono_3 {μ ν : Z.M → E n →L[ℝ] E n} (h : AbsoluteValueCastCondition μ c W x) (h' : AbsoluteValueCastCondition ν c W' x) : AbsoluteValueCastCondition (μ + ν) c (W + W') x := by
  refine ⟨h.1, h.2.1, (h.2.2.and h'.2.2).mono fun y ⟨a, b⟩ => ⟨a.1.add b.1, ?_⟩⟩
  have e : chartAtToP (μ + ν) c y = chartAtToP μ c y + chartAtToP ν c y := by
    simp only [chartAtToP, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have u : ∀ X Y : E n →L[ℝ] E n, normLeSingle (X + Y) = normLeSingle X + normLeSingle Y := fun X Y => analyticAtGt_6 _ X Y
  rw [e, fderiv_add (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), u, u, a.2, b.2]

theorem linearIndependentIdentity (fl : PosDefMatrixCondition) (pt : TopologicalSpaceAddSubmonoid) (co : EtaleCoordinatesSourceCondition) (κ : Z.M → ℝ → FlipCondition N) {μ₀ : Z.M → E n →L[ℝ] E n} (h₀ : IsHomogeneousEtaleCoordinates (n := n) d G ξ ε μ₀) :
    ∃ μ' : Z.M → E n →L[ℝ] E n, (∀ c W p Y x, Dt G ξ ε κ c W p Y x → AbsoluteValueCastCondition μ' c W x) ∧
      ((∀ x, ∃ c W p Y, Dt G ξ ε κ c W p Y x) → ∀ μ, IsHomogeneousEtaleCoordinates (n := n) d G ξ ε μ → ModelCondition_3 (μ' - μ)) := by
  obtain ⟨c1, c2⟩ := co n Z (fun c U x => ∃ W p Y, Dt G ξ ε κ c W p Y x ∧ U = W + evalEqZero_12 p Y) (by
    rintro c _ x ⟨W, p, Y, h, rfl⟩
    refine ⟨h.1.1, h.1.2.1.1, ?_⟩
    filter_upwards [h.2, smImpl fl h, idealMembership_2 pt h] with y a b e
    exact ⟨a.1.add b, W, p, Y, e, rfl⟩)
  obtain ⟨ν, hν⟩ := c1 (by
    rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    have z : ∀ᶠ y in 𝓝 (c x), (W' + evalEqZero_12 p' Y') (c' (c.symm y)) - algebraicIndependentEqZero c c' y ((W + evalEqZero_12 p Y) y) = 0 := by
      filter_upwards [idealMembership_2 pt h, (c.tendsto_symm h.1.2.1.1).eventually (filterUpwardsContinuousAt_2 pt h'), c.eventually_right_inverse' h.1.2.1.1] with y a b e
      have := valuationSubringIffValuation fl pt a b
      rw [e] at this
      exact sub_eq_zero.2 this
    exact z.eventually_nhds.mono fun y a => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq a)
  have l : ∀ c W p Y x, Dt G ξ ε κ c W p Y x → AbsoluteValueCastCondition (μ₀ + ν) c W x := fun c W p Y x h => by
    have := andMono_3 (h₀.2.2 c p Y x h.1) (hν c _ x ⟨W, p, Y, h, rfl⟩)
    rwa [show -evalEqZero_12 p Y + (W + evalEqZero_12 p Y) = W by abel] at this
  refine ⟨μ₀ + ν, l, fun a μ h => c2 ?_ _ _ fun x => ?_⟩
  · rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    exact valuationSubringIffValuation fl pt h h'
  · obtain ⟨c, W, p, Y, b⟩ := a x
    exact ⟨c, W, _, l c W p Y x b, h.2.2 c p Y x b.1, W, p, Y, b, sub_neg_eq_add _ _⟩
end

variable {G : E k → J → addSubmonoidInProof N} {O : Set (E k)} {Z : E k → submonoidInProof_2 n} {ε : ∀ t, (Z t).M → FlipCondition N} {s : E k} {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {D : Set (E n × E k)}
  {c₀ : EtaleCoordinates n (Z s).M} {c : ∀ t : O, EtaleCoordinates n (Z t).M} {φ : E n × E k → E n} {P : E n × E k → E N}

def comapIffValuation (ε : ∀ t, (Z t).M → FlipCondition N) (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (t : O) (v : E k) (x : (Z t).M) (τ : ℝ) : FlipCondition N :=
  if h : t.1 + τ • v ∈ O then ε (t.1 + τ • v) (Φ ⟨_, h⟩ ((Φ t).symm x)) else 0

theorem existsMvPolynomialIdeal (m : AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P) (t : O) (v : E k) {ξ : J → addSubmonoidInProof N} {y : E n} (hy : (y, t.1) ∈ D)
    (l : Loc (G t) ξ (ε t) (c t) (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y))) : ∃ W,
      Dt (G t) ξ (ε t) (comapIffValuation ε Φ t v) (c t) W (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y)) ∧
        fderiv ℝ W (φ (y, t)) ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y := by
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph (E n) (E n), ∀ y, (y, t.1) ∈ D → y ∈ e.source ∧ e y = φ (y, t) ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det :=
    ⟨c₀.symm.trans ((Φ t).toOpenPartialHomeomorph.trans (c t)), fun y a => ⟨⟨(m.sub a).1, trivial, (m.eq t y a).2.1.1⟩, (m.eq t y a).1, m.det _ a⟩⟩
  obtain ⟨i1Impl, i2Impl⟩ := fderivIdentity m.isOpen m.smooth hy e he v
  refine ⟨_, ⟨l, ?_⟩, i2Impl⟩
  rw [(m.eq t y hy).1]
  refine i1Impl.mono ?_
  rintro _ ⟨z, a, rfl⟩
  have u : e.symm (φ (z, t)) = z := by rw [← (he z a).2.1, e.left_inv (he z a).1]
  refine ⟨contDiffAtGtFderiv_2 m.isOpen m.smooth a e he v, fun τ => P (φ (z, t.1 + τ • v), t.1 + τ • v), by simp, ?_, (evalIdentity_48 m.isOpen a v).mono fun τ b => ?_⟩
  · simp only [u]
    exact powIffCast m.isOpen m.smooth a (m.eq t z a).2.2.2.1 v
  · have o : t.1 + τ • v ∈ O := (m.sub b).2
    have q := m.eq ⟨_, o⟩ z b
    have r := q.2.1.2.self_of_nhds.2.2.1
    rw [(c ⟨_, o⟩).left_inv q.2.1.1, q.1] at r
    rw [comapIffValuation, dif_pos o, ← (m.eq t z a).1, (c t).left_inv (m.eq t z a).2.1.1, Homeomorph.symm_apply_apply]
    exact r
end hMap_20

open hMap_20 in
theorem toSubmoduleMap : PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → EtaleCoordinatesSourceCondition → AddSubmonoidIsHomogeneousCondition → IsOpenSourceCondition_2 → AddSubmonoidEtaleCoordinates → ElimGtCondition := by
  intro fl pt co polynomialMvPolynomial_3 toSubmoduleInProof_2 cl n N k d a b J _ U G Z ε evalEqZero_3 pj s hs
  obtain ⟨O, isOpenInProof_34, overSpec_2, hEvalIdentity_4, Φ, mv⟩ := toSubmoduleInProof_2 n N k d a b J U G Z ε evalEqZero_3 pj s hs
  have vr := polynomialMvPolynomial_3.2 n N k d a b J U G Z ε evalEqZero_3 pj
  have uniformPointsSucc := fun D c₀ c φ P (m : AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => existsMvPolynomialIdeal m t v hy ((vr t (hEvalIdentity_4 t.2) v).2 (c t) P _ (m.differentiableAtGtTop t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, Dt (G t) (elimGt d G t v) (ε t) (comapIffValuation ε Φ ⟨t, h⟩ v) c W p Y x → AbsoluteValueCastCondition μ' c W x) ∧
      ∀ μ, IsHomogeneousEtaleCoordinates (n := n) d (G t) (elimGt d G t v) (ε t) μ → ModelCondition_3 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (hEvalIdentity_4 h) v).1
      obtain ⟨μ', u, w⟩ := linearIndependentIdentity fl pt co (comapIffValuation ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, subfieldInProof_10⟩ := mv x t h
      obtain ⟨W, e, -⟩ := uniformPointsSucc D c₀ c φ P m ⟨t, h⟩ v _ subfieldInProof_10
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨O, overSpec_2, hEvalIdentity_4, Φ, μ', ⟨isOpenInProof_34, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (hEvalIdentity_4 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, subfieldInProof_10⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.sourceInProof_4, m.differentiableAtGtTop, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => matrixInProof_140 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, subfieldInProof_10⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => continuousOnGtFderiv_2 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) matrixInProof_140 (fun _ _ _ => rfl) _ _
    · have := ((pj t (hEvalIdentity_4 t.2)).metric _ _ _ (m.differentiableAtGtTop t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [finiteDimensionalAdjoin, natAbsEqFactorial, evalIffAeval (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := uniformPointsSucc D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, subfieldInProof_10⟩ := mv x t t.2
    have q := m.eq t _ subfieldInProof_10
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.sourceInProof_4, m.differentiableAtGtTop t, q.2.2.1, q.2.1, ?_, (aevalEqEval m.isOpen subfieldInProof_10).mono fun y a => contDiffAtInProof_2 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end ProjectiveVarieties.Hodge
