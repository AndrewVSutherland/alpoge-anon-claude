import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.MulEqFderiv

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

namespace MvPolynomialHasSumCondition

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

theorem subIdentity_98 (X Y : E n →L[ℝ] E n) : G.aevalEqPolynomial (X - Y) = G.aevalEqPolynomial X - G.aevalEqPolynomial Y := by
  unfold NormedAddCommGroupNormedSpaceCond.aevalEqPolynomial
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, map_sub, map_sub, sub_mul, sub_mul]
  abel

theorem maxBound_22 : ∃ C > (0 : ℝ), ∀ X : E n →L[ℝ] E n, ‖G.aevalEqPolynomial X‖ ≤ C * ‖X‖ := by
  obtain ⟨c, hc, he⟩ : ∃ c, 0 < c ∧ ∀ ξ : E n →L[ℝ] ℂ, ‖G.e ξ‖ ≤ c * ‖ξ‖ := G.e.bound
  refine ⟨∑ j, (c * ‖totalDegreeEqElim j‖ * ‖G.a' j‖ + c * ‖cjImpl (totalDegreeEqElim j)‖ * ‖G.b' j‖) + 1, by positivity, fun X => ?_⟩
  have key : ∀ (ξ : E n →L[ℝ] ℂ) (T : V →L[ℂ] V), ‖G.e (ξ ∘L X) * T‖ ≤ c * ‖ξ‖ * ‖T‖ * ‖X‖ := by
    intro ξ T
    calc ‖G.e (ξ ∘L X) * T‖ ≤ ‖G.e (ξ ∘L X)‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ c * (‖ξ‖ * ‖X‖) * ‖T‖ := mul_le_mul_of_nonneg_right ((he _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ξ X) hc.le)) (norm_nonneg _)
      _ = c * ‖ξ‖ * ‖T‖ * ‖X‖ := by ring
  calc ‖G.aevalEqPolynomial X‖ ≤ ∑ j, (c * ‖totalDegreeEqElim j‖ * ‖G.a' j‖ + c * ‖cjImpl (totalDegreeEqElim j)‖ * ‖G.b' j‖) * ‖X‖ := by
        unfold NormedAddCommGroupNormedSpaceCond.aevalEqPolynomial
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
        rw [add_mul]
        exact add_le_add (key _ _) (key _ _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem repIdentity_22 {Z₀ Z : submonoidInProof_2 n} (K₀ : ModelInProof G Z₀) (K : ModelInProof G Z) (X₁ X₂ : K₀.S →L[ℂ] K₀.S) (e : K.S →L[ℂ] K₀.S)
    (e' : K₀.S →L[ℂ] K.S) (Y₁ Y₂ : K.S →L[ℂ] K.S) (u : K₀.S) (c : EtaleCoordinates n Z₀.M) (y : E n) :
    G.rep (K₀.ι ((X₁ - X₂ - (2 : ℂ) • depInProof_6 e e' (Y₁ + Y₂)) u)) c y = G.rep (K₀.ι (X₁ u)) c y - G.rep (K₀.ι (X₂ u)) c y -
      (2 : ℂ) • (G.rep (K₀.ι (depInProof_6 e e' Y₁ u)) c y + G.rep (K₀.ι (depInProof_6 e e' Y₂ u)) c y) := by
  simp only [NormedAddCommGroupNormedSpaceCond.rep, depInProof_6, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

variable [FiniteDimensional ℂ V]

theorem conj (h2 : ContinuousLinearMapContDiffCondition) (h3 : SingleCondition) {A P : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (X : E n →L[ℝ] E n) : G.Γ A * G.aevalEqPolynomial X * G.Γ P = G.aevalEqPolynomial (P * X * A) := by
  have h0 : X * A = A * (P * X * A) := by rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have h1 : G.Γ A * G.aevalEqPolynomial X = G.aevalEqPolynomial (P * X * A) * G.Γ A := ((h3 n V G).2.2.2.1 A X (P * X * A) h0).1
  have h4 : G.Γ (P * A) = G.Γ A * G.Γ P := (h2 n V G).2.1 P A
  have h5 : G.Γ 1 = 1 := (h2 n V G).1
  rw [h1, mul_assoc, ← h4, hl, h5, mul_one]

theorem valuationIdentity_4 (h2 : ContinuousLinearMapContDiffCondition) (h3 : SingleCondition) {A P A' P' X M : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (hl' : P' * A' = 1) (hr' : A' * P' = 1) (hX : normLeSingle X = normLeSingle M) (w : V) :
    (G.Γ A * G.N * G.Γ P) w - (G.Γ A' * G.N * G.Γ P') w -
      (2 : ℂ) • ((G.Γ A' * G.flipCondition M * G.Γ P') w + (G.Γ A' * G.flipCondition_2 M * G.Γ P') w) =
      (-I) • G.aevalEqPolynomial (P * Jm n * A - P' * Jm n * A' - P' * (Jm n * X - X * Jm n) * A') w := by
  have hN : G.N = (-I) • G.aevalEqPolynomial (Jm n) := (h3 n V G).2.2.2.2.1
  have hk : G.flipCondition M = G.flipCondition X := by unfold NormedAddCommGroupNormedSpaceCond.flipCondition; rw [hX]
  have hk' : G.flipCondition_2 M = G.flipCondition_2 X := by unfold NormedAddCommGroupNormedSpaceCond.flipCondition_2; rw [hX]
  have h5 : (-I) • G.aevalEqPolynomial (Jm n * X - X * Jm n) = (2 : ℂ) • (G.flipCondition X + G.flipCondition_2 X) :=
    ((h3 n V G).2.2.2.2.2.2.2.2.2.2.2.2 X).2.2
  have oneMemPow : G.Γ A * G.N * G.Γ P = (-I) • G.aevalEqPolynomial (P * Jm n * A) := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl hr]
  have powBoundInProof : G.Γ A' * G.N * G.Γ P' = (-I) • G.aevalEqPolynomial (P' * Jm n * A') := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl' hr']
  have oneBound : (2 : ℂ) • (G.Γ A' * G.flipCondition X * G.Γ P' + G.Γ A' * G.flipCondition_2 X * G.Γ P') =
      (-I) • G.aevalEqPolynomial (P' * (Jm n * X - X * Jm n) * A') := by
    rw [← conj G h2 h3 hl' hr', ← smul_mul_assoc (-I), ← mul_smul_comm (-I), h5, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul]
  have mulBoundInProof_4 : (2 : ℂ) • ((G.Γ A' * G.flipCondition X * G.Γ P') w + (G.Γ A' * G.flipCondition_2 X * G.Γ P') w) =
      (-I) • G.aevalEqPolynomial (P' * (Jm n * X - X * Jm n) * A') w := congrArg (fun T : V →L[ℂ] V => T w) oneBound
  rw [hk, hk', mulBoundInProof_4, oneMemPow, powBoundInProof, subIdentity_98, subIdentity_98]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]

variable {G}

theorem repEqFderiv_2 (h : BinaryPolynomialSourceConditionSub) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {O : Set B}
    {Z : B → submonoidInProof_2 n} {Z₀ : submonoidInProof_2 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
    {𝓢 : Set (∀ t, (Z t).M → ℂ)} {D : Set (E n × B)} {c₀ : EtaleCoordinates n Z₀.M} {c : ∀ t : O, EtaleCoordinates n (Z t).M}
    {φ : E n × B → E n} (hm : SubmonoidIsOpenIsOpenChartAtData O Z Z₀ Φ μ 𝓢) (hl : SubmonoidEtaleCoordinatesIsOpenData O Z Z₀ Φ μ 𝓢 D c₀ c φ) {K₀ : ModelInProof G Z₀}
    {K : ∀ t, ModelInProof G (Z t)} {e : ∀ t, (K t).S →L[ℂ] K₀.S} {e' : ∀ t, K₀.S →L[ℂ] (K t).S}
    (hp : ∀ t : O, TargetRepCondition K₀ (K t) (Φ t) (e t) ∧ TargetRepCondition (K t) K₀ (Φ t).symm (e' t)) (t : B) (ht : t ∈ O) (y : E n)
    (hy : (y, t) ∈ D) : ∃ P : E n →L[ℝ] E n, P * fderiv ℝ (fun y' => φ (y', t)) y = 1 ∧
      fderiv ℝ (fun y' => φ (y', t)) y * P = 1 ∧ φ (y, t) ∈ (c ⟨t, ht⟩).target ∧
      ∀ X a, (K t).SubmoduleCondition_5 X a → ∀ u, G.rep (K₀.ι (depInProof_6 (e t) (e' t) X u)) c₀ y =
        (G.Γ (fderiv ℝ (fun y' => φ (y', t)) y) * G.toPChartAt a (c ⟨t, ht⟩) (φ (y, t)) * G.Γ P) (G.rep (K₀.ι u) c₀ y) := by
  have hytImpl : y ∈ c₀.target := (hl.sub hy).1
  have hx : c₀.symm y ∈ c₀.source := c₀.map_target hytImpl
  have hxy : c₀ (c₀.symm y) = y := c₀.right_inv hytImpl
  have hs : Φ ⟨t, ht⟩ (c₀.symm y) ∈ (c ⟨t, ht⟩).source := (hl.eq ⟨t, ht⟩ y hy).1
  have hφ : c ⟨t, ht⟩ (Φ ⟨t, ht⟩ (c₀.symm y)) = φ (y, t) := (hl.eq ⟨t, ht⟩ y hy).2
  have hd : ChartAtSubmonoidCondition (Φ ⟨t, ht⟩) := (h.Vleft n Z₀ B O Z Φ μ 𝓢 hm ⟨t, ht⟩).1
  have s0 : SourceChartAtCondition_2 c₀ := ((h.D1 n Z₀).1 c₀ hl.sourceInProof_4).1
  have st : SourceChartAtCondition_2 (c ⟨t, ht⟩) := ((h.D1 n (Z t)).1 (c ⟨t, ht⟩) (hl.differentiableAtGtTop ⟨t, ht⟩)).1
  have constantCoeffEqAdd : SourceChartAtCondition_2 (pNeNatDegree_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) := ((h.colIdentityMemValuationSubring n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 hd).2 _ st
  have hxb : c₀.symm y ∈ (pNeNatDegree_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)).source := by
    unfold pNeNatDegree_2
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hs⟩
  have hb : pNeNatDegree_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩) (c₀.symm y) = φ (y, t) := hφ
  have hA : algebraicIndependentEqZero c₀ (pNeNatDegree_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) y = fderiv ℝ (fun y' => φ (y', t)) y := by
    unfold algebraicIndependentEqZero
    apply Filter.EventuallyEq.fderiv_eq
    have h1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D :=
      (Continuous.prodMk_left t).continuousAt.eventually (hl.isOpen.mem_nhds hy)
    filter_upwards [h1] with y' hy'
    exact (hl.eq ⟨t, ht⟩ y' hy').2
  have l1 := ((h.D1 n Z₀).2.2.2.1 c₀ _ s0 constantCoeffEqAdd _ ⟨hx, hxb⟩).2.2.2.2.1
  have l2Impl := ((h.D1 n Z₀).2.2.2.1 _ c₀ constantCoeffEqAdd s0 _ ⟨hxb, hx⟩).2.2.2.2.1
  rw [hxy, hA, hb] at l1 l2Impl
  refine ⟨algebraicIndependentEqZero (pNeNatDegree_2 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) c₀ (φ (y, t)), l1, l2Impl, hφ ▸ (c ⟨t, ht⟩).map_source hs, fun X a ha u => ?_⟩
  have h1 := (h.subIff n V G (Z (⟨t, ht⟩ : O)) (K (⟨t, ht⟩ : O)) Z₀ K₀ (Φ ⟨t, ht⟩) hd (e t) (e' t) (hp ⟨t, ht⟩).1
    (hp ⟨t, ht⟩).2).2 X a ha (c ⟨t, ht⟩) c₀ st s0 _ hx hs u
  rw [hxy, hA, hφ] at h1
  exact h1

end MvPolynomialHasSumCondition

theorem depCondition_2 : BinaryPolynomialSourceConditionSub → DepCondition_11 := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine isLittleO_norm_right.1 ?_
  refine ((h.hMap_22 n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) (fun _ => norm_nonneg _)).1 _ fun x => ?_
  obtain ⟨D, c₀, c, φ, hl, hx, hD⟩ := hm.loc x s hs
  refine ⟨c₀, ((h.D1 n Z₀).1 c₀ hl.sourceInProof_4).1, hx, fun ε hε => ?_⟩
  obtain ⟨C, hC, hderImpl⟩ := MvPolynomialHasSumCondition.maxBound_22 G
  obtain ⟨hA, hA'⟩ := h.valueEqZero_27 n B D φ hl.isOpen hl.smooth hl.holo
  have hu : ∀ q ∈ D, IsUnit ((fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q) := by
    intro q hq
    obtain ⟨P, h1, h2, -⟩ := MvPolynomialHasSumCondition.repEqFderiv_2 h hm hl hp q.2 (hl.sub hq).2 q.1 hq
    exact ⟨⟨_, P, h2, h1⟩, rfl⟩
  filter_upwards [MulConstContDiffAtRingInverseTheory.mulEqFderiv hl.isOpen hA hu (Jm n) hD (div_pos hε hC)] with q hq u
  obtain ⟨y, t⟩ := q
  obtain ⟨hq1Impl, hq2Impl, hq3⟩ := hq
  have ht : t ∈ O := (hl.sub hq1Impl).2
  obtain ⟨P, p1, p2, hEvalGtElim, hP⟩ := MvPolynomialHasSumCondition.repEqFderiv_2 h hm hl hp t ht y hq1Impl
  obtain ⟨P', p1', p2', hPs, hP'⟩ := MvPolynomialHasSumCondition.repEqFderiv_2 h hm hl hp s hs y hq2Impl
  obtain ⟨X, hX1, hX2⟩ := hl.elimGt ⟨s, hs⟩ y (t - s) hq2Impl
  have hb : ‖P * Jm n * fderiv ℝ (fun y' => φ (y', t)) y - P' * Jm n * fderiv ℝ (fun y' => φ (y', s)) y -
      P' * (Jm n * X - X * Jm n) * fderiv ℝ (fun y' => φ (y', s)) y‖ ≤ ε / C * ‖t - s‖ :=
    hq3 P P' X p1 p1' (hX2.trans ((hA' (y, s) hq2Impl).2 (t - s)).2.symm)
  have matrixInProof_63 : ∀ r, (K r).SubmoduleCondition_5 (K r).P.N fun _ => G.N := fun r =>
    (h.repCondition n V G (Z r) (K r)).1 _ ((h.MatrixIntermediateFieldCondition_2 n V G (Z r)).2.2.2.1 _ List.mem_cons_self)
  have kkImpl := h.K1 n V G (Z s) (K s) (μ s (t - s)) ((h.Vleft n Z₀ B O Z Φ μ 𝓢 hm ⟨s, hs⟩).2.1 _)
  have d1 := (h.MatrixIntermediateFieldCondition_2 n V G (Z t)).2.2.1 _ (hl.differentiableAtGtTop ⟨t, ht⟩) _ hEvalGtElim
  have d2 := (h.MatrixIntermediateFieldCondition_2 n V G (Z s)).2.2.1 _ (hl.differentiableAtGtTop ⟨s, hs⟩) _ hPs
  have e1 := hP _ _ (matrixInProof_63 t) u
  have e2 := hP' _ _ (matrixInProof_63 s) u
  have e3Impl := hP' _ _ kkImpl.1 u
  have e4 := hP' _ _ kkImpl.2.1 u
  rw [d1.2.2.1] at e1
  rw [d2.2.2.1] at e2
  rw [(d2.2.2.2.2.2.2.1 _).1] at e3Impl
  rw [(d2.2.2.2.2.2.2.1 _).2] at e4
  have key := MvPolynomialHasSumCondition.repIdentity_22 G K₀ (K s) (depInProof_6 (e t) (e' t) (K t).P.N) (depInProof_6 (e s) (e' s) (K s).P.N) (e s) (e' s)
    ((K s).flipCondition (μ s (t - s))) ((K s).flipCondition_2 (μ s (t - s))) u c₀ y
  rw [e1, e2, e3Impl, e4] at key
  have keyImpl := key.trans (MvPolynomialHasSumCondition.valuationIdentity_4 G h.G2 h.MvPolynomialIdealCondition p1 p2 p1' p2' hX1 _)
  refine (congrArg norm keyImpl).le.trans ?_
  rw [norm_smul, norm_neg, norm_I, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((hderImpl _).trans ?_) (norm_nonneg _))
  calc C * _ ≤ C * (ε / C * ‖t - s‖) := mul_le_mul_of_nonneg_left hb hC.le
    _ = ε * ‖t - s‖ := by field_simp

end ProjectiveVarieties.Hodge
