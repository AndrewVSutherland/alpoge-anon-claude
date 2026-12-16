import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
namespace N
theorem matrixAddApply {T U : ℂ → Pt (g + r)} (hT : MetricBallCondition_3 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ S fun i j => T t i j) (toFunFinsupp : ∀ t, U t = T t + distBound_6 g (Matrix.of (S (T t)))) :
    OpensDifferentiableAtToMulData (existsNeZeroInjective U) := fun p => by
  simp only [existsNeZeroInjective, toFunFinsupp, Matrix.add_apply, distBound_6, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm p.1 = i, finSumFinEquiv.symm p.2 = j
  refine (hT.1 p).fun_add ?_
  rcases i with i | i <;> rcases j with j | j
  iterate 3 exact differentiableOn_const (0 : ℂ)
  exact fun t h => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((h1 t h).comp_of_eq (analyticOnNhdGtBall hT t h) rfl) i)
    j).differentiableAt.differentiableWithinAt
theorem submoduleMatrixBound_3 (l : submoduleFrame) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {p : Pt (g + r)} (hp : p ∈ detEqUniv g r) :
    (submoduleMatrix_6 ℂ 𝔲).map (arithmeticActionIdentity_3 ℂ g r) ≤ evalEqCoeff (detNeAlgebraMap g 𝔲) p := by
  rintro _ ⟨S, d1, rfl⟩
  obtain ⟨-, m1, -, prodEqMul⟩ := ((l.extInProof_3 g r).2.2 p hp).2.2.2.2.2 𝔲 hu
  obtain ⟨𝒬, q1Impl, q2Impl⟩ := l.conjInProof_43 g r _ _ m1
  refine q2Impl _ fun P hP => ?_
  rw [funext fun t : ℂ => q1Impl P hP (p + t • arithmeticActionIdentity_3 ℂ g r S) (prodEqMul.ge ⟨_, Submodule.smul_mem _ t d1, by rw [← map_smul]; rfl⟩),
    deriv_const]
theorem analyticAtGt_28 {T : ℂ → Pt (g + r)} (hT : MetricBallCondition_3 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h : AnalyticAt ℂ S (T 0)) {P : Pt (g + r) → Prop} (h' : ∀ᶠ p in 𝓝[detEqUniv g r] (T 0), P p) :
    ∀ᶠ t in 𝓝 0, (AnalyticAt ℂ S fun i j => T t i j) ∧ P (T t) :=
  have c := (analyticOnNhdGtBall hT 0 (mem_ball_self one_pos)).continuousAt
  (c.eventually h.eventually_analyticAt).and (((tendsto_nhdsWithin_iff (f := T)).2
    ⟨c, eventually_of_mem (ball_mem_nhds _ one_pos) hT.2⟩).eventually h')
end N
open N

theorem monoDepGt_12 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (ju : SubringClosedCondition_3) (jt : SubmoduleInrInlCondition) : SubringClosedCondition_2 := fun g =>
    PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (b.extInProof_13 g) (ju g)) (jt g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, jt⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.conjInProof_11 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, hZImpl⟩ := s1 _ hp
  obtain ⟨s3Impl, -, -, S, s4Impl, cardGt⟩ := s2 Z _ hZImpl
  obtain ⟨T, hT, e0, r1, -, r2, addBound⟩ := submoduleSubmoduleMembership l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ submoduleMatrix_6 ℂ 𝔲 ∧ p + distBound_6 g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (analyticAtGt_28 hT₁ s4Impl cardGt)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact yMemSubmoduleSubmodule _ hp)⟩
  rw [e0] at hp s3Impl t2 ⊢
  have m := fun T h => ((l.extInProof_3 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, toFunFinsupp⟩ : ∃ U : ℂ → Pt (g + r), ∀ t, U t = T t + distBound_6 g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, toFunFinsupp t⟩
  have a3 := matrixAddApply hT (fun t h => (r1 t h).2.1) toFunFinsupp
  have a4Impl := a1 0 z0
  have w := fun T T' h h' => ((l.extInProof_12 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.conjInProof_4 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((jt r 𝔲 D V hV _ hp).1 _ a4Impl.1 ((D.sep _ hp _ a4Impl.1).2 (xMembership _ a4Impl))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (s3Impl a4Impl) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [toFunFinsupp]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 b1Impl b2Impl => finrankInProof_4 G hT.1 a3 (r2 _ h2) (U := evalEqCoeff (𝔩 ⊓ lieInProof_2 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (addBound _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp a4Impl, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact yMemSubmoduleSubmodule _ (hT.2 t ht)
  rw [((l.extInProof_12 g r _ _ b1Impl).2.2.2.1 _ ((m _ a4Impl.1).1.inlEqMvPolynomial l)).2.2.1]
  exact ⟨evalRenameRenameMem l h b1Impl b2Impl, submoduleSpanMonoLe_2 le_sup_right _ (submoduleMatrixBound_3 l D.symm a4Impl.1 (uMembership_11 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [toFunFinsupp, add_sub_cancel_left]; rfl⟩))⟩
end OptimalSubvarieties
