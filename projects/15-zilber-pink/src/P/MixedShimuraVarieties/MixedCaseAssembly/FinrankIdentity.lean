import P.MixedShimuraVarieties.MixedCaseAssembly.Germ

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

def finrankIdentity {G : ℕ} (F : matrixSymplecticGroup G ℂ) (A B : Pt G) : Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ := F * (fromRows A B : Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ)
theorem frameMembership {G n : ℕ} (F : matrixSymplecticGroup G ℂ) (t : Fin n → ℂ) (Ξ : Fin n → Pt G) (a : idealMvPowerSeries_2 G) (j : Fin G) :
    finrankIdentity F 1 (∑ s, t s • Ξ s) a j = finrankIdentity F 1 0 a j + ∑ s, t s * finrankIdentity F 0 (Ξ s) a j := by
  have : fromRows (1 : Pt G) (∑ s, t s • Ξ s) = fromRows 1 0 + ∑ s, t s • fromRows 0 (Ξ s) := by
    ext (a | a) a' <;> simp [Matrix.sum_apply]
  rw [finrankIdentity, this, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, finrankIdentity]
theorem matrixIdentity_1127 {G : ℕ} (T k : Pt G) (i j : Fin G) :
    (matrixInProof_37 T * k) (inl i) j = (T * k) i j ∧ (matrixInProof_37 T * k) (inr i) j = k i j := by simp [matrixInProof_37, fromRows_mul]
theorem matrixIdentity_396 {G n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →L[ℂ] normedAddCommGroupNormedSpace_2 G) (Λ : Pt G →ₗ[ℂ] V)
    (a : Fin n → ℂ) : Λ (Matrix.of (f a)) = ∑ j, a j • Λ (Matrix.of (f (Pi.single j 1))) := by
  have : Matrix.of (f a) = ∑ j, a j • Matrix.of (f (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    ext i j
    simp only [map_smul, of_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [this, map_sum, map_smul]
theorem matrixIdentity_579 (l : submoduleFrame) {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {𝔮 : Lie (g + r)} (hu : detNeAlgebraMap g 𝔲 ≤ 𝔮) {u z : ℕ}
    {S : Fin u → subalgebraInProof_3 r ℚ} (S1 : ∀ i, S i ∈ 𝔲) (S2Impl : ∀ a : Fin u → ℂ, ∑ i, a i • matrixInProof_12 (matrixInProof_4 (S i)) = 0 → ∀ i, a i = 0)
    {p : Pt (g + r)} {β : (Fin z → ℂ) → Pt (g + r)} {ρ : ℝ} (hρ : 0 < ρ)
    (b1Impl : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ))
    (b2Impl : ∀ w ∈ Metric.ball (0 : Fin z → ℂ) ρ, IntegralIdentityLogCondition 𝔮 (β w) ∧ β w ∈ D.detLog F.AlgebraicNumbersImpl p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ evalEqCoeff (detNeAlgebraMap g 𝔲) (β w) → y = 0) :
    ∃ B : (Fin (z + u) → ℂ) → normedAddCommGroupNormedSpace_2 (g + r), ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w ∧
      (IntegralIdentityLogCondition 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.detLog F.AlgebraicNumbersImpl p) ∧ (∀ a, fderiv ℂ B w a = 0 → ∀ i, a i = 0) ∧
      ∀ i, Matrix.of (fderiv ℂ B w (Pi.single (Fin.natAdd z i) 1)) = distBound_6 g ((Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 (S i))) := by
  let S' : Fin u → Pt r := fun i => (Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 (S i))
  let R : (Fin (z + u) → ℂ) →L[ℂ] Fin z → ℂ := ContinuousLinearMap.pi fun i => .proj (Fin.castAdd u i)
  let L : (Fin (z + u) → ℂ) →L[ℂ] normedAddCommGroupNormedSpace_2 (g + r) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd z i)).smulRight (fun a a' => distBound_6 g (S' i) a a')
  have eL : ∀ w, Matrix.of (L w) = distBound_6 g (∑ i, w (Fin.natAdd z i) • S' i) := fun w => by
    refine Eq.trans ?_ (map_sum (toFunDistBound g r) _ _).symm
    simp only [map_smul, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  let B : (Fin (z + u) → ℂ) → normedAddCommGroupNormedSpace_2 (g + r) := fun w => (fun a a' => β (R w) a a') + L w
  have hR : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, R w ∈ Metric.ball (0 : Fin z → ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hw ⊢
    exact fun i => hw _
  have hAnalyticAtIdentity_4 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ (fun s a a' => β s a a') (R w) := fun w hw =>
    analyticAtInProof_27 fun i j => b1Impl i j _ (hR w hw)
  have botGt : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w := fun w hw =>
    ((hAnalyticAtIdentity_4 w hw).comp (R.analyticAt w)).add (L.analyticAt w)
  have specInProof_3 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ∀ y,
      fderiv ℂ B w y = fderiv ℂ (fun s a a' => β s a a') (R w) (R y) + L y := fun w hw y => by
    have : HasFDerivAt B _ w := ((hAnalyticAtIdentity_4 w hw).differentiableAt.hasFDerivAt.comp w R.hasFDerivAt).add L.hasFDerivAt
    rw [this.fderiv]; rfl
  have mBImpl : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, IntegralIdentityLogCondition 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.detLog F.AlgebraicNumbersImpl p :=
    fun w hw => by
      obtain ⟨x1, x2Impl, -⟩ := b2Impl _ (hR w hw)
      have y : Matrix.of (B w) ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) (β (R w)) := by
        rw [(((l.extInProof_3 g r).2.2 _ x1.1).2.2.2.2.2 𝔲 D.symm).2.2.2]
        refine ⟨∑ i, w (Fin.natAdd z i) • S' i, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨S i, S1 i, by ext; simp [matrixInProof_12, matrixInProof_4]⟩)), ?_⟩
        rw [← eL w]; rfl
      exact ⟨x1.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion hu _ y), y.1, fun f hf h0 =>
        (evalIff_2 hf ((D.sep _ x1.1 _ y.1).2 (xMembership _ y))).2 (x2Impl.2 f hf h0)⟩
  refine ⟨B, fun w hw => ⟨botGt w hw, mBImpl w hw, fun a e => ?_, fun i => ?_⟩⟩
  · have e2 : fderiv ℂ (fun s a a' => β s a a') (R w) (R a) + L a = 0 := (specInProof_3 w hw a).symm.trans e
    have e3Impl : R a = 0 := (b2Impl _ (hR w hw)).2.2 _ (by
      rw [eq_neg_of_add_eq_zero_left e2]
      refine neg_mem (?_ : Matrix.of (L a) ∈ _)
      rw [eL]
      change toFunDistBound g r _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      simp only [S', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (distBoundMembership_2 (S1 i) _)))
    rw [e3Impl, map_zero, zero_add] at e2
    have e4 := aIdentity_23 ((eL a).symm.trans (congrArg Matrix.of e2))
    have hp : (Real.pi * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    have e5 := S2Impl (fun i => a (Fin.natAdd z i) * (Real.pi * I : ℂ)⁻¹) (by simpa only [mul_smul] using e4)
    exact Fin.addCases (fun i => congrFun e3Impl i) fun i => (mul_eq_zero.1 (e5 i)).resolve_right hp
  · change _ = distBound_6 g (S' i)
    have tendstoGtAtTop : R (Pi.single (Fin.natAdd z i) 1) = 0 := funext fun a => Pi.single_eq_of_ne (castAddNeNatAdd_3 a i) _
    rw [specInProof_3 w hw, tendstoGtAtTop, map_zero, zero_add, eL, Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp

theorem minpolyIdentityBound_9 (l : submoduleFrame) {ι : Type} {B : ι → Pt (g + r)} {O : Set ι} {o : ι} (ho : o ∈ O) {𝔮 : Lie (g + r)}
    (h : ∀ w ∈ O, IntegralIdentityLogCondition 𝔮 (B w)) : ∃ (ω : ℕ) (frameInProof : matrixSymplecticGroup (g + r) ℂ) (Ξ : Fin ω → Pt (g + r)),
    (∀ w ∈ O, ∃ (t : Fin ω → ℂ) (kkImpl : Pt (g + r)), kkImpl.det ≠ 0 ∧ matrixInProof_37 (B w) * kkImpl = finrankIdentity frameInProof 1 (∑ s, t s • Ξ s)) ∧
    ∀ lieInProof_138 T, SubSubmoduleCondition lieInProof_138 T → (∀ w ∈ O, B w ∈ submoduleSubmodule lieInProof_138 T) → ω ≤ minpolyIdentity lieInProof_138 T := by
  classical
  have ex : ∃ n, ∃ 𝔩, SubSubmoduleCondition 𝔩 (B o) ∧ (∀ w ∈ O, B w ∈ submoduleSubmodule 𝔩 (B o)) ∧ minpolyIdentity 𝔩 (B o) = n :=
    ⟨_, 𝔮, (h o ho).inlEqMvPolynomial l, fun w hw => (h o ho).submoduleSubmoduleIff.2 (h w hw), rfl⟩
  obtain ⟨𝔩, n1, n2Impl, toNNRealSubmodule⟩ := Nat.find_spec ex
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.conjInProof_9 g r 𝔩 _ n1
  refine ⟨_, vEqZero (B o), Ξ, fun w hw => ?_, fun lieInProof_138 T x y => ?_⟩
  · have := n2Impl w hw
    rw [← ch.op.2.2.2.2] at this
    obtain ⟨t, ht, etaleLam⟩ := this
    obtain ⟨kkImpl, k1Impl, k2Impl⟩ := ch.rat t ht
    rw [etaleLam] at k2Impl
    exact ⟨t, kkImpl, k1Impl, k2Impl⟩
  · obtain ⟨x1, x2Impl, powBoundInProof_2⟩ := (l.extInProof_12 g r lieInProof_138 T x).2.1 _ (y o ho)
    rw [toNNRealSubmodule]; exact Nat.find_min' ex ⟨lieInProof_138, x1, by rw [x2Impl]; exact y, powBoundInProof_2⟩

theorem inrIdentity_66 {M : ℕ} (𝒥 : MatrixCoeffCarrier g r M) (T Δ : Pt (g + r)) (k : elimAddCases g r M) :
    differentiableOnGtFderiv 𝒥.η T Δ (inr (inl k)) = differentiableOnGtFderiv (F.totalDegreeEqAeval (co M) 𝒥.c₀) T Δ k := rfl
theorem inrIdentity_69 {M : ℕ} (𝒥 : MatrixCoeffCarrier g r M) (T : Pt (g + r)) (k : elimAddCases g r M) : 𝒥.η T (inr (inl k)) = F.totalDegreeEqAeval (co M) 𝒥.c₀ T k := rfl
theorem finrankIdentityIdentity_18 {G ω : ℕ} (frameInProof : matrixSymplecticGroup G ℂ) (Ξ : Fin ω → Pt G) : ∃ coeffEqSupport : FrameElimCondition G ω → ℂ, ∀ ε i j,
    coeffEqSupport (ε, none, (i, j)) = finrankIdentity frameInProof 1 0 (cond ε (inr i) (inl i)) j ∧
      ∀ s, coeffEqSupport (ε, some s, (i, j)) = finrankIdentity frameInProof 0 (Ξ s) (cond ε (inr i) (inl i)) j :=
  ⟨fun e => e.2.1.elim (finrankIdentity frameInProof 1 0) (fun s => finrankIdentity frameInProof 0 (Ξ s)) (cond e.1 (inr e.2.2.1) (inl e.2.2.1)) e.2.2.2,
    fun _ _ _ => ⟨by simp only [Option.elim_none], fun _ => by simp only [Option.elim_some]⟩⟩
theorem overEqEval_2 {M ω : ℕ} (𝒥 : MatrixCoeffCarrier g r M) (coeffEqSupport : FrameElimCondition (g + r) ω → ℂ) {f : (elimAddCases g r M → ℂ) → ℂ} (h : submoduleSubmodule_2 𝒥.k₀ f) :
    ∃ Q, Over 𝒥.k₀ Q ∧ ∀ T, f (F.totalDegreeEqAeval (co M) 𝒥.c₀ T) = eval (Sum.elim (𝒥.η T) coeffEqSupport) Q := by
  obtain ⟨P, o, e⟩ := h
  obtain ⟨Q, hOverIdentity_3, eQImpl⟩ := submoduleSubmodule_2.ev o (e := fun (x : containsSpecialLinear_5 𝒥 ⊕ FrameElimCondition (g + r) ω → ℂ) k => x (inl (inr (inl k)))) fun k => submoduleSubmodule_2.existsArithmeticAbelianHeights _
  refine ⟨Q, hOverIdentity_3, fun T => ?_⟩
  rw [e, ← eQImpl]
  simp only [Sum.elim_inl, inrIdentity_69]
theorem idealIdentity_6 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (bijectiveKer : ValuationConditionAnalyticOnNhd) : LieMvPolynomialCondition_2 := by
  intro g r M c 𝒯 hg 𝔲 D hs 𝔮 hu 𝒮 evalEqFderiv u S S1 S2Impl p hp
  obtain ⟨β, ρ, hρ, b1Impl, b2Impl⟩ := bijectiveKer g r M c 𝒯 hg 𝔲 D 𝔮 hu p hp
  generalize D.aevalLeMul p = z at β b1Impl b2Impl ⊢
  obtain ⟨B, hB⟩ := matrixIdentity_579 l D hu S1 S2Impl hρ b1Impl b2Impl
  have botGt := fun w hw => (hB w hw).1
  have mBImpl := fun w hw => (hB w hw).2.1
  clear b1Impl b2Impl β
  have z0 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hρ
  obtain ⟨𝒥, measurableSetInProof_35, m0⟩ := evalEqFderiv _ (mBImpl 0 z0).1.1
  have t0 : Tendsto (fun s => Matrix.of (B s)) (𝓝 0) (𝓝[detEqUniv g r] (Matrix.of (B 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(botGt 0 z0).continuousAt,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hρ) fun s hs => (mBImpl s hs).1.1⟩
  obtain ⟨ρ', hLamBound_4, hb⟩ := Metric.mem_nhds_iff.1 ((t0.eventually (𝒥.op _ m0).2.2.1).and (Metric.ball_mem_nhds 0 hρ))
  have hValueNeZero_52 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hLamBound_4
  have con : IsConnected (Metric.ball (0 : Fin (z + u) → ℂ) ρ') := (convex_ball _ _).isConnected ⟨0, hValueNeZero_52⟩
  have singleIdentity := fun w (hw : w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ') => analyticAtGtMatrix_2 b.hB1 𝒥 (botGt w (hb hw).2)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (hb hs).1)
  obtain ⟨ω, frameInProof, Ξ, ch, powBoundInProof_3⟩ := minpolyIdentityBound_9 l (B := fun s => Matrix.of (B s)) hValueNeZero_52 fun w hw => (mBImpl w (hb hw).2).1
  obtain ⟨coeffEqSupport, hc⟩ := finrankIdentityIdentity_18 frameInProof Ξ
  have := 𝒥.logLeFinrank.1
  obtain ⟨w, hw, gen⟩ := k.conjInProof_30 _ _ ((fun P s => eval (Sum.elim (𝒥.η (Matrix.of (B s))) coeffEqSupport) P) '' {P | Over 𝒥.k₀ P})
    Metric.isOpen_ball con ((mvPolynomialOver _ _).image _) (by
      rintro _ ⟨P, -, rfl⟩ s hs
      exact analyticAtGtMvPolynomial_2 (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl]; exact (singleIdentity s hs i).1
        | inr i => simp only [Sum.elim_inr]; exact analyticAt_const) P)
  obtain ⟨t, kkImpl, k1Impl, k3⟩ := ch w hw
  obtain ⟨oneMemPow, powBoundInProof, -⟩ := 𝒥.op _ (hb hw).1
  obtain ⟨Λ, l1, l2Impl⟩ := valueEqZero_347 b.hB1 (b.extInProof_2 g r M c 𝒯 hg) oneMemPow powBoundInProof
  have subIsSymm := matrixFderiv_2 (botGt w (hb hw).2).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (𝒥.op _ (hb hs).1).1.1)
  obtain ⟨lam, hl⟩ := lamIdentity_16.1 (Fintype.linearIndependent_iff.2 fun a e =>
    (hB w (hb hw).2).2.2.1 a (l2Impl _ (subIsSymm a) ((matrixIdentity_396 _ Λ a).trans e)) :
      LinearIndependent ℂ fun j => Λ (Matrix.of (fderiv ℂ B w (Pi.single j 1))))
  have matrixIdentity_5 := fun 𝒳 x1 x2Impl powBoundInProof_2 => l.extInProof_28 g r _ _ (fun s => Matrix.of (B s)) 𝒳 Metric.isOpen_ball con
    (fun i j s hs => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (botGt s (hb hs).2 : AnalyticAt ℂ (fun s i j => B s i j) s) i) j) x1 x2Impl (by rintro _ ⟨s, hs, rfl⟩; exact (𝒥.op _ (hb hs).1).1)
    ⟨w, hw, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) powBoundInProof_2⟩
  have pf : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', ∀ f, submoduleSubmodule_2 𝒥.k₀ f → f (F.totalDegreeEqAeval (co M) 𝒥.c₀ (Matrix.of (B w))) = 0 →
      f (F.totalDegreeEqAeval (co M) 𝒥.c₀ (Matrix.of (B s))) = 0 := fun s hs f hf h0 => by
    obtain ⟨Q, hOverIdentity_3, eQImpl⟩ := overEqEval_2 𝒥 coeffEqSupport hf
    rw [eQImpl] at h0 ⊢
    exact gen _ ⟨Q, hOverIdentity_3, rfl⟩ h0 s hs
  have mu : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', Matrix.of (B s) ∈ submoduleSubmodule (lieInProof_2 𝔲 (Matrix.of (B w))) (Matrix.of (B w)) := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := matrixIdentity_5 ((fun γ : submoduleAddSubmonoid (g + r) => arithmeticActionImpl γ.1 '' submoduleSubmodule (lieInProof_2 𝔲 (Matrix.of (B w))) (Matrix.of (B w))) ''
      (subgroupInProof_5 g r M : Set _)) ((Set.to_countable _).image _)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (arithmeticActionSubsetSubmodule G l D.symm (baseVarInProof_2 l hγ) oneMemPow).1) fun s hs => by
        obtain ⟨γ, hγ, T', x1, x2Impl⟩ := ((G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model ‹D.Spec›).2.1 F.AlgebraicNumbersImpl inferInstance _ oneMemPow).1
          (⟨(𝒥.op _ (hb hs).1).1, fun f hf h0 => by
            obtain ⟨e, P, h1, h2, rfl⟩ := ((b.conjInProof_4 g r M c 𝒯 hg 𝔲 D).2.1 F.AlgebraicNumbersImpl).1 hf
            have := pf s hs _ ⟨P, fun m => 𝒥.logLeFinrank.2 (h2 m), fun _ => rfl⟩ (by
              rw [rationalPointSmul, mvPolynomialIdentity_2 h1]; exact mul_eq_zero_of_right _ h0)
            rw [rationalPointSmul, mvPolynomialIdentity_2 h1] at this
            exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero (𝒥.op _ (hb hs).1).2.1))⟩ :
              Matrix.of (B s) ∈ D.detLog F.AlgebraicNumbersImpl _)
        exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, x2Impl.symm⟩
    exact fun s hs => (arithmeticActionSubsetSubmodule G l D.symm (baseVarInProof_2 l hγ) oneMemPow).2 (y ⟨w, hw, rfl⟩) (y ⟨s, hs, rfl⟩)
  obtain ⟨x, v1, v2, v3, gLePow⟩ : ∃ x : ContainsSpecialLinearImpl 𝒥 (z + u) ω → ℂ, (∀ k, x (inl k) = Sum.elim (𝒥.η (Matrix.of (B w))) coeffEqSupport k) ∧
      (∀ j k, x (inr (inl (j, k))) = differentiableOnGtFderiv 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single j 1))) k) ∧
      (∀ s, x (inr (inr (inl s))) = t s) ∧ ∀ j k, x (inr (inr (inr (j, k)))) = lam j k :=
    ⟨Sum.elim (Sum.elim (𝒥.η (Matrix.of (B w))) coeffEqSupport)
      (Sum.elim (fun e => differentiableOnGtFderiv 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single e.1 1))) e.2)
        (Sum.elim t fun e => lam e.1 e.2)), by simp only [Sum.elim_inl, Sum.elim_inr, implies_true, and_self]⟩
  have el : ∀ ε i j, natDegreeNeEval x ε i j = (matrixInProof_37 (Matrix.of (B w)) * kkImpl) (cond ε (inr i) (inl i)) j := fun ε i j => by
    rw [k3, frameMembership]
    simp only [natDegreeNeEval, of_apply, v1, v3, Sum.elim_inr, (hc _ _ _).1, (hc _ _ _).2]
  have e1 : natDegreeNeEval x true = kkImpl := by ext i j; exact (el _ i j).trans (matrixIdentity_1127 _ _ i j).2
  have e2 : natDegreeNeEval x false = Matrix.of (B w) * kkImpl := by ext i j; exact (el _ i j).trans (matrixIdentity_1127 _ _ i j).1
  refine ⟨𝒥, measurableSetInProof_35, ω, powBoundInProof_3 𝔮 p (hp.inlEqMvPolynomial l) fun s hs => hp.submoduleSubmoduleIff.2 (mBImpl s (hb hs).2).1, Matrix.of (B w), x,
    (mBImpl w (hb hw).2).1, (hb hw).1, (mBImpl w (hb hw).2).2, fun k => by rw [v1, Sum.elim_inl], by rw [e1, e2], by rwa [e1],
    fun P o h0 j => ?_, fun j => ⟨_, subIsSymm _, v2 j⟩, fun i k => ?_, fun j j' => ?_, fun 𝒳 x1 x2Impl powBoundInProof_2 => ?_⟩
  · rw [funext v1] at h0 ⊢
    have d1 := hasDerivAtGtMvPolynomial (x := fun t : ℂ => Sum.elim (𝒥.η (Matrix.of (B (w + t • Pi.single j 1)))) coeffEqSupport)
      (x' := Sum.elim (fun k => x (inr (inl (j, k)))) fun _ => 0) (t := 0) (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl, v2]; exact (singleIdentity w hw i).2 _
        | inr i => simp only [Sum.elim_inr]; exact hasDerivAt_const _ _) P
    have c : Tendsto (fun t : ℂ => w + t • (Pi.single j 1 : Fin (z + u) → ℂ)) (𝓝 0) (𝓝 w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w (by simp)
    have d2 := d1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((c.eventually (Metric.isOpen_ball.mem_nhds hw)).mono fun s hs => gen _ ⟨P, o, rfl⟩ h0 _ hs))
    simp only [zero_smul, add_zero] at d2
    exact d2
  · rw [v2, v1, inrIdentity_66, (hB w (hb hw).2).2.2.2 i, distBoundEqMul_3 l b.hB1 oneMemPow _ (D.symm _ (S1 i)), Sum.elim_inl, inrIdentity_69]
  · simp only [gLePow, v2, inrIdentity_66, l1]; exact hl j j'
  · obtain ⟨X, y1Impl, y2⟩ := matrixIdentity_5 𝒳 x1 x2Impl fun s hs => powBoundInProof_2 _ (𝒥.op _ (hb hs).1).1 (𝒥.op _ (hb hs).1).2.1 (pf s hs)
    refine ⟨X, y1Impl, y2 ⟨w, hw, rfl⟩, fun lieInProof_138 hRLeY maxInProof => ?_⟩
    obtain ⟨ofRealInv, hAddEqCastAdd, -⟩ := (l.extInProof_12 g r lieInProof_138 _ hRLeY).2.2.2.1 _ ((((l.extInProof_3 g r).2.2 _ oneMemPow).2.2.2.2.2 𝔲 D.symm).1.inlEqMvPolynomial l)
    exact powBoundInProof_3 _ _ ofRealInv fun s hs => by rw [hAddEqCastAdd]; exact ⟨maxInProof (y2 ⟨s, hs, rfl⟩), mu s hs⟩
end OptimalSubvarieties
