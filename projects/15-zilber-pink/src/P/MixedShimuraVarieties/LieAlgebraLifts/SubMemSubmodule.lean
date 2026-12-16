import P.MixedShimuraVarieties.CutOutByForms.ContainsSpecialLinearCharZero

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem lieEqSubDep (T : Pt (g + r)) : lieInProof_2 ⊥ T = subDep T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem addIdentity_49 (τ : Pt g) (v : subringInProof_9 g r ℝ) (s S : Pt r) : mvPolynomialEqAeval τ v (S + s) = mvPolynomialEqAeval τ v s + distBound_6 g S := by
  ext i j
  simp only [mvPolynomialEqAeval, distBound_6, reindex_apply, submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  ring
theorem subIsSymmEq (τ : Pt g) (v : subringInProof_9 g r ℝ) (s : Pt r) : rankLeMinpoly (mvPolynomialEqAeval τ v s) = τ := by ext i j; simp [rankLeMinpoly, mvPolynomialEqAeval]
theorem isSymmInProof_3 {U : Sub r} (h : ∀ S ∈ U, S.IsSymm) {S : Pt r} (m : S ∈ submoduleMatrix_6 ℂ U) : S.IsSymm := by
  induction m using Submodule.span_induction with
  | mem x hx => obtain ⟨A, a, rfl⟩ := hx; exact (h A a).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem spanIdentity_13 : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g ℚ) := by simp [SubringIsHomogeneousOneData]
def subMemSubmodule (S : Pt r) (o : Ox r) : ℂ := (fun j => (inlIdentity o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (inlIdentity o j : ℂ)) / 2
theorem finsuppSupportedIUnionNe {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) :
    co M T ≠ 0 := fun e => let ⟨c, hc⟩ := (submoduleInProof_8.off T h).2 none; hc (congrFun e _)
theorem analyticAtGtMatrix (b1Impl : B1Impl) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → Pt (g + r)} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (m : Φ w ∈ detEqUniv g r) (M : ℕ) (k : elimAddCases g r M) :
    AnalyticAt ℂ (fun w => co M (Φ w) k) w :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of T') k) (f := fun w i j => Φ w i j)
    (((b1Impl g r).1 _ m).2.2.1 _) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j)
theorem spanBoundIdentity (b1Impl : B1Impl) {M : ℕ} {T : Pt (g + r)} (h : T ∈ detEqUniv g r) (c : toLexInProof g M) :
    co M T (none, c) = spanBound M (rankLeMinpoly T) c := (((b1Impl g r).1 T h).2.2.2 M (none, c)).2

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame)
include l
theorem distBoundEqMul_2 (b1Impl : B1Impl) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) :
    T + distBound_6 g S ∈ detEqUniv g r ∧ ∀ M k, co M (T + distBound_6 g S) k = ex (subMemSubmodule S k.1) * co M T k := by
  obtain ⟨-, a, -, e⟩ := (l.extInProof_8 g r).1 T h
  obtain ⟨m, e1, e2, e3Impl, -⟩ := (l.extInProof_8 g r).2.1 (rankLeMinpoly T) h.2 (morGt T) _ (a.add hS)
  rw [e]
  refine ⟨m, fun M k => ?_⟩
  rw [(((b1Impl g r).1 T h).2.2.2 M k).1, (((b1Impl g r).1 _ m).2.2.2 M k).1, e1, e2, e3Impl,
    add_mulVec, dotProduct_add, add_div, addEqMul, subMemSubmodule]
  ring
theorem aevalIff_7 {A : matrixSymplecticGroup (g + r) ℚ} : LowLieCondition A ↔ ∃ c a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = analyticAtIdentity c a v S :=
  ⟨fun ⟨a, c, h⟩ => ⟨-c, ((l.extInProof_7 g r).2.1 ℚ A (-c)).1 ⟨a, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => let ⟨a, b⟩ := ((l.extInProof_7 g r).2.1 ℚ A c).2 h; ⟨a, _, b⟩⟩
theorem mulMembership_2 (b : subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ} (h : c.IsSymm) : mapMatrixIdentity_2 (mulMembership 1 b c) :=
  (((l.extInProof_10 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem subDepIdentity_2 {α : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    minpolyIdentity (subDep (castToBlocks α T)) (castToBlocks α T) = minpolyIdentity (subDep T) T ∧ ∀ T', IntegralIdentityLogCondition (subDep T) T' → IntegralIdentityLogCondition (subDep (castToBlocks α T)) (castToBlocks α T') := by
  have := ((l.extInProof_20 g r α h).2.2.2 _ _ ((l.extInProof_20 g r α h).2.2.1 ⊥ T hT)).2.2
  rw [lieEqSubDep, lieEqSubDep] at this
  exact ⟨(this T hT).2.2.2, fun T' a => (this T' a.1).2.1 a⟩
include G
theorem mulMembershipEqMorGt (b : subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ} (h : c.IsSymm) {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : subringInProof_9 g r ℝ) {s : Pt r}
    (hs : s.IsSymm) : castToBlocks (mulMembership 1 b c) (mvPolynomialEqAeval τ v s) = mvPolynomialEqAeval τ (v + matrixInProof_4 b) (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v)) := by
  rw [((l.extInProof_8 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h, ((G.f.coeffX g).2.2.1 τ).1,
    show toR (1 : matrixSymplecticGroup g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul]
theorem idealMembership : ∃ 𝔯 : Lie (g + r), ∀ T ∈ detEqUniv g r, SubSubmoduleCondition 𝔯 T ∧ (∀ T' ∈ detEqUniv g r, rankLeMinpoly T' = rankLeMinpoly T → T' ∈ submoduleSubmodule 𝔯 T) ∧
    minpolyIdentity (𝔯 ⊓ subDep T) T + sd (rankLeMinpoly T) ≤ minpolyIdentity (subDep T) T := by
  obtain ⟨𝔭, hp, hWeightedHomogeneousComponent⟩ := (l.extInProof_3 g r).2.1
  refine ⟨mk true ⊥ (valuationEqOne_3 𝔭) (subInProof_7 𝔭), fun T hT => ?_⟩
  have am := ((l.extInProof_3 g r).2.2 T hT).1
  have h7 := (l.extInProof_23 g r T hT).2.2.1
  obtain ⟨triImpl, -, -, a7⟩ := h7 𝔭 (fun A h => (hp A).1 h)
    (𝔭.le_normalizer ((hp _).2 ((aevalIff_7 l).2 ⟨1, 0, 0, 0, spanIdentity_13, isSymm_zero, rfl⟩)))
  obtain ⟨mem, e0, e1, e2⟩ := (l.extInProof_7 g r).2.2.2 true ⊥ (valuationEqOne_3 𝔭) (subInProof_7 𝔭)
    ⟨fun A h => (LieSubalgebra.mem_bot A).1 h ▸ spanIdentity_13, triImpl.2.1,
      fun a h v _ => by rw [(LieSubalgebra.mem_bot a).1 h, Matrix.zero_mul]; exact zero_mem _, triImpl.2.2.2⟩
  generalize mk true ⊥ (valuationEqOne_3 𝔭) (subInProof_7 𝔭) = 𝔯 at *
  have par : ∀ A ∈ 𝔯, LowLieCondition A := fun A h =>
    let ⟨c, _, a, ha, v, _, S, hS, e⟩ := (mem A).1 h
    (aevalIff_7 l).2 ⟨c, a, v, S, (LieSubalgebra.mem_bot a).1 ha ▸ spanIdentity_13, triImpl.2.1 S hS, e⟩
  have inlEqMvPolynomial : subDep T ≤ 𝔯.normalizer := fun A h => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, ha, hS, rfl⟩ := (aevalIff_7 l).1 (am.2.1 A h)
    obtain ⟨c', -, a', ha', v', -, S', hS', rfl⟩ := (mem B).1 hB
    obtain rfl := (LieSubalgebra.mem_bot a').1 ha'
    obtain ⟨-, -, -, subIsSymm, colIdentity⟩ := (l.extInProof_7 g r).1 ℚ c c' 0 a 0 v v' S S'
    exact (mem _).2 ⟨0, fun _ => rfl, _, by simp, _,
      Submodule.subset_span ((hp _).2 ((aevalIff_7 l).2 ⟨0, 0, _, 0, spanIdentity_13, isSymm_zero, rfl⟩)), _,
      Submodule.subset_span ((hp _).2 ((aevalIff_7 l).2 ⟨0, 0, 0, _, spanIdentity_13,
        (subIsSymm.add (hS.smul _)).sub ((triImpl.2.1 S' hS').smul _), rfl⟩)), colIdentity ha spanIdentity_13⟩
  have N := (((l.extInProof_3 g r).2.2 T hT).2.2.2.1 𝔯 par).2 inlEqMvPolynomial
  have w : submatrixIdentity_2 g r ∈ 𝔯 := (mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩
  obtain ⟨-, b1Impl, b2Impl⟩ := (h7 𝔯 par (𝔯.le_normalizer w)).2.2.2 N
  obtain ⟨N', add⟩ := ((l.extInProof_12 g r 𝔯 T N).2.2.2.1 _ (am.inlEqMvPolynomial l)).2.2.2.2 inlEqMvPolynomial
  have w' : submatrixIdentity_2 g r ∈ 𝔯 ⊔ subDep T := (le_sup_left : 𝔯 ≤ _) w
  obtain ⟨tj, -, argInProof, disjointCen⟩ := h7 _ N'.2.1 (LieSubalgebra.le_normalizer _ w')
  refine ⟨N, fun T' h e => ?_, ?_⟩
  · have := (hWeightedHomogeneousComponent T hT).2.1.ge h
    rw [(a7 ((hWeightedHomogeneousComponent T hT).1.inlEqMvPolynomial l)).2.1] at this
    rw [b1Impl, e1, e2]
    exact ⟨h, ⟨h.2, by rw [e, sub_self]; exact zero_mem _⟩, this.2.2⟩
  · have s := ((G.f.coeffX_8 g _).2.1 _ (((l.extInProof_23 g r T hT).2.1 _ _ _ tj).1.1
      (argInProof w' ▸ am.up le_sup_right N'.2.1)).1).2.2.2.2.1
    have m1 : valuationEqOne_3 𝔯 ≤ valuationEqOne_3 (𝔯 ⊔ subDep T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have prodEqMul : subInProof_7 𝔯 ≤ subInProof_7 (𝔯 ⊔ subDep T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have z : SiegelModularVarieties.minpolyIdentity (⊥ : Lie g) (rankLeMinpoly T) = 0 := by
      rw [SiegelModularVarieties.minpolyIdentity, show submoduleInProof_2 (⊥ : Lie g) = ⊥ by simp [submoduleInProof_81], bot_inf_eq, finrank_bot]
    have := Submodule.finrank_mono m1
    have := Submodule.finrank_mono prodEqMul
    have := (disjointCen N').2.2
    rw [e0, z] at b2Impl
    omega

theorem idealMembershipNeIff (k : ConjData) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl) (cjImpl : SubIsSymmCondition) (gc : MvPolynomialCondition) : DifferentiableOnBallCondition_3 := by
  intro g r M c 𝒯 hg T hT
  obtain ⟨𝔯, primeInProof_35⟩ := idealMembership G l (g := g) (r := r)
  have x0 := finsuppSupportedIUnionNe (submoduleInProof_8 g r M c 𝒯 hg) hT
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have toXInProof := countableDetIdentity F.AlgebraicNumbersImpl (spanBound M (rankLeMinpoly T))
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (detIdentity_2 F.AlgebraicNumbersImpl (spanBound M (rankLeMinpoly T))) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  have le := (primeInProof_35 T hT).2.2
  let Y : Lie (g + r) × submoduleAddSubmonoid g → Set (Pt (g + r)) := fun p =>
    {x | IntegralIdentityLogCondition p.1 x ∧ rankLeMinpoly x = arithmeticActionImpl p.2.1 (rankLeMinpoly T) ∧ co M x c₀ ≠ 0}
  refine (Nat.le_sub_iff_add_le (by omega)).1 (k.conjInProof_38 _ _ _ ((fun p => (fun x i => co M x (j i) / co M x c₀) '' Y p) ''
    {p | ∃ x ∈ Y p, minpolyIdentity (𝔯 ⊓ p.1) x ≤ minpolyIdentity (subDep T) T - sd (rankLeMinpoly T)}) toXInProof ((Set.to_countable _).image _) ?_ fun t ht => ?_)
  · rintro _ ⟨p, ⟨x, hx, d⟩, rfl⟩
    obtain ⟨n, s, -⟩ := primeInProof_35 x hx.1.1
    obtain ⟨n', e, -⟩ := (l.extInProof_12 g r 𝔯 x n).2.2.2.1 _ (hx.1.inlEqMvPolynomial l)
    obtain ⟨D, Φ, Ξ, h⟩ := l.conjInProof_9 g r _ x n'
    refine ⟨_, d, {w ∈ D | Φ w ∈ Y p}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (analyticAtGtMatrix b1Impl (fun a b => h.analyticAtGtPolynomial a b w hw.1) hw.2.1.1 M _).div
        (analyticAtGtMatrix b1Impl (fun a b => h.analyticAtGtPolynomial a b w hw.1) hw.2.1.1 M _) hw.2.2.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.op.2.2.2.2.ge (e.ge ⟨s y hy.1.1 (hy.2.1.trans hx.2.1.symm), hx.1.submoduleSubmoduleIff.2 hy.1⟩)
      exact ⟨w, ⟨hw, hy⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw.2, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.coeffX_4 _ toXInProof).1 _ _ t hj ht
    obtain ⟨x, u, mk, -, hx, par⟩ := gc g r M hg.maxIdentity.1 hg.overSpec σ (fx _ ((le_sup_left : F.AlgebraicNumbersImpl ≤ _) (powMemAlgebraicNumbers hg.maxIdentity.1))) T hT
    obtain ⟨γ, -, hγ⟩ := hg.base.sep (rankLeMinpoly T) hT.2 (rankLeMinpoly x) hx.2 (mulNeZeroSmulSmul
      (neIffReplaceGt ((G.f.submoduleMatrix_17 g M 𝒯 hg.maxIdentity).2.2.2.1 _ hT.2) fx) (par.imp fun s h => ⟨h.1, funext fun i => by
        rw [← spanBoundIdentity b1Impl hx, h.2, Pi.smul_apply, Pi.smul_apply, spanBoundIdentity b1Impl hT]; rfl⟩))
    have m : x ∈ Y (subDep x, γ) := ⟨((l.extInProof_3 g r).2.2 x hx).1, hγ, by
      obtain ⟨s, s0, e⟩ := par
      rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)⟩
    have e1 := (cjImpl g r σ T x u ⊥ mk fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).1
    have e2 := (G.conj g σ _ _ _ mk.pure).1
    have e3Impl := (primeInProof_35 x hx).2.2
    rw [lieEqSubDep, lieEqSubDep] at e1
    exact ⟨_, ⟨_, ⟨x, m, by dsimp only; omega⟩, rfl⟩, x, m, funext fun i => by
      rw [← hσ, map_div₀]; exact invNeZeroDivEqInvMul_2 par _ _⟩

theorem detMatrixInj_2 (k : ConjData) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl) (aevalLeMul : DifferentiableOnBallCondition_3) : ValuationConditionLieCondition := by
  intro g r M c 𝒯 hg 𝔥 T a
  obtain ⟨v₀, s₀, subIsSymm, hw⟩ := (l.extInProof_23 g r T a.1).1
  obtain ⟨m₁, -, mul⟩ := (l.extInProof_9 g r T a.1).2.2.2 _ (mulMembership_2 l v₀ subIsSymm)
  have pβ := mulMembership_2 l (-v₀) subIsSymm.neg
  have e := mul _ pβ
  rw [(((l.extInProof_10 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show mulMembership (1 * 1) _ _ = mulMembership 1 (0 : subringInProof_9 g r ℚ) 0 by simp [bkImpl],
    ((l.extInProof_10 g r).1 ℚ).2.1, ((G.f.coeffX _).2.2.1 T).1] at e
  generalize castToBlocks (mulMembership 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.extInProof_3 g r).2.2 T₁ m₁).1
  obtain ⟨triImpl, -, eq, -⟩ := (l.extInProof_23 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨a0, a1, a2⟩ := ((l.extInProof_23 g r T₁ m₁).2.1 _ _ _ triImpl).1.1 (eq hw ▸ am)
  have up := (subDepIdentity_2 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, mulOneSubring, -⟩ := (l.extInProof_8 g r).1 T₁ m₁
  rw [← e1, mulMembershipEqMorGt G l _ subIsSymm.neg (τ := rankLeMinpoly T₁) m₁.2 _ mulOneSubring] at e
  have := map_mem_closure (f := fun p : Pt g × subringInProof_9 g r ℝ × Pt r =>
      mvPolynomialEqAeval p.1 (p.2.1 + matrixInProof_4 (-v₀)) (p.2.2 + matrixInProof_12 (matrixInProof_4 (-s₀) + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (-v₀)) p.2.1)))
    (t := {T' ∈ submoduleSubmodule 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.AlgebraicNumbersImpl}) (x := (rankLeMinpoly T₁, morGt T₁, ssImpl T₁))
    (s := {x ∈ existsSurjectiveMapRingHom (valuationBound_7 (subDep T₁)) | FiniteDimensionalStarCondition x} ×ˢ (matrixInProof_4 '' valuationEqOne_3 (subDep T₁)) ×ˢ {s ∈ submoduleMatrix_6 ℂ (subInProof_7 (subDep T₁)) | ∀ i j, s i j ∈ ContainsSpecialLinearCharZero})
    ((l.extInProof_8 g r).2.2.2.2.2.1.comp (f := fun p : Pt g × subringInProof_9 g r ℝ × Pt r => (_, _, _))
      (continuous_fst.prodMk (Continuous.prodMk (by fun_prop)
        (continuous_snd.snd.add (Continuous.matrix_map (by unfold bkImpl; fun_prop) continuous_ofReal))))) ?_ ?_
  · rwa [← e] at this
  · rw [closure_prod_eq, closure_prod_eq]
    refine ⟨G.f.conjInProof_50 g _ _ a0, xMemClosure_2 (Z := matrixInProof_4 '' valuationEqOne_3 (subDep T₁)) Rat.denseRange_cast ⟨0, zero_mem _, by ext; simp [matrixInProof_4]⟩ ?_ ?_ a1,
      xMemClosure_2 (Z := {s ∈ submoduleMatrix_6 ℂ (subInProof_7 (subDep T₁)) | ∀ i j, s i j ∈ ContainsSpecialLinearCharZero}) denseInProof_13 ⟨zero_mem _, fun i j => by simpa using algebraicNumbersCastOneMem 0⟩
        (fun x h y h' => ⟨add_mem h.1 h'.1, fun i j => addMembership_26 (h.2 i j) (h'.2 i j)⟩) ?_ a2⟩
    · rintro _ ⟨x, h, rfl⟩ _ ⟨y, h', rfl⟩
      exact ⟨x + y, add_mem h h', by ext; simp [matrixInProof_4]⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨y, h, rfl⟩
      exact ⟨q • y, Submodule.smul_mem _ q h, by ext; simp [matrixInProof_4]⟩
    · rintro z hz _ ⟨y, h, rfl⟩
      exact ⟨Submodule.smul_mem _ z (Submodule.subset_span ⟨y, h, rfl⟩), fun i j =>
        show z * (y i j : ℂ) ∈ ContainsSpecialLinearCharZero from mul_comm (y i j : ℂ) z ▸ mulMembership_24 _ hz⟩
  rintro ⟨τ, _, s⟩ ⟨⟨hτ, cm⟩, ⟨v, hvImpl, rfl⟩, hs, singleIdentity⟩
  dsimp only at hτ cm hs singleIdentity ⊢
  have subalgebraInProof_77 := isSymmInProof_3 triImpl.2.1 hs
  obtain ⟨m₂, -, e2, e3Impl, -⟩ := (l.extInProof_8 g r).2.1 τ cm.1 (matrixInProof_4 v) s subalgebraInProof_77
  constructor
  · rw [← mulMembershipEqMorGt G l _ subIsSymm.neg cm.1 _ subalgebraInProof_77]
    refine a.submoduleSubmoduleIff.2 ((up _ (eq hw ▸ ((l.extInProof_23 g r _ m₂).2.1 _ _ _ triImpl).1.2 ?_)).up (a.subDepLeU l) a.2.1)
    rw [subIsSymmEq, e2, e3Impl]
    exact ⟨(((G.f.coeffX_8 g _).2.1 _ a0).2.2.2.1 τ).1 hτ, Submodule.subset_span ⟨v, hvImpl, rfl⟩, hs⟩
  obtain ⟨m₃, -, e4, e5, -⟩ := (l.extInProof_8 g r).2.1 τ cm.1 0 0 isSymm_zero
  have matrixInProof_577 := ((G.f.conjInProof_18 g).2.2.2.2 τ cm.1).1
  have t0 : ConstVarSaturationData (SiegelModularVarieties.subDep τ) (⊥ : Submodule ℚ (subringInProof_9 g r ℚ)) ⊥ := ⟨matrixInProof_577.2.1, by simp, by simp, by simp [bkImpl]⟩
  obtain ⟨mem, pairIdentity, f1, f2⟩ := (l.extInProof_7 g r).2.2.2 true _ _ _ t0
  have a3 := ((l.extInProof_23 g r _ m₃).2.1 _ _ _ t0).1.2 (by rw [subIsSymmEq, e4, e5]; exact ⟨matrixInProof_577, zero_mem _, zero_mem _⟩)
  have d := (((l.extInProof_23 g r _ m₃).2.2.1 _ a3.2.1 (LieSubalgebra.le_normalizer _
    ((mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2 (a3.inlEqMvPolynomial l)).2.2
  rw [pairIdentity, f1, f2, subIsSymmEq, finrank_bot, finrank_bot, show SiegelModularVarieties.minpolyIdentity (SiegelModularVarieties.subDep τ) τ = 0 from (G.f.countableCondition_4 g).2 τ cm] at d
  have d1 := minpolyIdentityBound (a3.subDepLeU l) (mvPolynomialEqAeval τ 0 0)
  have d2 := (subDepIdentity_2 l (mulMembership_2 l v isSymm_zero) m₃).1
  rw [mulMembershipEqMorGt G l _ isSymm_zero cm.1 _ isSymm_zero, zero_add, show 0 + matrixInProof_12 _ = 0 by simp [bkImpl, matrixInProof_12, matrixInProof_4]] at d2
  have m₄ := ((l.extInProof_8 g r).2.1 τ cm.1 (matrixInProof_4 v) 0 isSymm_zero).1
  have d3 := (subDepIdentity_2 l pβ m₄).1
  have hMaxEqLeTrans := ((l.extInProof_9 g r _ m₄).2.2.2 _ pβ).1
  rw [mulMembershipEqMorGt G l _ subIsSymm.neg cm.1 _ isSymm_zero, zero_add] at d3 hMaxEqLeTrans
  have mulLePow := aevalLeMul g r M c 𝒯 hg _ hMaxEqLeTrans
  rw [subIsSymmEq, show detIdentity_2 F.AlgebraicNumbersImpl (spanBound M τ) = F.AlgebraicNumbersImpl from sup_eq_left.2 (Subfield.closure_le.2 (by
    rintro _ ⟨c₀, c, rfl⟩; exact (G.f.powerSeries_23 g M hg.maxIdentity.1 hg.overSpec).2 τ cm c₀ c))] at mulLePow
  have hc : ∀ o, ex (subMemSubmodule s o) ∈ F.AlgebraicNumbersImpl := fun o => by
    have := mulMembership_24 2⁻¹ (sumMembership_50 .univ fun i => mulMembership_24 (inlIdentity o i) (sumMembership_50 .univ fun j => mulMembership_24 (inlIdentity o j) (singleIdentity i j)))
    convert this using 1
    simp only [ContainsSpecialLinearCharZero, Set.mem_setOf_eq, subMemSubmodule, dotProduct, mulVec, div_eq_inv_mul, mul_comm (s _ _)]
    simp
  intro c₀ i
  rw [addIdentity_49, (distBoundEqMul_2 l b1Impl hMaxEqLeTrans subalgebraInProof_77).2, (distBoundEqMul_2 l b1Impl hMaxEqLeTrans subalgebraInProof_77).2, mul_div_mul_comm]
  exact mul_mem (div_mem (hc _) (hc _)) ((iffDivZeroZeroMem k.hRK (finsuppSupportedIUnionNe (submoduleInProof_8 g r M c 𝒯 hg) hMaxEqLeTrans)).1 (by omega) _ _)

end OptimalSubvarieties.C
