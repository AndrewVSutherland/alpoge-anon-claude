import P.MixedShimuraVarieties.LieAlgebraLifts.AdjoinEqA
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield

set_option autoImplicit false
noncomputable section
namespace MixedShimura.NumberFieldLogHeightCondition_2
open PureShimura SubmoduleFinAttributeCandData Filter Topology MvPolynomial Matrix Metric
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity mvPolynomialIsHomogeneous_3 ModelInProof detLog totalDegreeEqAeval)
open OptimalSubvarieties (co detEqUniv OffMonoBaseVarTData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {finiteSet_3 : Finset (Finset (SiegelModularVarieties.toLexInProof g M))} {l : B.L r} {x z : B.P r}
theorem mulNeZeroSmulSmul {ι : Type} {u v w : ι → ℂ} (p : IdealIndRenameBindData u v) (q : IdealIndRenameBindData v w) : IdealIndRenameBindData u w := by
  obtain ⟨s, s0, rfl⟩ := p
  obtain ⟨t, t0, rfl⟩ := q
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
section
variable {ι ι' : Type} {α : Pt (g + r) → ι → ℂ} {β : MatrixMvPolynomialCondition B.D.n ℝ → ι' → ℂ}
theorem mulNeZeroSmulApply (p : IdealIndRenameBindData (α x.1) (α z.1)) (q : IdealIndRenameBindData (β x.2) (β z.2)) : IdealIndRenameBindData (intermediateFieldIdentity α β x) (intermediateFieldIdentity α β z) := by
  obtain ⟨s, s0, e⟩ := p
  obtain ⟨t, t0, e'⟩ := q
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by simp only [intermediateFieldIdentity, e, e', Pi.smul_apply, smul_eq_mul]; ring⟩
theorem existsTotalDegree {k i} (n : intermediateFieldIdentity α β x (k, i) ≠ 0) (j) : totalDegreeEqAeval (intermediateFieldIdentity α β) (k, i) x (j, i) = totalDegreeEqAeval α k x.1 j :=
  mul_div_mul_right _ _ (right_ne_zero_of_mul n)
theorem mulBoundInProof_85 {k i} (n : intermediateFieldIdentity α β x (k, i) ≠ 0) (j) : totalDegreeEqAeval (intermediateFieldIdentity α β) (k, i) x (k, j) = totalDegreeEqAeval β i x.2 j :=
  mul_div_mul_left _ _ (left_ne_zero_of_mul n)
theorem neIffMulNeZeroIff (a : α z.1 ≠ 0) (b : β z.2 ≠ 0) (p : IdealIndRenameBindData (intermediateFieldIdentity α β x) (intermediateFieldIdentity α β z)) : IdealIndRenameBindData (α x.1) (α z.1) ∧ IdealIndRenameBindData (β x.2) (β z.2) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 b
  have m : intermediateFieldIdentity α β z (k, i) ≠ 0 := mul_ne_zero hk hi
  have n := parNeZero p m
  exact ⟨invNeZeroDivEqInvMul (left_ne_zero_of_mul n) hk (funext fun j => (existsTotalDegree n j).symm.trans ((OptimalSubvarieties.C.invNeZeroDivEqInvMul_2 p _ _).symm.trans (existsTotalDegree m j))),
    invNeZeroDivEqInvMul (right_ne_zero_of_mul n) hi (funext fun j => (mulBoundInProof_85 n j).symm.trans ((OptimalSubvarieties.C.invNeZeroDivEqInvMul_2 p _ _).symm.trans (mulBoundInProof_85 m j)))⟩
end
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (b : OffMonoBaseVarTData g r M finiteSet_3) (s : B.D.Base M θ 𝒯)
include b s in
theorem totalDegreeEqAeval_2 (hx : x ∈ B.X r) (hz : z ∈ B.X r) : IdealIndRenameBindData (intermediateFieldIdentity (co M) θ x) (intermediateFieldIdentity (co M) θ z) ↔ z ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M {x} := by
  constructor
  · intro p
    obtain ⟨p1, p2⟩ := neIffMulNeZeroIff (OptimalSubvarieties.C.finsuppSupportedIUnionNe b hz.1) (s.model.ne _ hz.2) p
    obtain ⟨γ, u, e⟩ := b.sep _ hx.1 _ hz.1 p1
    obtain ⟨δ, v, e'⟩ := (s.sep _ hx.2 _ hz.2).1 p2
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    exact mulNeZeroSmulApply (((b.mem γ).1 u).2 _ hx.1) ((s.sep _ hx.2 _ hz.2).2 ⟨δ, v, rfl⟩)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → B.P r} {w : E} (h : AnalyticAt ℂ (fun w => contDiffAtEqFderiv (Φ w)) w)
  (m : ∀ᶠ w in 𝓝 w, Φ w ∈ B.X r)
include y s h m
theorem analyticAtGt_6 (i : κ) : AnalyticAt ℂ (fun w => θ (Φ w).2 i) w := by
  obtain ⟨φ, p, e⟩ := ((y.differentiableMulVecLin B.D).2.1 _ (s.differentiableAtGtTop i).1).2.1
  exact ((p _ ⟨_, m.self_of_nhds.2, rfl⟩).comp (f := fun w => B.D.co B.D.y₀ (Φ w).2)
    (analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inr j))).congr (m.mono fun w u => (e _ u.2).symm)
include a in
theorem analyticAtGt_25 (c) : AnalyticAt ℂ (fun w => intermediateFieldIdentity (co M) θ (Φ w) c) w :=
  (OptimalSubvarieties.C.analyticAtGtMatrix a.b.hB1 (Φ := fun w => (Φ w).1) (fun i j => analyticAt_pi_iff.1 h (.inl (i, j))) m.self_of_nhds.1 M c.1).mul
    (analyticAtGt_6 y s h m c.2)
end
include a y s in
theorem continuousOnGt_2 (c) : ContinuousOn (fun p => intermediateFieldIdentity (co M) θ p c) (B.X r) :=
  ((OptimalSubvarieties.C.continuousOnGt_3 a.b.hB1 M c.1).comp continuous_fst.continuousOn fun _ h => h.1).mul
    ((((y.differentiableMulVecLin B.D).2.1 _ (s.differentiableAtGtTop c.2).1).1).comp continuous_snd.continuousOn fun _ h => h.2)
include a b s in
theorem uEqZero_6 {β : ℂ → B.P r} {Δ c} (mem : ∀ t ∈ ball (0 : ℂ) 1, β t ∈ B.X r)
    (ddImpl : ∀ t ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (fun t => contDiffAtEqFderiv (β t)) t) (d1 : HasDerivAt (fun t => contDiffAtEqFderiv (β t)) Δ 0)
    (mulLePow : ∀ i, DifferentiableAt ℂ (fun t => θ (β t).2 i) 0) (h0 : intermediateFieldIdentity (co M) θ (β 0) c ≠ 0)
    (d2 : HasDerivAt (fun t => totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) c (β t)) 0 0) : Δ = 0 := by
  have m0 := mem 0 (mem_ball_self one_pos)
  have ev : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  let D : Fin (g + r) → Fin (g + r) → ℂ := fun i j => Δ (.inl (i, j))
  have e1 : ∀ i j, HasDerivAt (fun t => (β t).1 i j) (D i j) 0 := fun i j => hasDerivAt_pi.1 d1 (.inl (i, j))
  have e2 : ∀ i, HasDerivAt (fun t => B.D.co B.D.y₀ (β t).2 i) (Δ (.inr i)) 0 := fun i => hasDerivAt_pi.1 d1 (.inr i)
  have d3 : ∀ i, HasDerivAt (fun t => co M (β t).1 i) (deriv (fun t : ℂ => co M ((β 0).1 + t • Matrix.of D) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (β 0).1) :=
      (((a.b.hB1 g r).1 _ m0.1).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (β 0).1 + t • D) D 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add (Matrix.of.symm (β 0).1)
    have L : HasDerivAt (fun t i j => (β t).1 i j) D 0 := hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (e1 i)
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L rfl).congr_deriv (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  obtain ⟨S, q⟩ : ∃ S, ∀ k i, deriv (fun t : ℂ => co M ((β 0).1 + t • Matrix.of D) k) 0 * θ (β 0).2 i +
      co M (β 0).1 k * deriv (fun t => θ (β t).2 i) 0 = S * (co M (β 0).1 k * θ (β 0).2 i) :=
    ⟨_, fun k i => contDiffAtEqDeriv ((d3 k).mul (mulLePow i).hasDerivAt) ((d3 c.1).mul (mulLePow c.2).hasDerivAt) h0 (hasDerivAt_pi.1 d2 (k, i))⟩
  have key : ∀ A B' u v : ℂ, v ≠ 0 → A * v + u * B' = S * (u * v) → A = (S - B' / v) * u := fun A B' u v n e => by
    field_simp
    linear_combination e
  have f1 : Matrix.of D = 0 := b.imm _ m0.1 _ _ (Matrix.ext fun i j => (e1 j i).unique
    ((e1 i j).congr_of_eventuallyEq (ev.mono fun t h => (mem t h).1.1.apply i j))) fun k =>
      key _ _ _ _ (right_ne_zero_of_mul h0) (q k c.2)
  funext i
  rcases i with i | i
  · exact congrFun (congrFun f1 i.1) i.2
  by_cases k : ∃ t ∈ ball (0 : ℂ) 1, (β t).2 ≠ (β 0).2
  · exact (e2 i).deriv.symm.trans (s.imm (fun t => (β t).2) ⟨fun i t h =>
      (differentiableAt_pi.1 (ddImpl t h) (.inr i)).differentiableWithinAt, fun t h => (mem t h).2, k⟩ _
      (fun i => key _ (deriv (fun t : ℂ => co M ((β 0).1 + t • Matrix.of D) c.1) 0) _ (co M (β 0).1 c.1) (left_ne_zero_of_mul h0)
        (by linear_combination q c.1 i)) i)
  · exact (e2 i).unique ((hasDerivAt_const (0 : ℂ) (B.D.co B.D.y₀ (β 0).2 i)).congr_of_eventuallyEq (ev.mono fun t h =>
      congrArg (B.D.co B.D.y₀ · i) (by_contra fun n => k ⟨t, h, n⟩)))
include a y b s in
theorem imm {m : ℕ} {Ω : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → B.P r} (op : IsOpen Ω) (sub : Φ '' Ω ⊆ B.X r)
    (analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun w => contDiffAtEqFderiv (Φ w)) Ω) {w} (hw : w ∈ Ω) (inj : Function.Injective (fderiv ℂ (fun w => contDiffAtEqFderiv (Φ w)) w))
    (c) (h0 : intermediateFieldIdentity (co M) θ (Φ w) c ≠ 0) : Function.Injective (fderiv ℂ (fun w => totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) c (Φ w)) w) := by
  suffices H : ∀ v, (∀ t ∈ ball (0 : ℂ) 1, w + t • v ∈ Ω) → fderiv ℂ (fun w => totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) c (Φ w)) w v = 0 → v = 0 by
    refine (injective_iff_map_eq_zero _).2 fun v hvImpl => ?_
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1
      ((show ContinuousAt (fun t : ℂ => w + t • v) 0 by fun_prop).eventually_mem (op.mem_nhds (by simpa using hw)))
    refine (smul_eq_zero.1 (H ((ε : ℂ) • v) (fun t ht => ?_) (by rw [map_smul, hvImpl, smul_zero]))).resolve_left
      (by exact_mod_cast e0.ne')
    rw [smul_smul]
    refine he _ ?_
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 ht
  intro v hvImpl h
  have L : ∀ t₀, HasDerivAt (fun t : ℂ => w + t • v) v t₀ := fun t₀ => by
    simpa using ((hasDerivAt_id t₀).smul_const v).const_add w
  have e0 : w = w + (0 : ℂ) • v := by simp
  have ev : ∀ᶠ w in 𝓝 w, Φ w ∈ B.X r := (op.eventually_mem hw).mono fun w u => sub ⟨w, u, rfl⟩
  have a1 := analyticAtGt_25 a y s (analyticAtGtPolynomial w hw) ev
  have d2 := (differentiableAt_pi.2 fun i => ((a1 i).div (a1 c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 (L 0) e0
  rw [h] at d2
  exact (injective_iff_map_eq_zero _).1 inj v (uEqZero_6 a b s (β := fun t => Φ (w + t • v)) (fun t h => sub ⟨_, hvImpl t h, rfl⟩)
    (fun t h => ((analyticAtGtPolynomial _ (hvImpl t h)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t (L t) rfl).differentiableAt)
    ((analyticAtGtPolynomial w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (L 0) e0)
    (fun i => ((analyticAtGt_6 y s (analyticAtGtPolynomial w hw) ev i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (L 0) e0).differentiableAt)
    (by rwa [e0] at h0) d2)
include y b s in
theorem mvPolynomialIffAeval (m0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M) (hx : x ∈ B.X r) {c} (h0 : intermediateFieldIdentity (co M) θ x c ≠ 0) : ∃ K ⊆ B.X r, IsCompact K ∧
    ∀ᶠ u in 𝓝 (totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) c x), ∀ z ∈ B.X r, intermediateFieldIdentity (co M) θ z c ≠ 0 → totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) c z = u → z ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M K := by
  obtain ⟨k, i⟩ := c
  obtain ⟨⟨U, hU, xU⟩, sigInProof⟩ := b.off _ hx.1
  choose cc hcc using sigInProof
  have oneMemPow : ∀ᶠ v in 𝓝 (totalDegreeEqAeval (co M) k x.1), OptimalSubvarieties.subalgebraMvPolynomial finiteSet_3 v := by
    have u : ∀ j, co M x.1 j ≠ 0 → ∀ᶠ v : _ → ℂ in 𝓝 (totalDegreeEqAeval (co M) k x.1), v j ≠ 0 := fun j h =>
      (continuous_apply j).continuousAt.eventually_ne (div_ne_zero h (left_ne_zero_of_mul h0))
    filter_upwards [(eventually_all_finset U).2 fun j h => u _ (Finset.prod_ne_zero_iff.1 xU j h),
      eventually_all.2 fun o => u _ (hcc o)] with v p q
    exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 p⟩, fun o => ⟨_, q o⟩⟩
  obtain ⟨K, K1, K2, subgroupInProof_7⟩ := local_compact_nhds oneMemPow
  obtain ⟨K', s1, s2, s3Impl⟩ := b.proper K subgroupInProof_7 K2
  obtain ⟨T, hT, sqrtInProof_3⟩ := s.model.aevalIdentity_3 _ hx.2
  have p0 : 0 < ‖∏ j ∈ T, totalDegreeEqAeval θ i x.2 j‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun j h =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 sqrtInProof_3 j h) (right_ne_zero_of_mul h0))
  obtain ⟨ε, e0, he⟩ := exists_pos_mul_lt p0 (‖totalDegreeEqAeval θ i x.2‖ ^ T.card)
  have powBoundInProof : ∀ᶠ v : κ → ℂ in 𝓝 (totalDegreeEqAeval θ i x.2), ‖v‖ ^ T.card * ε < ‖∏ j ∈ T, v j‖ :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) he
  obtain ⟨K'', t1, t2, t3Impl⟩ := y.loc B.D M κ θ 𝒯 m0 maxLeMaxRightMap s ε e0
  refine ⟨K' ×ˢ K'', Set.prod_mono s1 t1, s2.prod t2, ?_⟩
  have c1 : Tendsto (fun (u : _ × κ → ℂ) j => u (j, i)) (𝓝 (totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) (k, i) x)) (𝓝 (totalDegreeEqAeval (co M) k x.1)) :=
    (continuous_pi fun _ => continuous_apply _).tendsto' _ _ (funext (existsTotalDegree h0))
  have c2 : Tendsto (fun (u : _ × κ → ℂ) j => u (k, j)) (𝓝 (totalDegreeEqAeval (intermediateFieldIdentity (co M) θ) (k, i) x)) (𝓝 (totalDegreeEqAeval θ i x.2)) :=
    (continuous_pi fun _ => continuous_apply _).tendsto' _ _ (funext (mulBoundInProof_85 h0))
  filter_upwards [c1.eventually_mem K1, c2.eventually powBoundInProof] with u p q
  rintro z hz n rfl
  simp only [existsTotalDegree n, mulBoundInProof_85 n] at p q
  obtain ⟨γ, h1, T', h2, e1⟩ := s3Impl z.1 hz.1 (co M z.1 k)⁻¹ (Set.mem_of_eq_of_mem (funext fun j => (div_eq_inv_mul _ _).symm) p)
  obtain ⟨δ, h3, y', h4, e2⟩ := t3Impl T hT z.2 hz.2 (by
    obtain ⟨t, v, e, q⟩ : ∃ (t : ℂ) (v : κ → ℂ), θ z.2 = t • v ∧ ‖v‖ ^ T.card * ε < ‖∏ j ∈ T, v j‖ :=
      ⟨θ z.2 i, _, funext fun j => (mul_div_cancel₀ _ (right_ne_zero_of_mul n)).symm, q⟩
    simp only [e, norm_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, norm_mul, norm_pow, mul_pow]
    rw [mul_comm ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left q.le (by positivity))
  exact ⟨γ, h1, δ, h3, (T', y'), ⟨h2, h4⟩, Prod.ext e1 e2⟩
include a y
theorem existsSubmoduleSubmodule_2 (t : BaseVarSubMembershipCondition) (maxLeMaxRightMap : 3 ∣ M) {γ} (u : γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) {δ} (v : δ ∈ B.D.subMembership M) (n : SubSubmoduleCondition l x) : ∃ l' : B.L r,
    SubSubmoduleCondition l' (valuationStrictBound γ δ x) ∧ valuationStrictBound γ δ '' submoduleSubmodule l x = submoduleSubmodule l' (valuationStrictBound γ δ x) ∧ ∀ 𝔲, OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l'.1 := by
  obtain ⟨η, -, -, -, h⟩ := (t g r B).1 γ (OptimalSubvarieties.baseVarInProof_2 a.l u) δ (subMembershipLePow y.lv _ maxLeMaxRightMap v)
  obtain ⟨l', c, -, -, h⟩ := h l
  exact ⟨l', (h x n).1, (h x n).2.2.1, (OptimalSubvarieties.traceDivisibility a.G a.l (OptimalSubvarieties.baseVarInProof_2 a.l u) c).2.1⟩
theorem existsValuationSubringAlgebraMap (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (m0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M) (n : SubSubmoduleCondition l x) {K : Set (B.P r)} (s1 : K ⊆ B.X r) (s2 : IsCompact K) :
    IsCompact (SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x) ∩ K) := by
  refine s2.of_isClosed_subset ?_ Set.inter_subset_right
  have f := (lc g r B M l x m0 n K s1 s2).1.isClosed_biUnion (f := fun Z => Z ∩ K) (by
    rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨l', n', e, -⟩ := existsSubmoduleSubmodule_2 a y t maxLeMaxRightMap u v n
    rw [e]
    exact (lc g r B M l' _ m0 n' K s1 s2).2)
  convert f using 1
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · exact fun ⟨⟨γ, u, δ, v, w, hw, e⟩, k⟩ => ⟨_, ⟨⟨γ, u, δ, v, rfl⟩, z, ⟨w, hw, e.symm⟩, k⟩, ⟨w, hw, e.symm⟩, k⟩
  · rintro ⟨_, ⟨⟨γ, u, δ, v, rfl⟩, -⟩, ⟨w, hw, e⟩, k⟩
    exact ⟨⟨γ, u, δ, v, w, hw, e.symm⟩, k⟩
end MixedShimura.NumberFieldLogHeightCondition_2
