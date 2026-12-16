import P.IntegralShimuraModels.FrobeniusCongruences.ReprConsVal
import P.PureShimuraVarieties.HermitianSymmetricDomains.MinpolyIdentityLie
set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions.M1Impl
open Matrix Complex Filter Topology PureShimura.L PureShimura.GradedRingModels PureShimura.IntegralExpansions.valuationSubringArithmeticAction
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero)
variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} (ρ : SubmoduleMatrixCondition D 𝔱) {g : FlipCondition D.n ℂ} {T : subgroupInProof}

theorem detEqN {ι : Type} [Fintype ι] {n : ℕ} (e : Module.Basis ι ℂ (MatrixMvPolynomialCondition n ℂ)) {A : FlipCondition n ℂ} {d : ι → ℂ}
    (h : ∀ i, A *ᵥ e i = d i • e i) : A.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [LinearMap.toMatrix_apply, toLin'_apply, mulEqDiagonal_2 e h, e.repr_self_apply, diagonal_apply]
  simp [eq_comm]
theorem proj (i : Fin ρ.r × Fin 3) : D.natDegreeNeEval_2 D.y₀ *ᵥ ρ.e i = (if i.1 ∈ Finset.univ.map ρ.J ∧ i.2 = 2 then 1 else 0 : ℂ) • ρ.e i ∧
    (i.1 ∈ Finset.univ.map ρ.J → i.2 = 0 → D.pm D.y₀ *ᵥ ρ.e i = ρ.e i) := by
  have a : (I • D.ofRealIdentity_2 D.y₀) *ᵥ ρ.e i = (if i.1 ∈ Finset.univ.map ρ.J then 1 - (i.2.1 : ℂ) else 0) • ρ.e i := by
    rw [Dt.ofRealIdentity_2, ← matrixMapSmulEq, ρ.subgroupZMod_3, sumIdentity_2, sum_mulVec, ← Finset.sum_ite_eq' _ i.1 fun _ => 1 - (i.2.1 : ℂ),
      Finset.sum_map, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => ρ.wt _ i
  rw [Dt.natDegreeNeEval_2, Dt.pm, show D.ofRealIdentity_2 D.y₀ ^ 2 = -(I • D.ofRealIdentity_2 D.y₀ * I • D.ofRealIdentity_2 D.y₀) by
    rw [smul_mul_smul_comm, I_mul_I, neg_one_smul, neg_neg, sq]]
  generalize I • D.ofRealIdentity_2 D.y₀ = A at a
  simp only [neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, a, mulVec_smul]
  obtain ⟨σ, b⟩ := i
  refine ⟨?_, fun h z => by rw [z]; simp only [h, ite_true, Fin.val_zero, Nat.cast_zero]; module⟩
  generalize ρ.e (σ, b) = v
  by_cases h : σ ∈ Finset.univ.map ρ.J
  · simp only [h, ite_true, true_and]
    fin_cases b <;> simp <;> module
  · simp only [h, ite_false, false_and]; module
theorem evalEqZero {g' : FlipCondition D.n ℂ} (a : MvPolynomialIsHomogeneousCondition D.L g) (u : g * g' = 1) {l : Fin ρ.r × Fin 3 → ℂ} (h : ∀ i, g *ᵥ ρ.e i = l i • ρ.e i) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun n => ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (by
  have k : ∀ i, ρ.e i ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun i => by
    by_cases e : i = (σ, 2)
    · have := congrArg (ρ.e i ⬝ᵥ · *ᵥ ρ.e (σ, 0)) (a.isKillingDistinct u)
      simp only [← mulVec_mulVec, dotProduct_mulVec _ gᵀ, vecMul_transpose, h, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, e] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 n) (by rw [e]; linear_combination this)
    have := vecMulTransposeDotProductMulVecEq (L := D.L) (ρ.e (σ, 1)) (ρ.e i) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, mulVec_smul, smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    refine (smul_eq_zero.1 this).resolve_left ?_
    obtain ⟨τ, b⟩ := i
    by_cases s : σ = τ
    · subst s; fin_cases b <;> simp at e ⊢
    · simp [s]
  refine funext fun j => (single_one_dotProduct j _).symm.trans ?_
  rw [← ρ.e.sum_repr (Pi.single j 1), sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, k, smul_zero]))
theorem castGtEqProd (cn : AutomorphicForms.BasisAevalIdentityCondition) {l : Fin ρ.r × Fin 3 → ℂ} (h : ∀ i, g *ᵥ ρ.e i = l i • ρ.e i) {y} (hy : y ∈ D.X) :
    D.castGt g y = ∏ j, l (ρ.J j, 2) := by
  have p := fun i => (proj ρ i).1
  have o := AutomorphicForms.P.castGtEqOne cn hy
  rw [Dt.castGt] at o ⊢
  generalize D.natDegreeNeEval_2 D.y₀ = P at *
  have c : P * g = g * P := aEqB_2 ρ.e fun i => by simp only [← mulVec_mulVec, h, p, mulVec_smul, smul_comm (l i)]
  have q : P * P = P := aEqB_2 ρ.e fun i => by rw [← mulVec_mulVec, p]; split_ifs with s <;> simp [p, s]
  rw [show P * g * D.e2 (D.co D.y₀ y) * P + (1 - P) = (g * P + (1 - P)) * (P * 1 * D.e2 (D.co D.y₀ y) * P + (1 - P)) by
    simp only [c, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, q, ← mul_assoc P P]; abel, det_mul, o, mul_one,
    detEqN ρ.e (d := fun i => if i.1 ∈ Finset.univ.map ρ.J ∧ i.2 = 2 then l i else 1) fun i => by
      rw [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, p]; split_ifs <;> simp [h],
    ← Finset.prod_map Finset.univ ρ.J fun σ => l (σ, 2), Fintype.prod_prod_type, ← Finset.prod_ite_mem_eq (Finset.univ.map ρ.J)]
  exact Finset.prod_congr rfl fun σ _ => by
    by_cases s : σ ∈ Finset.univ.map ρ.J <;> simp only [s] <;> simp
theorem differentiableAtGt_12 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ψ : E → MatrixMvPolynomialCondition D.n ℝ} {Λ : E →L[ℂ] MatrixMvPolynomialCondition D.n ℂ}
    (h : ∀ᶠ u in 𝓝 0, ψ u ∈ D.X ∧ D.co D.y₀ (ψ u) = Λ u) {F} (f : D.OpensDifferentiableAtToMulData F) : DifferentiableAt ℂ (fun u => F (ψ u)) 0 :=
  let ⟨_, p, q⟩ := f
  ((p.comp Λ.differentiable.differentiableOn fun _ u => ⟨_, u.1, u.2⟩).congr fun _ u => (q _ u.1).trans (congrArg _ u.2)).differentiableAt h
theorem secGt_4 (o : SubgroupMatRangeMatData T D) (t : ℂˣ) (f : T.R) : D.OpensDifferentiableAtToMulData fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.grImpl f
  choose φ p q using fun j => show D.OpensDifferentiableAtToMulData fun y => T.ev (o.sec y) (g j) by
    obtain ⟨A, b, c⟩ := T.idealMembership_2 (g j)
    obtain ⟨M, m, d⟩ := (o.op A).1 b
    exact ((o.isHomogeneousIdentity M j _ m).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun x γ r s => c x (d x γ r s)⟩, fun _ _ => by simp⟩).1.1
  exact ⟨fun ξ => ∑ j ∈ Finset.range N, t.1 ^ j * φ j ξ, .fun_sum fun j _ => (p j).const_mul _, fun y m => (map_sum _ _ _).trans
    (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (q j y m)))⟩

theorem y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem inj (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) : Set.InjOn (D.co D.y₀) D.X := fun y a y' a' e => by
  have c1 := ((ch D).1 _ y0Impl).2
  have t := (c1 y a).2.1
  rw [e] at t
  exact (((auImpl D).2.2 _ y0Impl).2.2.2 _ y' ((auImpl D).1 _ (((auImpl D).2.2 _ y0Impl).2.1 _ (c1 y' a').1)) (c1 y' a').2.1).1 y t
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ψ : E → MatrixMvPolynomialCondition D.n ℝ} {Λ : E →L[ℂ] MatrixMvPolynomialCondition D.n ℂ}
theorem chartImpl (ch : N.EqvSymCondition) (h : ∀ u, D.pm D.y₀ *ᵥ Λ u = Λ u) : ∃ ψ : E → MatrixMvPolynomialCondition D.n ℝ, ∀ᶠ u in 𝓝 0, ψ u ∈ D.X ∧ D.co D.y₀ (ψ u) = Λ u :=
  have t : Tendsto Λ (𝓝 0) (𝓝[{ξ | D.pm D.y₀ *ᵥ ξ = ξ}] D.co D.y₀ D.y₀) := tendsto_nhdsWithin_iff.2
    ⟨Λ.continuous.tendsto' 0 _ (by rw [map_zero, HeckeWronskians.Q.valueEqZero_208]), .of_forall h⟩
  ⟨fun u => Function.invFunOn (D.co D.y₀) D.X (Λ u), mem_of_superset (t ((((ch D).1 _ y0Impl).2 _ y0Impl).2.2.2 _ self_mem_nhdsWithin))
    fun _ h => Function.invFunOn_pos h⟩
theorem imm {M : ℕ} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯)
    (hψ : ∀ᶠ u in 𝓝 0, ψ u ∈ D.X ∧ D.co D.y₀ (ψ u) = Λ u) {Z : κ → E → ℂ} {d : κ → E →L[ℂ] ℂ} (hd : ∀ b, HasFDerivAt (Z b) (d b) 0)
    (v : ∀ u, ψ u ∈ D.X → ∃ s, ∀ b, Z b u = s * θ (ψ u) b) {b₀} (n0 : Z b₀ 0 ≠ 0) {c : E} {c₀ : ℂ} (h : ∀ b, d b c = c₀ * Z b 0) :
    Λ c = 0 := by_contra fun hValueNonneg_39 => by
  choose w groupInProof_4 using fun b => differentiableAtGt_12 hψ (B.differentiableAtGtTop b).1
  obtain ⟨s, hs⟩ := v _ hψ.self_of_nhds.1
  have k : ∀ b, w b c = w b₀ c / θ (ψ 0) b₀ * θ (ψ 0) b := fun b => by
    have := DFunLike.congr_fun (((hd b).fun_mul (groupInProof_4 b₀)).unique (((hd b₀).fun_mul (groupInProof_4 b)).congr_of_eventuallyEq
      (hψ.mono fun u r => (v _ r.1).elim fun s h => by simp only [h]; ring))) c
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h, hs] at this n0
    rw [div_mul_eq_mul_div, eq_div_iff (right_ne_zero_of_mul n0)]
    exact mul_left_cancel₀ (left_ne_zero_of_mul n0) (by linear_combination -this)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (((show Continuous fun z : ℂ => z • c by fun_prop).tendsto' (0 : ℂ) _
    (zero_smul ℂ c)).eventually hψ)
  replace hε : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ (z • (ε : ℂ) • c) ∈ D.X ∧ ∀ i, D.co D.y₀ (ψ (z • (ε : ℂ) • c)) i = z * (ε * Λ c i) :=
    fun z r => by
      rw [smul_smul]
      exact (hε (by simpa [abs_of_pos ε0, ε0] using r)).imp_right fun e i => by rw [e, map_smul, ← mul_assoc]; rfl
  obtain ⟨i, n1⟩ := Function.ne_iff.1 hValueNonneg_39
  replace n1 := mul_ne_zero (ofReal_ne_zero.2 ε0.ne') n1
  have b2Impl : (2⁻¹ : ℂ) ∈ Metric.ball 0 1 := by simpa using two_inv_lt_one
  have := B.imm (fun z => ψ (z • (ε : ℂ) • c)) ⟨fun i => (differentiableOn_id.mul_const _).congr fun z r => (hε z r).2 i,
    fun z r => (hε z r).1, _, b2Impl, fun z => mul_ne_zero (inv_ne_zero two_ne_zero) n1 (((hε _ b2Impl).2 i).symm.trans
      ((congrArg (D.co D.y₀ · i) z).trans (((hε 0 (by simp)).2 i).trans (zero_mul _))))⟩ (ε * (w b₀ c / θ (ψ 0) b₀)) (fun b =>
    ((groupInProof_4 b).comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0 : ℂ)).smul_const ((ε : ℂ) • c)) (zero_smul ℂ _).symm).deriv.trans (by
      rw [one_smul, map_smul, k b, zero_smul, mul_assoc]; rfl)) i
  rw [(((hasDerivAt_id' (0 : ℂ)).mul_const _).congr_of_eventuallyEq (Filter.eventually_of_mem
    (Metric.ball_mem_nhds 0 one_pos) fun z r => (hε z r).2 i)).deriv, one_mul] at this
  exact n1 this
end
theorem ringHomEqSupport (o : SubgroupMatRangeMatData T D) (y : D.y₀ ∈ submoduleInProof_2 𝔱) {δ} (fx : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : AutomorphicForms.StarCastGtCondition D ((o.mat δ).map Rat.cast) ∧
    MvPolynomialIsHomogeneousCondition D.L (idealEqFinrank (o.mat δ)) ∧ algebraicIndependentEqZero (o.mat δ) D.y₀ = D.y₀ ∧ ∀ i, ∃ l : ℂ, idealEqFinrank (o.mat δ) *ᵥ ρ.e i = l • ρ.e i := by
  obtain ⟨_, -, a, -⟩ := (o.inj.2 _).1 ⟨δ, rfl⟩
  have r := HeckeWronskians.P.aevalMemSubmodule ⟨(rank_of_isUnit _ ((Group.isUnit δ).map o.mat)).trans (Fintype.card_fin _), rfl, a⟩
  have s := (AdelicGaloisAction.Ab.ofRealInProof_3 r.1).2
  have e := HeckeWronskians.P.matrixIdentity_303 (o.mat δ)
  generalize o.mat δ = α at *
  have k : ∀ a ∈ 𝔱, α.map (Rat.cast : ℚ → ℝ) *ᵥ isAdicCompleteIdeal a = isAdicCompleteIdeal a := fun a m => funext fun i =>
    ((Rat.castHom ℝ).map_mulVec α a i).symm.trans (by rw [fx a m]; rfl)
  rw [e] at s
  exact ⟨r, s, (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) LinearMap.id)).2 (Set.forall_mem_image.2 k) y,
    existsEqOrNeOneSmul ρ.wt s fun σ => (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) LinearMap.id)).2 (Set.forall_mem_image.2
      fun a m => ((congrArg (· *ᵥ _) e.symm).trans (comapIdentityEqOfReal _ _).symm).trans (congrArg comapIdentity (k a m))) (ρ.tor σ)⟩
theorem natDegreeNeEval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → T.X} {d : T.R → E →L[ℂ] ℂ}
    (hd : ∀ f, HasFDerivAt (fun u => T.ev (x u) f) (d f) 0) (c : E) : ∃ v : T.R →ₗ[AlgebraicNumbersImpl] ℂ, (∀ f, v f = d f c) ∧
      ∀ f f', v (f * f') = T.ev (x 0) f * v f' + T.ev (x 0) f' * v f :=
  ⟨⟨⟨fun f => d f c, fun f f' => by
    rw [(hd _).unique (by simpa only [map_add] using (hd f).fun_add (hd f'))]; rfl⟩, fun a f => by
    have := (hd (a • f)).unique (((hd f).const_mul a.1).congr_of_eventuallyEq (.of_forall fun u => map_smul (T.ev (x u)) a f))
    exact DFunLike.congr_fun this c⟩, fun _ => rfl, fun f f' => DFunLike.congr_fun ((hd (f * f')).unique
      (((hd f).fun_mul (hd f')).congr_of_eventuallyEq (.of_forall fun u => map_mul (T.ev (x u)) f f'))) c⟩

theorem evalEqZero_19 (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) : SubringMvPolynomialCondition_4 := fun D 𝔱 ρ C M T o m one M0 M3Impl is x hx => by
  obtain ⟨t, rfl⟩ := (o.im.2 _ x).1 ((o.sc _ y0Impl).1.trans hx.symm)
  have pr : ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun y a => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y a).1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Fin T.n → ℂ) →L[ℂ] MatrixMvPolynomialCondition D.n ℂ, ∀ u, Λ u = ∑ i, u i • ρ.e (ρ.J (i.cast o.can.2), 0) :=
    ⟨LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ _), Fintype.linearCombination_apply ℂ _⟩
  obtain ⟨ψ, hψ⟩ := chartImpl (Λ := Λ) ch fun u => by
    rw [hΛ, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, (proj ρ _).2 (by simp) rfl]
  have castAddEqEval : ψ 0 = D.y₀ := inj ch auImpl hψ.self_of_nhds.1 y0Impl (by rw [hψ.self_of_nhds.2, map_zero, HeckeWronskians.Q.valueEqZero_208])
  choose d hd using fun f => differentiableAtGt_12 hψ (secGt_4 o t f)
  choose v v1 v2 using fun i => natDegreeNeEval (x := fun u => t • o.sec (ψ u)) hd (Pi.single i 1)
  refine ⟨v, ⟨by simpa only [castAddEqEval] using v2, fun c₀ c h => ?_⟩, fun δ fx => ?_⟩
  · obtain ⟨a, e, matrixInProof_91, -⟩ := is.aevalIdentity_18
    obtain ⟨I, n0, -⟩ := m.imm (t • o.sec (ψ 0))
    replace n0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n0)
    rw [← e.symm_apply_apply (I 0), ← Fin.cons_self_tail (e (I 0))] at n0
    generalize e (I 0) 0 = b₀, Fin.tail (e (I 0)) = μ at n0
    refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i : Fin T.n => (ρ.J (i.cast o.can.2), 0))
      fun _ _ e => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst e))) c ((hΛ c).symm.trans (imm (C.base M M0 M3Impl).1 hψ
        (fun b => hd (m.z (e.symm (Fin.cons b μ)))) (fun u r => ?_) n0 (c₀ := -c₀) fun b => ?_)))
    · obtain ⟨s, h⟩ := matrixInProof_91 (t • o.sec (ψ u))
      refine ⟨s * ∏ j, C.θ M (ψ u) (μ j), fun b => ?_⟩
      rw [h, pr _ r, show algebraicIndependentEqZero (D' := D) 1 (ψ u) = ψ u by simp [algebraicIndependentEqZero], e.apply_symm_apply, Fin.prod_univ_succ, mul_right_comm, mul_assoc]
      rfl
    rw [castAddEqEval, neg_mul, eq_neg_iff_add_eq_zero, add_comm, ← h (e.symm (Fin.cons b μ)), congrArg (d _) (pi_eq_sum_univ' c), map_sum]
    simp only [map_smul, v1, smul_eq_mul]
  have idealSpan_2 : ∀ a b, idealEqFinrank (o.mat (a * b)) = idealEqFinrank (o.mat a) * idealEqFinrank (o.mat b) := fun a b => by
    rw [map_mul]; exact Matrix.map_mul (f := Rat.castHom ℂ)
  obtain ⟨r, a, pairIdentity, h⟩ := ringHomEqSupport ρ o one.1.1.2.2 fx
  choose l hl using h
  obtain ⟨s, -, s1⟩ := (o.sc _ y0Impl).2 δ
  have mv : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (algebraicIndependentEqZero (o.mat δ) y) := fun y m => by
    obtain ⟨s', p, q⟩ := (o.sc y m).2 δ
    rw [p, T.mvPolynomialNeAeval, smul_comm, show s' = s from Units.ext (by rw [q, s1, castGtEqProd ρ cn hl m, castGtEqProd ρ cn hl y0Impl])]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, by rw [mv _ y0Impl, pairIdentity], fun Φ p i f => ?_, fun δ' fx' => ?_⟩
  · rw [s1, castGtEqProd ρ cn hl y0Impl, ← mul_pow, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ => evalEqZero ρ a
      ((idealSpan_2 δ δ⁻¹).symm.trans (by simp)) hl _, one_pow]
  · obtain ⟨A, hA⟩ : ∃ A : (Fin T.n → ℂ) →L[ℂ] Fin T.n → ℂ, ∀ u i, A u i = l (ρ.J (i.cast o.can.2), 0) * u i :=
      ⟨ContinuousLinearMap.mul ℂ _ fun i => l (ρ.J (i.cast o.can.2), 0), fun _ _ => rfl⟩
    have k : ∀ᶠ u in 𝓝 0, T.ev (t • o.sec (ψ u)) (Φ f) = T.ev (t • o.sec (ψ (A u))) f :=
      (hψ.and ((A.continuous.tendsto' 0 0 (map_zero A)).eventually hψ)).mono fun u b => by
        have := HeckeWronskians.Q.ofRealIdentity_19 r.1 D.y₀ (ψ u)
        rw [show _ *ᵥ D.y₀ = _ from pairIdentity, show ((o.mat δ).map Rat.cast).map ofReal = idealEqFinrank (o.mat δ) from HeckeWronskians.P.matrixIdentity_303 (o.mat δ), b.1.2, hΛ, mulVec_sum,
          Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, hl, smul_smul, mul_comm, ← hA], ← hΛ, ← b.2.2] at this
        rw [p, mv _ b.1.1, ← inj ch auImpl (r.2 _ b.1.1) b.2.1 this, algebraicIndependentEqZero]
    have h := hd f
    rw [← map_zero A] at h
    rw [v1, v1, (hd (Φ f)).unique ((h.comp 0 A.hasFDerivAt).congr_of_eventuallyEq k), ← smul_eq_mul, ← map_smul]
    exact congrArg (d f) (funext fun j => by by_cases e : j = i <;> simp [hA, e])
  · choose l' hl' using (ringHomEqSupport ρ o one.1.1.2.2 fx').2.2.2
    refine o.inj.1 (Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((idealSpan_2 _ _).trans (.trans (aEqB_2 ρ.e fun i => ?_) (idealSpan_2 _ _).symm)))
    simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_comm (l i)]

end PureShimura.IntegralExpansions.M1Impl
