import P.InvariantKernelsAndNorms.FundamentalDomains.CanonicalHeightsBaseCondition
import P.SpecialClosureComplexity.Eigenspaces.PowMulPowEqOneDenseRange
import P.PureShimuraVarieties.SiegelSets.EqvBij
import P.PureShimuraVarieties.SymplecticEmbeddings.Submodule
import P.SpecialClosureComplexity.AdicRootDecompositions.Submonoid
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SubgroupCarrier

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L Asymptotics
open NormedSpace (exp)
open W (subgroupInProof_4 matrixInProof_6)
section
variable {𝔸 ι : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸)) {l : Filter ι} [l.NeBot] {r : ι → ℝ} {x : ι → 𝔸} {X Y : 𝔸}
include cl
theorem valuationLtOne_5 (m : ∀ᶠ i in l, exp (x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) : exp X ∈ C := by
  have t := (tendsto_nat_floor_div_atTop.comp hr).smul h
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [m, hr.eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
  exact pow_mem a _
theorem expMemC_2 (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) (t : ℝ) :
    exp (t • X) ∈ C := by
  rcases lt_trichotomy t 0 with n | rfl | p
  · exact valuationLtOne_5 cl (.of_forall fun i => (m i).2) (hr.const_mul_atTop (neg_pos.2 n)) (by simpa [mul_smul] using h.const_smul t)
  · simpa using one_mem C
  · exact valuationLtOne_5 cl (.of_forall fun i => (m i).1) (hr.const_mul_atTop p) (by simpa [mul_smul] using h.const_smul t)
theorem expMemC_5 (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have d : HasDerivAt (fun t : ℝ => exp (t • X) * exp (t • Y)) (X + Y) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const Y (0 : ℝ))
  have e : exp ((0 : ℝ) • X) * exp ((0 : ℝ) • Y) = exp 0 := by simp
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  exact valuationLtOne_5 cl (((e ▸ d.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually h.eventually_right_inverse |>.mono fun t a =>
    a.symm ▸ mul_mem (hX t) (hY t)) tendsto_inv_nhdsGT_zero k
end
section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {C : Submonoid (FlipCondition n ℝ)} (cl : IsClosed (C : Set (FlipCondition n ℝ))) {X Y : FlipCondition n ℝ}
include cl
theorem expMemC_4 {r : ℕ → ℝ} {x : ℕ → FlipCondition n ℝ} (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r atTop atTop)
    (h : Tendsto (fun i => r i • x i) atTop (𝓝 X)) (t : ℝ) : exp (t • X) ∈ C := expMemC_2 cl m hr h t
theorem expMemC_7 (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := expMemC_5 cl hX hY
end

theorem tendstoGtAtTop_76 {D : Dt} {g g' : FlipCondition D.n ℝ} (a : MvPolynomialIsHomogeneousCondition D.L g) (i : g * g' = 1) {x} (hx : x ∈ D.X) (f : g *ᵥ x = x) :
    ∃ N : ℕ → ℕ, Tendsto (fun k => g ^ (N k + 1)) atTop (𝓝 1) := by
  obtain ⟨K, -, hK⟩ := MonodromyBounds.PbImpl.existsNeZeroInjective D
  have b : ∀ {g g' : FlipCondition D.n ℝ}, MvPolynomialIsHomogeneousCondition D.L g → g * g' = 1 → g *ᵥ x = x → ∀ k : ℕ, g ^ k ∈ Set.univ.pi fun _ => Set.univ.pi fun _ =>
      Set.Icc (-(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (K * ((1 + ‖x‖) * (1 + ‖x‖))) := fun {g g'} a i f k p _ q _ => by
    have : g ^ k *ᵥ x = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, f, ih]
    exact abs_le.1 ((hK _ ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one k i), E.IsRegularIsAdicCompleteCondition.succPowSucc a k⟩ x hx p q).trans_eq (by rw [this]))
  have c := isCompact_univ_pi fun _ : Fin D.n => isCompact_univ_pi fun _ : Fin D.n =>
    isCompact_Icc (a := -(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (b := K * ((1 + ‖x‖) * (1 + ‖x‖)))
  have i' := mul_eq_one_comm.1 i
  obtain ⟨⟨A, A'⟩, -, φ, finsuppAntidiagIffDegree, t⟩ := IsCompact.tendsto_subseq (X := submoduleInProof_4 D.n × submoduleInProof_4 D.n) (c.prod c)
    (x := fun k => (of.symm (g ^ k), of.symm (g' ^ k))) fun k =>
    ⟨b a i f k, b (a.fderivIdentity i) i' (by nth_rewrite 1 [← f]; rw [mulVec_mulVec, i', one_mulVec]) k⟩
  have t1 : Tendsto (fun k => g ^ φ k) atTop (𝓝 (of A)) := t.fst_nhds
  have t2 : Tendsto (fun k => g' ^ φ k) atTop (𝓝 (of A')) := t.snd_nhds
  choose N hN using fun k => Nat.exists_eq_add_of_lt (finsuppAntidiagIffDegree (Nat.lt_succ_self k))
  refine ⟨N, tendsto_nhds_unique ((t1.mul t2).congr fun k => pow_mul_pow_eq_one _ i) tendsto_const_nhds ▸
    ((t1.comp (tendsto_add_atTop_nat 1)).mul t2).congr fun k => ?_⟩
  rw [Function.comp, show φ (k + 1) = N k + 1 + φ k by have := hN k; simp only [Nat.succ_eq_add_one] at this; omega, pow_add _ _ (φ k),
    mul_assoc, pow_mul_pow_eq_one _ i, mul_one]

theorem subgroupSubsetC_2 (gp : IsHomogeneousAevalCondition) {D : Dt} {C : Submonoid (FlipCondition D.n ℝ)} (cl : IsClosed (C : Set (FlipCondition D.n ℝ))) (top : ∀ v, exp (ad D.L ℝ v) ∈ C) :
    subgroupInProof_4 D ⊆ C := by
  obtain ⟨-, -, continuousLinearMapInProof, subgroupInProof_2, -⟩ := gp D
  have nb : ∀ᶠ g in 𝓝[{g | N.IsUnitCondition D g}] 1, g ∈ C := mem_of_superset (subgroupInProof_2 _ univ_mem) (by
    rintro _ ⟨v, -, rfl⟩
    exact top v)
  refine fun g m => isPreconnected_connectedComponentIn.induction₂' (fun a b => a ∈ C → b ∈ C) (fun a measureInProof_2 => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) (subgroupMembership_6 D) m (one_mem C)
  by_cases h : a ∈ C
  · have : Tendsto (a⁻¹ * ·) (𝓝[subgroupInProof_4 D] a) (𝓝[{g | N.IsUnitCondition D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨nonsing_inv_mul a (continuousLinearMapInProof a measureInProof_2).1.1.1 ▸ ((continuous_const_mul _).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun b submoduleInProof_8 => (continuousLinearMapInProof _ ((continuousLinearMapInProof _ (continuousLinearMapInProof a measureInProof_2).2.1).2.2 b submoduleInProof_8)).1.1⟩
    exact (this.eventually nb).mono fun b k => ⟨fun _ => mul_nonsing_inv_cancel_left a b (continuousLinearMapInProof a measureInProof_2).1.1.1 ▸ mul_mem h k, fun _ => h⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (cl.isOpen_compl.mem_nhds h) fun b k => ⟨fun p => (h p).elim, fun p => (k p).elim⟩)
theorem subgroupSubsetC (gp : IsHomogeneousAevalCondition) (cardIdentityEqZero : ChevalleyGroups.CharZeroSubmoduleCondition_2) {D : Dt} {M : ℕ} {τ : FlipCondition D.n ℚ} (sp : W.IsStarProjectionCondition D) (M0 : 0 < M) (iso : D.subsemiringDep D τ) {x} (hx : x ∈ D.X)
    (fx : matrixInProof_6 τ *ᵥ x = x) (existsNumberFieldFinrank : ¬ IsOfFinOrder τ) {C : Submonoid (FlipCondition D.n ℝ)} (cl : IsClosed (C : Set (FlipCondition D.n ℝ))) (m1 : matrixInProof_6 τ ∈ C)
    (prodEqMul : ∀ γ ∈ D.subMembership M, idealIdentity ℝ γ ∈ C) : subgroupInProof_4 D ⊆ C := by
  obtain ⟨-, -, -, subgroupInProof_2, -⟩ := gp D
  obtain ⟨c, hc⟩ : ∃ c : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), ∀ v, v ∈ c ↔ ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C :=
    ⟨⟨⟨⟨{v | ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C}, fun a b t => by
      rw [addIdentity_2, smul_add]; exact expMemC_7 cl (fun s => by rw [smul_smul]; exact a _) fun s => by rw [smul_smul]; exact b _⟩,
      fun t => by simpa [valueEqZero] using one_mem C⟩, fun s v a t => by rw [matrixMapSmulEq, smul_smul]; exact a _⟩, fun _ => Iff.rfl⟩
  have id := cardIdentityEqZero D M ℝ M0 (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.notBallCountable sp) c fun γ m v a => (hc _).2 fun t => by
    have := mul_mem (mul_mem (prodEqMul γ m) ((hc v).1 a t)) (prodEqMul _ (inv_mem m))
    rwa [← inv_eq_right_inv (idealIdentityIdentity γ).1, ← Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ (idealIdentityIdentity γ).1), inv_eq_right_inv (idealIdentityIdentity γ).1,
      mul_smul_comm, smul_mul_assoc, ← idealIdentityIdentity_5 (((canonicalHeights D M).1 γ).1 m).1] at this
  suffices top : c = ⊤ from subgroupSubsetC_2 gp cl fun v => by simpa using (hc v).1 (top.ge trivial) 1
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := ℝ) D.mem
  have sumMemMulCommMem : ∀ v, ∀ b ∈ o c, ad D.L ℝ v *ᵥ b ∈ o c := fun v b m => (oneMemPow _ _).2 fun w a =>
    neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq v w b).symm.trans ((oneMemPow _ _).1 m _ (id v w a)))
  have disjointCen : ∀ b ∈ c, b ∈ o c → b = 0 := fun b m m' => by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, (oneMemPow _ _).1 (by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem m' (Submodule.smul_mem _ _ (sumMemMulCommMem _ _ (sumMemMulCommMem _ _ m')))) b m, neg_zero])
  have cm : ∀ u ∈ c, ∀ b ∈ o c, Commute (ad D.L ℝ u) (ad D.L ℝ b) := fun u m b m' => sub_eq_zero.1 (by
    rw [← mulIdentity_3, disjointCen _ (by rw [mulVecDotProductEq]; exact neg_mem (id b u m)) (sumMemMulCommMem u b m'), valueEqZero])
  have cardIdentity_2 : ∀ V, (∀ b ∈ o V, b = 0) → V = ⊤ := fun V h => eq_top_iff.2 fun v _ => powBoundInProof V ▸ (oneMemPow _ _).2 fun b m => by rw [h b m, zero_dotProduct]
  obtain ⟨P, hP⟩ : ∃ P : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ, ∀ v, P v ∈ o c ∧ v - P v ∈ c := by
    have := cardIdentity_2 (o c ⊔ c) fun b m => disjointCen b (powBoundInProof c ▸ (oneMemPow _ _).2 fun w a => (oneMemPow _ _).1 m w (Submodule.mem_sup_left a))
      ((oneMemPow _ _).2 fun w a => (oneMemPow _ _).1 m w (Submodule.mem_sup_right a))
    obtain ⟨R, e⟩ := ((o c).subtype.coprod c.subtype).exists_rightInverse_of_surjective (by
      rwa [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype])
    exact ⟨(o c).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ R, fun v => ⟨(R v).1.2,
      Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (LinearMap.congr_fun e v).symm) (R v).2.2⟩⟩
  have a : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_6 τ) := matrixIdentity_14 iso.2.2
  have i := mul_nonsing_inv (matrixInProof_6 τ) ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (bijectiveSubsetMatrix iso).1.1))
  obtain ⟨N', hPowMulPowEqOne_3⟩ := tendstoGtAtTop_76 a i hx fx
  have maxLeMaxRightMap : (matrixInProof_6 τ)⁻¹ ∈ C := cl.mem_of_tendsto (one_mul (matrixInProof_6 τ)⁻¹ ▸ hPowMulPowEqOne_3.mul_const _) (.of_forall fun k => by
    rw [pow_succ, mul_assoc, i, mul_one]; exact pow_mem m1 _)
  have ap : ∀ k : ℕ, ∃ j : ℕ, ∃ v ∈ Metric.ball (0 : MatrixMvPolynomialCondition D.n ℝ) (1 / (k + 1)), exp (ad D.L ℝ v) = matrixInProof_6 τ ^ (j + 1) := fun k =>
    (((tendsto_nhdsWithin_iff (s := {g | N.IsUnitCondition D g})).2 ⟨hPowMulPowEqOne_3, .of_forall fun k => ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one _ i), E.IsRegularIsAdicCompleteCondition.succPowSucc a _⟩⟩).eventually
      (subgroupInProof_2 _ (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat))).exists.elim fun j h => ⟨_, h⟩
  choose j v v1 v2 using ap
  obtain ⟨k, z⟩ : ∃ k, P (v k) = 0 := by
    by_contra! n
    have mapDomainEqDegree : Tendsto (fun k => ‖P (v k)‖) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((P.continuous_of_finiteDimensional.tendsto 0).comp (squeeze_zero_norm (fun k => (mem_ball_zero_iff.1 (v1 k)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)).norm, .of_forall fun k => norm_pos_iff.2 (n k)⟩
    obtain ⟨w, w1Impl, φ, finsuppAntidiagIffDegree, t⟩ := (isCompact_sphere (0 : MatrixMvPolynomialCondition D.n ℝ) 1).tendsto_subseq (x := fun k => ‖P (v k)‖⁻¹ • P (v k)) fun k =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (n k))
    refine Metric.ne_of_mem_sphere w1Impl one_ne_zero (disjointCen w ((hc w).2 (expMemC_4 cl (x := fun k => ad D.L ℝ (P (v (φ k)))) (fun k => ?_)
      (tendsto_inv_nhdsGT_zero.comp (mapDomainEqDegree.comp finsuppAntidiagIffDegree.tendsto_atTop)) ((((matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional.tendsto w).comp t).congr
        fun k => matrixMapSmulEq _ _))) ((o c).closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => (o c).smul_mem _ (hP _).1)))
    have u := (hc _).1 (hP (v (φ k))).2
    have q : Commute (ad D.L ℝ (v (φ k) - P (v (φ k)))) (ad D.L ℝ (v (φ k))) := by
      simpa [← addIdentity_2] using (Commute.refl _).add_right (cm _ (hP (v (φ k))).2 _ (hP (v (φ k))).1)
    have p1 := mul_mem (u (-1)) (pow_mem m1 (j (φ k) + 1))
    have p2 := mul_mem (u 1) (pow_mem maxLeMaxRightMap (j (φ k) + 1))
    rw [← v2, neg_one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_left, subIdentity, neg_sub, sub_add_cancel] at p1
    rw [inv_pow', ← v2, ← Matrix.exp_neg, one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_right, subIdentity, ← sub_eq_add_neg,
      sub_sub_cancel_left] at p2
    exact ⟨p1, p2⟩
  have arrGt : ∀ b ∈ o c, matrixInProof_4 (τ ^ (j k + 1)) *ᵥ b = b := fun b m => injectiveLieAlgebra D.mem (by
    rw [show matrixInProof_4 (τ ^ (j k + 1)) = exp (ad D.L ℝ (v k)) from (map_pow (E.IsRegularIsAdicCompleteCondition.idealEqFinrank ℝ) τ _).trans (v2 k).symm, (rangeEqExp _).singleIdentity_3 (expEqOne_2 _),
      (cm _ (by simpa [z] using (hP (v k)).2) b m).exp_left.eq, mul_assoc, expEqOne_2, mul_one])
  obtain h | h := sp.2 (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}) fun y w m => by
    refine (Submodule.span_le (p := Submodule.comap (ad D.L ℚ y).mulVecLin
      (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}))).2 ?_ m
    rintro _ ⟨b, m, φ, rfl⟩
    exact Submodule.subset_span ⟨_, sumMemMulCommMem (isAdicCompleteIdeal y) b m, φ, by rw [matrixIdentity_12, matrixIdentity_24]; rfl⟩
  · exact cardIdentity_2 c fun b m => (submoduleIff (U := ⊥) (W := ⊥)).2 (fun y e => by rw [show y = 0 from e]; exact _root_.funext fun _ => Rat.cast_zero)
      (toRMemSubmodule.2 fun φ => h.le (Submodule.subset_span ⟨b, m, φ, rfl⟩))
  refine (existsNumberFieldFinrank (isOfFinOrder_iff_pow_eq_one.2 ⟨_, (j k).succ_pos, mulVec_injective (_root_.funext fun y => ?_)⟩)).elim
  refine (Submodule.span_le (p := LinearMap.eqLocus (τ ^ (j k + 1)).mulVecLin (1 : FlipCondition D.n ℚ).mulVecLin)).2 ?_ (h.ge (x := y) trivial)
  rintro _ ⟨b, m, φ, rfl⟩
  exact (matrixIdentity_24 φ _ b).symm.trans (by rw [arrGt b m]; exact (one_mulVec _).symm)
theorem denseInProof_3 : SubalgebraPrimeCondition_4 := by
  intro gp cardIdentityEqZero D M τ sp M0 iso ⟨_, hx, fx⟩ existsNumberFieldFinrank
  have m := Submonoid.subset_closure (s := insert τ (isAlgebraicIff '' D.subMembership M))
  generalize Submonoid.closure (insert τ (isAlgebraicIff '' D.subMembership M)) = S at m ⊢
  have e : ((S.map (E.IsRegularIsAdicCompleteCondition.idealEqFinrank ℝ)).topologicalClosure : Set (FlipCondition D.n ℝ)) = closure (matrixInProof_6 '' S) := congrArg closure (Submonoid.coe_map _ _)
  rw [← e]
  exact subgroupSubsetC gp cardIdentityEqZero sp M0 iso hx fx existsNumberFieldFinrank (Submonoid.isClosed_topologicalClosure _) (e.ge (subset_closure ⟨_, m (Set.mem_insert _ _), rfl⟩))
    fun γ g => e.ge (subset_closure ⟨_, m (Set.mem_insert_of_mem _ ⟨γ, g, rfl⟩), E.ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ⟩)

end PureShimura.InvariantKernel.M
