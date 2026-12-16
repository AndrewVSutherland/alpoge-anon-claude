import P.InvariantKernelsAndNorms.RootOfUnityAverages.PolynomialIdentity
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NormIntegralLeOfNormLeIntegralMulLeftEqSelf
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialCondition_2
open Matrix Complex Metric Filter Topology MeasureTheory
open W (subgroupInProof_4 idealEqLog)
open InvariantKernel (derivLogDeriv mvPolynomialInProof_22 FlipClosedCondition ModelClosedConditionCondition IsHomogeneousAevalCondition PrimrecPrimrecRelCondition_2 ValuationSubringOverCondition_3 SubmoduleAlgCondition FinrankSubringCondition SubmoduleTransposeCondition submoduleInProof_4 SubgroupCondition_3)
open AutomorphicForms (cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
variable {D : Dt} {gp : IsHomogeneousAevalCondition}

theorem coeffEqZero : D.co D.y₀ D.y₀ = 0 := by
  have := L.lieIdentity D.mem (L.matrixEqZero_24 D.mem).1
  rw [← (L.matrixEqZero_24 D.mem).2] at this
  rw [this]; ext i; simp [Lie.xiImpl, Lie.colIdentity, comapIdentity]
theorem matrixInProof_58 {k τ a B : ℝ} (h : k * τ ^ 2 = 1) (t : 0 < τ) (b : 0 < B) : √a < B * τ ↔ k * a < B ^ 2 := by
  rw [Real.sqrt_lt' (by positivity), mul_pow, ← mul_lt_mul_iff_left₀ (pow_pos t 2) (b := k * a), mul_right_comm, h, one_mul]
theorem continuousGtOfReal : Continuous fun p : FlipCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℂ => (D.natDegreeNeEval_2 D.y₀ * p.1.map ofReal * D.e2 p.2 * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀)).det :=
  ((((continuous_const.matrix_mul (continuous_fst.matrix_map continuous_ofReal)).matrix_mul
    (AutomorphicForms.P.continuousInProof_5.comp continuous_snd)).matrix_mul continuous_const).add continuous_const).matrix_det
def polynomialMvPolynomial_3 (gp : IsHomogeneousAevalCondition) (D : Dt) (g : submonoidInProof_9 gp D) : submoduleInProof_4 D.n := g.1
theorem volumeMeasure [MeasurableSpace (submonoidInProof_9 gp D)] [BorelSpace (submonoidInProof_9 gp D)] {ν} (h : SubgroupCondition_3 D ν) : ∃ μ : Measure (submonoidInProof_9 gp D), μ.IsMulLeftInvariant ∧
    MeasurableEmbedding (polynomialMvPolynomial_3 gp D) ∧ μ.map (polynomialMvPolynomial_3 gp D) = ν := by
  have em := IsClosedEmbedding.measurableEmbedding (f := polynomialMvPolynomial_3 gp D) (gp D).1.isClosedEmbedding_subtypeVal
  have e := (em.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.2 h.1)
    fun g hg => ⟨⟨g, hg⟩, rfl⟩))
  refine ⟨_, ⟨fun g => em.map_injective ?_⟩, em, e⟩
  have := h.2.1 g g.2
  rw [← e] at this
  exact (Measure.map_map em.measurable (measurable_const_mul g)).trans ((Measure.map_map (Continuous.measurable
    (f := fun a : submoduleInProof_4 D.n => ((g.1 * of a : FlipCondition D.n ℝ) : submoduleInProof_4 D.n)) (continuous_const_mul g.1)) em.measurable).symm.trans this)

variable {e : ℕ} {d : Fin 2 → ℕ} {S : submoduleAddSubmonoid (submonoidInProof_9 gp D) D.X e d} {l : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] (Fin e → ℂ)}
theorem mulEqDiagonal (cn : BasisAevalIdentityCondition) (topEquivFin : ModelClosedConditionCondition) (J : S.LstSubgroupCondition (fun g x => mvPolynomialInProof_22 D g x) fun x => cardEqT D x) (y1Impl : S.y.1 = D.y₀) :
    ∀ g : submonoidInProof_9 gp D, mvPolynomialInProof_22 D (g⁻¹).1 S.y = star (mvPolynomialInProof_22 D g S.y) := fun g => by
  have mvPolynomialInProof : kroneckerMapEqTrace D S.y = 1 := by simp [kroneckerMapEqTrace, y1Impl, coeffEqZero, Dt.e2, L.valueEqZero]
  have a := ((topEquivFin D _ S.y.2).2.2.1 _ (g⁻¹ • S.y).2).2.2.2 _ (aevalMemSubmodule g)
  have b := J.fderivIdentity g (g⁻¹ • S.y)
  rw [show g.1 *ᵥ (g⁻¹ • S.y).1 = S.y.1 from congrArg Subtype.val (smul_inv_smul g S.y),
    ((topEquivFin D (g.1 *ᵥ S.y.1) (g • S.y).2).2.2.1 _ S.y.2).1, mvPolynomialInProof, AutomorphicForms.P.castGtEqOne cn (y := g.1 *ᵥ S.y.1) (g • S.y).2,
    AutomorphicForms.P.castGtEqOne cn (g⁻¹ • S.y).2, star_one, one_mul] at a
  rw [smul_inv_smul] at b
  exact b.trans (inv_eq_of_mul_eq_one_right a)
theorem measurableGtMvPolynomial [MeasurableSpace (submonoidInProof_9 gp D)] (em : MeasurableEmbedding (polynomialMvPolynomial_3 gp D)) :
    ∀ x : D.X, Measurable fun g : submonoidInProof_9 gp D => mvPolynomialInProof_22 D (g⁻¹).1 x := fun x => by
  have subIdentity_4 : (fun (g : submoduleInProof_4 D.n) i j => (of g)⁻¹ i j) ∘ polynomialMvPolynomial_3 gp D = fun g => polynomialMvPolynomial_3 gp D g⁻¹ := rfl
  have m : Measurable fun g : submonoidInProof_9 gp D => polynomialMvPolynomial_3 gp D g⁻¹ := by rw [← subIdentity_4]; exact instInvMatrix.comp em.measurable
  have c : Continuous fun a : FlipCondition D.n ℝ => mvPolynomialInProof_22 D a x := (continuousGtOfReal.comp (Continuous.prodMk_left (D.co D.y₀ x)) :)
  have c' : Continuous fun a : submoduleInProof_4 D.n => mvPolynomialInProof_22 D a x := c
  exact (c'.measurable.comp m :)
theorem isAdicCompleteIdeal_2 (hA : ∀ x, S.A x = l (D.co D.y₀ x)) : Continuous fun g : submonoidInProof_9 gp D => S.A (g • S.y) := by
  simp only [hA]
  exact l.continuous.comp (((L.continuousContinuous D).1 D.y₀ (y0Impl D).2).1.comp_continuous
    (continuous_subtype_val.matrix_mulVec continuous_const) fun g => (g • S.y).2)
theorem bjImpl (cn : BasisAevalIdentityCondition) (hq : ∀ x z, S.q x z = √(derivLogDeriv D x z)) :
    ∀ R, ∃ M, ∀ (s : submonoidInProof_9 gp D) (z : D.X), S.q S.y (s • S.y) ≤ R → ‖mvPolynomialInProof_22 D s z‖ ≤ M := fun R => by
  obtain ⟨B, _, b, -⟩ := (cn D).2.2.2.2
  obtain ⟨M, hM⟩ := ((((gp D).2.2.2.2 _ S.y.2).1 (R ^ 2)).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn
    continuousGtOfReal.continuousOn
  exact ⟨M, fun s z h => hM (s, D.co D.y₀ z) ⟨⟨s.2, (Real.sqrt_le_iff.1 ((hq _ _).ge.trans h)).2⟩,
    mem_closedBall_zero_iff.2 (b _ z.2).2.2.2.2⟩⟩
theorem aevalIdentity_12 (topEquivFin : ModelClosedConditionCondition) (hA : ∀ x, S.A x = l (D.co D.y₀ x)) (y1Impl : S.y.1 = D.y₀) :
    ∀ a : ℂ, ‖a‖ = 1 → ∃ r : submonoidInProof_9 gp D, r • S.y = S.y ∧ ∀ x, S.A (r • x) = a • S.A x := fun a h => by
  have b := (topEquivFin D D.y₀ (y0Impl D).2).2.2.2 (-a.arg)
  rw [← L.matrixMapSmulEq, show exp (-((-a.arg : ℝ) * I)) = a by simpa [h] using norm_mul_exp_arg_mul_I a] at b
  exact ⟨⟨_, (gp D).2.1 _⟩, injOnInProof ((b _ S.y.2).trans (by rw [y1Impl, coeffEqZero, smul_zero])), fun x => by
    rw [hA, hA, ← map_smul]; exact congrArg l (b _ x.2)⟩

theorem proj (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (tr : FlipClosedCondition) (topEquivFin : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (nu : PrimrecPrimrecRelCondition_2) (cl : ValuationSubringOverCondition_3) (ha : SubmoduleAlgCondition) (ke : FinrankSubringCondition) : SubmoduleTransposeCondition :=
    fun D => by
  obtain ⟨e, d, S, l, hy, hq, -, -, hA, -, J, hχ⟩ := aevalIdentity_2 tr topEquivFin gp nu cl (D := D) (t := fun _ => 1)
    ⟨fun _ => ⟨aevalMemSubmodule (1 : submonoidInProof_9 gp D), mul_one _, one_mulVec _, (y0Impl D).2⟩, fun v _ h => L.mulMemOfReal ((one_mulVec v).symm.trans (h 0))⟩
  replace J := J cn
  obtain ⟨ch, -⟩ := addBound_2 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨C, hC⟩ := ke D ν hν
  let _ : MeasurableSpace (submonoidInProof_9 gp D) := borel _
  have : BorelSpace (submonoidInProof_9 gp D) := ⟨rfl⟩
  obtain ⟨μ, _, em, rfl⟩ := volumeMeasure (gp := gp) hν
  have c0 := S.coeffEqF
  have y1Impl : S.y.1 = D.y₀ := congrArg _ hy
  have matrixInProof_43 : ∀ g : submonoidInProof_9 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨R, c, hR⟩ := hC ε hε
  obtain ⟨B, constantZeroImpl, B1Impl⟩ : ∃ B : ℝ, 0 < B ∧ R ≤ B ^ 2 := ⟨|R| + 1, by positivity, by nlinarith [le_abs_self R, abs_nonneg R]⟩
  obtain ⟨c₂, h₂⟩ := mvPolynomialEqAlgebraMap_8 (small (3 * (S.c * B)) one_pos)
  refine ⟨(3 * (S.c * B)) ^ 2, max c c₂, fun k hk Φ m b => ?_⟩
  obtain ⟨τ, t0, t1, t2, -⟩ := h₂ k (le_of_max_le_right hk)
  obtain ⟨k1Impl, k2Impl, k3, k4⟩ := hR k (le_of_max_le_left hk)
  have p0 : 0 < S.c * (B * τ) := by positivity
  clear hC hR hν h₂
  rw [em.integrable_map_iff] at k1Impl
  simp only [em.setIntegral_map, em.integral_map] at k2Impl k3 k4
  rw [← y1Impl] at k1Impl k2Impl k3 k4
  obtain ⟨u, u1, primrecGtUnpair⟩ := J.proj (mulEqDiagonal cn topEquivFin J y1Impl) (measurableGtMvPolynomial em) (isAdicCompleteIdeal_2 hA) (bjImpl cn hq) (aevalIdentity_12 topEquivFin hA y1Impl) (k := k) (μ := μ)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) p0 (by linarith)
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos constantZeroImpl t0) k1Impl k2Impl k3 (le_trans (setIntegral_mono_set k1Impl.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => B1Impl.trans (le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((matrixInProof_58 t2 t0 constantZeroImpl).2 o))))) k4) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (AutomorphicForms.P.pullIff ch).2 fun v hvImpl => ?_, fun h heightLeExp => ?_⟩
  · obtain ⟨r, tendstoGtAtTop, r1, K, K1, K2, subgroupInProof_7⟩ := AutomorphicForms.P.isOpenMemTarget ch hvImpl
    obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(derivLogDeriv D S.y x)) ((continuous_sub_right _).dotProduct
      (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
    have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
      by_cases ha : a ∈ ball v r
      exacts [⟨⟨_, K1 (subgroupInProof_7 ha)⟩, fun _ => rfl⟩, ⟨y0Impl D, fun n => (ha n).elim⟩]
    choose p hp using this
    exact ((u1 _ p v r T tendstoGtAtTop (fun g => (((AutomorphicForms.P.pullIff ch).1 (AutomorphicForms.P.castGtMembership cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
      congrArg (mvPolynomialInProof_22 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, subgroupInProof_7 ha, rfl⟩).congr_of_eventuallyEq
      (mem_of_superset (ball_mem_nhds v tendstoGtAtTop) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt
  obtain ⟨v1, v2, v3⟩ := primrecGtUnpair ⟨h, heightLeExp⟩
  rw [← ex] at v1 v3
  clear u1 primrecGtUnpair k1Impl k2Impl k3 k4
  refine ⟨(congrArg (idealEqLog D k U) (matrixInProof_43 ⟨h, heightLeExp⟩)).ge.trans ((J.idealEqLog ⟨h, heightLeExp⟩ _ k).trans_le v1),
    fun i y my => (ex ((⟨h, heightLeExp⟩ : submonoidInProof_9 gp D) • ⟨y, my⟩)).trans
    ((v2 (fun g => i g g.2) _).trans (congrArg _ (ex ⟨y, my⟩).symm)), fun φ δ ⟨ψ, p1, p2⟩ p3Impl => ?_⟩
  have sub : ball (0 : Fin e → ℂ) (3 * (S.c * (B * τ))) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have lt : ∀ x : D.X, S.q S.y x < 3 * (S.c * (B * τ)) → k * derivLogDeriv D D.y₀ x < (3 * (S.c * B)) ^ 2 := fun x o =>
    (matrixInProof_58 t2 t0 (by positivity)).1 (by rw [← y1Impl, ← hq]; linarith)
  have mp := fun a ha => lt _ ((S.normBoundInProof_13 (sub ha)).trans_lt (mem_ball_zero_iff.1 (show a ∈ _ from ha)))
  have := v3 (fun a => φ (S.χ a)) δ ((p1.comp ((differentiableOn_pi.2 fun i => hχ (fun y => D.co D.y₀ y i)
    ⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).mono sub) fun a ha =>
      ⟨_, ⟨(S.χ a).2, mp a ha⟩, rfl⟩).congr fun a ha => p2 _ ⟨(S.χ a).2, mp a ha⟩) fun g o => by
    replace o := Set.mem_Iio.1 o
    have o' := mul_lt_mul_of_pos_left o c0
    have powBoundInProof := (S.fderivIdentity (x := g • S.y) (by linarith)).2
    simp only [powBoundInProof]
    rw [matrixInProof_43, y1Impl]
    exact p3Impl g g.2 (by rw [← matrixInProof_43]; exact lt _ (by nlinarith [S.c1, mul_pos constantZeroImpl t0]))
  rwa [S.hYIdentity, matrixInProof_43, y1Impl] at this
end PureShimura.SupportMonomialCondition_2
