import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AckGt
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.DeepTermsTail
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.TransitionMap2
import P.PureShimuraBounds.CanonicalModels.EvalRenameContinuousOnPi
import P.SiegelModularVarieties.NoetherianClosedSets.EquivAdjoinUnderNeBotOfAlgebraicMem
import P.PureShimuraBounds.CanonicalModels.EvalNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.BiUnionNeUnivOfTopNotMemFinsetSumTheory
open PureShimura PureShimura.Dt MvPolynomial Matrix PureShimura.W.LtPowSelfAddOneLeExpTheory PureShimura.AlgebraicCoordinates.A PureShimura.AlgebraicCoordinates.K PureShimura.InvariantKernel.SubringMvPolynomialCarrier PureShimura.AutomorphicForms.P Filter Topology
open W (Int AlgebraicIndependentIntermediate existsFderivContDiff)
open InvariantKernel.U (algebraMapIdentity_47 coneIdentity_57)
theorem hilImpl : EvalMvPolynomialCondition_2 := by
  intro e Δ A κ _ Y z V vanishingIdealEqIdeal hd ⟨M, ind⟩ x hx j P hP v
  classical
  have : IsDomain (subringPadicAlgCl Y 1 z) := isDomainInProof vanishingIdealEqIdeal (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨a, nn⟩ := K.matrixInProof_2.isOfFinOrderLeSpan (Y := Y) (z := z) hd
  refine evalIff_20.1 ((evalIff_11 hP).2 v) x (by_contra fun n => ?_)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (nn.ringHomBound (inlGtInr a x ∘ some)).toFinset.image fun v => LinearMap.ker (dotProductBilin ℂ ℂ (v - x))) fun m => by
      obtain ⟨v, v1, v2⟩ := Finset.mem_image.1 m
      exact n (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => v2.ge (Submodule.mem_top (x := w))) ▸ ((Set.Finite.mem_toFinset _).1 v1).1))
  obtain ⟨-, n, n1, H, finsuppAntidiagIffDegree, natDegreeBound⟩ := aevalEquivEqMinpoly hd _ ((aEqZero_3 (Y := Y) (u := z) (g := L fun p => M p.1 p.2) (isHomogeneousInProof_11 _)).2 (by
    simp only [evalIdentity_88]; exact ind)) 1 (L (opMvPolynomial a b)) (fun o => by rw [oneIdentity_77]; exact isHomogeneousInProof_11 _ o) nn
  have hH := aevalIsHomogeneous (opMvPolynomial a b) (show H.IsHomogeneous n by simpa only [oneIdentity_77, mul_one, IsHomogeneous] using finsuppAntidiagIffDegree.hom)
  obtain ⟨w, w1Impl, w2Impl⟩ := up (L (opMvPolynomial a b)) (fun T t s => nn T t fun j => s (some j)) (inlGtInr (opMvPolynomial a b) x) fun F hF => by
    obtain ⟨G, rfl⟩ := (natDegreeBound F).1 hF
    rw [map_mul, ← evalIdentity_66, hx n n1 _ hH ((evalIff_11 hH).1 ((natDegreeBound H).2 dvd_rfl)), zero_mul]
  simp only [evalIdentity_88] at w2Impl
  refine hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
    ⟨w1Impl, funext fun j => w2Impl (some j)⟩))) (show (w - x) ⬝ᵥ b = 0 from ?_))
  rw [dotProduct_comm, dotProduct_sub]
  exact sub_eq_zero.2 (w2Impl none)

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {z : A → κ → ℂ} {f : A → ℂ}
theorem valuationSubringDistinct_2 {u : A → Option κ → ℂ} [IsDomain (subringPadicAlgCl Y (valuationSubringInProof_3 k) u)] (all : ∀ T, submoduleResidueField T → (∀ i, polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (rename some R) ≠ 0 → ∃ x ∈ addSubgroupLam Y (valuationSubringInProof_3 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ ZcImpl Y (valuationSubringInProof_3 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (rename some Q) ≠ 0 ∧
        polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (X none) * polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (rename some Q) = polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u := ⟨_, rfl⟩
  have injectiveIdentity : Function.Surjective Φ.toRingHom := hΦ ▸ surjectiveInProof_7
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ addSubgroupLam Y (valuationSubringInProof_3 k) u, eval x P = 0 := fun P => hΦ ▸ evalIff_5
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (subringPadicAlgCl Y (valuationSubringInProof_3 k) u) := ⟨isIntegralInProof_19 _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (subringPadicAlgCl Y (valuationSubringInProof_3 k) u) := .of_surjective Φ injectiveIdentity
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (subringPadicAlgCl Y (valuationSubringInProof_3 k) u)
  haveI : Module.Finite S (subringPadicAlgCl Y (valuationSubringInProof_3 k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, tendstoGtAtTop, H⟩ := algebraMapIdentity_47 S (subringPadicAlgCl Y (valuationSubringInProof_3 k) u)
  obtain ⟨x, x1, x2Impl, submoduleEqM⟩ := pt R (by rw [← hΦ]; exact fun z => tendstoGtAtTop (Subtype.ext z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : subringPadicAlgCl Y (valuationSubringInProof_3 k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective injectiveIdentity
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne x2Impl) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have e3Impl : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := submoduleEqM (fun o => ψ' (Φ (X o))) (fun P z => by rw [← e3Impl, (pi P).2 z, map_zero])
      (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (injectiveIdentity.forall.2 fun P => (e3Impl P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩
theorem isHomogeneousEqEval {u : A → Option κ → ℂ} [IsDomain (subringPadicAlgCl Y (valuationSubringInProof_3 k) u)] (all : ∀ T, submoduleResidueField T → (∀ i, polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, polynomialMvPolynomial_6 Y (valuationSubringInProof_3 k) u (rename some R) ≠ 0 → ∃ x ∈ addSubgroupLam Y (valuationSubringInProof_3 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ ZcImpl Y (valuationSubringInProof_3 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := valuationSubringDistinct_2 all pt
  have finrankIdentity_2 := coneIdentity_57 (Y := Y) (w := valuationSubringInProof_3 k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, logHeightFinrank_5, map_sub, map_mul, sub_eq_zero, finrankIdentity_2, finrankIdentity_2] at e
  rw [Ne, logHeightFinrank_5, finrankIdentity_2] at q0
  obtain ⟨i, -, y, hy⟩ := coneNeZero Y 1 (u · ∘ some) Q q0
  rw [coneEqEval] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, aevalEqPolynomial_4 Y (valuationSubringInProof_3 k) u (j := k) (isWeightedHomogeneous_X ℂ (valuationSubringInProof_3 k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, coneEqEval, coneEqEval] at this
omit [Fintype κ] in
theorem renameDistinct_2 {σ 𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial σ ℂ →ₐ[ℂ] 𝔄) (injectiveIdentity : Function.Surjective Φ) (ι : κ → σ)
    (al : ∀ T, submoduleResidueField T → (∀ i, Φ (X (ι i)) ∈ T) → ∀ x, x ∈ T) {χ} (c : Φ χ ≠ 0) : ∃ h q, Φ (rename ι h) ≠ 0 ∧ Φ (rename ι h - χ * q) = 0 := by
  obtain ⟨⟨_, h, rfl⟩, h0, q, hq⟩ := (isIntegralInProof_19 _ al (Φ.comp (rename ι)).range (fun i => ⟨⟨_, X i, rfl⟩, congrArg Φ (rename_X _ i)⟩)
    (Φ χ)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero c)
  obtain ⟨q, rfl⟩ := injectiveIdentity q
  exact ⟨h, q, fun e => h0 (Subtype.ext e), by rw [map_sub, map_mul]; exact sub_eq_zero.2 hq⟩
theorem univInProof_23 {τ : Type} [Fintype τ] {M : Matrix τ κ ℂ} (h : Int Y Set.univ k f fun y => M *ᵥ z y) : Int Y Set.univ k f z := by
  obtain ⟨P, p1, p2, p3Impl⟩ := h
  refine ⟨P.map (aeval (L fun p => M p.1 p.2)).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map]
    exact aevalIsHomogeneous _ (p2 m).1
  · rw [Polynomial.eval₂_map]
    exact (congrArg (P.eval₂ · _) (RingHom.ext (evalIdentity_66 _ _))).trans (p3Impl y m)
theorem normBoundInProof_87 (h : Int Y Set.univ k f z) (n : ∀ y ∈ Y, z y ≠ 0) : ∃ C : ℝ, ∀ y ∈ Y, ‖f y‖ ≤ C * ‖z y‖ ^ k := by
  obtain ⟨P, p1, p2, p3Impl⟩ := h
  obtain ⟨C, c⟩ := AlgebraicCoordinates.V.isBoundedAtImInftyGtModularForm P p1 0
  obtain ⟨ε, e0, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 c
  refine ⟨C / ε ^ k, fun y m => ?_⟩
  have z0 := norm_pos_iff.2 (n y m)
  have l : ‖((ε / ‖z y‖ : ℝ) : ℂ)‖ = ε / ‖z y‖ := Complex.norm_of_nonneg (div_pos e0 z0).le
  have := c (x := ((ε / ‖z y‖ : ℝ) : ℂ) • z y) (by rw [mem_closedBall_zero_iff, norm_smul, l, div_mul_cancel₀ _ z0.ne']) _
    ((W.MonicScaleRootsIffCoeffScaleRootsTheory.evalEqNatDegree (RingHom.id ℂ) (fun m => (p2 m).1) _ (f y) (z y)).trans (mul_eq_zero_of_right _ (p3Impl y m)))
  rwa [norm_mul, norm_pow, l, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos z0 k), ← le_div_iff₀' (pow_pos e0 k),
    ← div_mul_eq_mul_div] at this
omit [Fintype κ] in
theorem bMemO {n : ℕ} {p : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (p i).IsHomogeneous ((n - i) * k))
    (e : ∀ y ∈ Y, f y ^ n + ∑ i, eval (z y) (p i) * f y ^ (i : ℕ) = 0) : Int Y Set.univ k f z := by
  refine FixedLocusForms.ModCastBetaReduceTheory.hint (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt p)) fun y m l _ => ?_
  rw [← mul_zero ((l ^ k) ^ n), ← e y m, mul_add, Finset.mul_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [mvPolynomialIdentity_11 (h i), mul_comm _ k, pow_mul, ← pow_sub_mul_pow (l ^ k) i.2.le]
  ring
end

variable {D : Dt} {M w r j d δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ}
variable (D M w z) in
structure SubmoduleSystemMatrixCondition : Prop where
  m0 : 0 < M
  maxLeMaxRightMap : 3 ∣ M
  finsuppStrictBound : 0 < w
  isHomogeneousIdentity : ∀ i, D.subringInProof_4 M w (z · i)
  ne : ∀ y ∈ D.X, z y ≠ 0
  valuationLePow : ∀ k f, D.subringInProof_4 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (z x) (z x') → ∃ γ ∈ D.subMembership M, x' = arithmeticAction γ x
theorem SubmoduleSystemMatrixCondition.ev (S : SubmoduleSystemMatrixCondition D M w z) {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous j) : D.subringInProof_4 M (w * j) fun y => eval (z y) P := by
  exact subringGtEval (wt := 1) (by simpa using S.isHomogeneousIdentity) h
theorem SubmoduleSystemMatrixCondition.subIsSymm (S : SubmoduleSystemMatrixCondition D M w z) (hf : D.subringInProof_4 M (w * j) f) : AlgebraicCoordinates.K.IsSymmSubCondition M w z (valuationSubringInProof_3 j) (fun y o => o.elim (f y) (z y)) some := by
  exact ⟨fun o => by cases o; exacts [hf, by simpa using S.isHomogeneousIdentity _], fun _ => rfl, fun _ _ => rfl⟩
variable (c : subalgebraInProof_5 D β cd)
include c
theorem cardLeM {a b : MatrixMvPolynomialCondition D.n ℝ → ℝ} (ha : ContinuousOn a D.X) (hb : ContinuousOn b D.X) (hg : D.OpensDifferentiableAtToMulData g) (g0Impl : ∃ y ∈ D.X, g y ≠ 0)
    (h : ∀ y ∈ D.X, g y ≠ 0 → a y ≤ b y) : ∀ y ∈ D.X, a y ≤ b y := by
  intro y m
  obtain ⟨x, x1, x2Impl⟩ := g0Impl
  have o := c.op.mem_nhds (c.inv y m).1
  have t : ∀ a : MatrixMvPolynomialCondition D.n ℝ → ℝ, ContinuousOn a D.X → Tendsto (fun v => a (AlgebraicCoordinates.mvPolynomialEqAeval D β v)) (𝓝 (cd y)) (𝓝 (a y)) := fun a ha =>
    ((ha.comp c.cp fun v q => (c.mem v q).1).continuousAt o).tendsto.mono_right (congrArg (fun x => 𝓝 (a x)) (c.inv y m).2).le
  refine le_of_tendsto_of_tendsto_of_frequently (t a ha) (t b hb) fun n => x2Impl ?_
  rw [← (c.inv x x1).2]
  refine (c.analyticAtGtPolynomial hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.comapIffValuation.isPreconnected (c.inv y m).1 ?_ (c.inv x x1).1
  filter_upwards [n, o] with v a q
  exact by_contra fun e => a (h _ (c.mem v q).1 e)
theorem SubmoduleSystemMatrixCondition.vEqZero (S : SubmoduleSystemMatrixCondition D M w z) (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (relIndexNeZero : FixedLocusForms.DifferentiableContinuousCondition) {R 𝒟 : MvPolynomial (Fin r) ℂ} (hR : R.IsHomogeneous (δ + d))
    (hMinpolyIdentity_4 : 𝒟.IsHomogeneous δ) (d0 : ∃ y ∈ D.X, eval (z y) 𝒟 ≠ 0)
    (h : Int {y ∈ D.X | eval (z y) 𝒟 ≠ 0} Set.univ d (fun y => eval (z y) R / eval (z y) 𝒟) z) :
    ∃ φ, D.subringInProof_4 M (w * d) φ ∧ ∀ y ∈ D.X, eval (z y) R = φ y * eval (z y) 𝒟 := by
  obtain ⟨C, hC⟩ := normBoundInProof_87 h fun y m => S.ne y m.1
  have a := S.ev hR
  have b := S.ev hMinpolyIdentity_4
  have zeroLocusGt : ContinuousOn (fun y => C * ‖z y‖ ^ d) D.X :=
    continuousOn_const.mul ((continuousOn_pi.2 fun i => c.mvPolynomialEqSubtype (S.isHomogeneousIdentity i).1.1).norm.pow d)
  obtain ⟨q, q1Impl, q2Impl⟩ := relIndexNeZero _ _ _ _ c.op c.comapIffValuation.isPreconnected (c.differentiableAtGtTop.1 a.1.1) (c.differentiableAtGtTop.1 b.1.1)
    (d0.elim fun y m => ⟨_, (c.inv y m.1).1, by rw [(c.inv y m.1).2]; exact m.2⟩) fun v m => ⟨_, by
      filter_upwards [((zeroLocusGt.comp c.cp fun v q => (c.mem v q).1).continuousAt (c.op.mem_nhds m)).eventually_lt continuousAt_const
        (lt_add_one _), c.op.mem_nhds m] with x l o
      exact (cardLeM c (c.mvPolynomialEqSubtype a.1.1).norm (zeroLocusGt.mul (c.mvPolynomialEqSubtype b.1.1).norm) b.1.1 d0 (fun y m n => (div_le_iff₀ (norm_pos_iff.2 n)).1
        ((norm_div _ _).ge.trans (hC y ⟨m, n⟩))) _ (c.mem x o).1).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))⟩
  have e : ∀ y ∈ D.X, eval (z y) R = q (cd y) * eval (z y) 𝒟 := fun y m => by simpa only [(c.inv y m).2] using q2Impl _ (c.inv y m).1
  have ho : D.OpensDifferentiableAtToMulData fun y => q (cd y) := c.differentiableAtGtTop.2 (q1Impl.congr fun v m => by rw [(c.mem v m).2])
  have minpolyIdentity : (fun y => q (cd y)) ∈ D.castGtDet := by
    choose K k hk using fun i => (S.isHomogeneousIdentity i).1.2
    refine ⟨ho, |C| * (∑ i, |K i|) ^ d, (∑ i, k i) * d, fun y m => (cardLeM c (c.mvPolynomialEqSubtype ho).norm zeroLocusGt b.1.1 d0 (fun y m n => by
      simpa only [e y m, mul_div_cancel_right₀ _ n] using hC y ⟨m, n⟩) y m).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hk i y m).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))) d) (by positivity) (abs_nonneg _)
  refine ⟨_, ⟨minpolyIdentity, fun γ m y x => ?_⟩, e⟩
  have auImpl := InvariantKernel.FiniteDimensionalCardInjAckData.subgroupEquiv_2 ((FixedLocusForms.ModCastBetaReduceTheory.maxIdentity S.m0 S.maxLeMaxRightMap).1 m)
  refine (div_eq_iff (pow_ne_zero _ (valuationSubringValuation cn auImpl x).1)).1 (sub_eq_zero.1 ((c.vanishingIdealEqIdeal_2 ((subalgebraInProof_6 D).sub_mem (((subringInProof_501 D).2.2 γ (w * d) _ auImpl).1 minpolyIdentity) minpolyIdentity).1
    b.1.1 fun y x => ?_).resolve_right (fun n => d0.elim fun y m => m.2 (n y m.1)) y x)) |>.trans (mul_comm _ _)
  have j0Impl := (valuationSubringValuation cn auImpl x).1
  have e1 := e _ (arithmeticActionMembership auImpl x)
  rw [show eval _ R = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ _ * eval _ R from a.2 γ m y x, show eval _ 𝒟 = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ _ * eval _ 𝒟 from
    b.2 γ m y x, e y x, mul_add, pow_add, mul_assoc, mul_left_comm (q _)] at e1
  simp only [Pi.sub_apply, AutomorphicForms.idealInProof]
  field_simp
  linear_combination -(mul_left_cancel₀ (pow_ne_zero _ j0Impl) e1)
omit c in
theorem analyticAtMatrix_2 {r' k : ℕ} {u : _ → Option (Fin r) → ℂ} {θ : _ → Fin r' → ℂ} (subIsSymm : AlgebraicCoordinates.K.IsSymmSubCondition M w z (valuationSubringInProof_3 j) u some) (finsuppStrictBound : 0 < w)
    (it : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f z) (subringInProof_505 : ∀ i, D.subringInProof_4 M k (θ · i)) (T) (t : submoduleResidueField T)
    (s : ∀ i, polynomialMvPolynomial_6 D.X (Sum.elim (fun o => w * valuationSubringInProof_3 j o) fun _ => k) (fun y => Sum.elim (u y) (θ y)) (X (.inl (some i))) ∈ T) (x) : x ∈ T := by
  have cardSubmodule := isWeightedHomogeneous_X ℂ (Sum.elim (fun o : Option (Fin r) => w * valuationSubringInProof_3 j o) fun _ : Fin r' => k)
  have x1 := fun i => cardSubmodule (.inl (some i))
  simp only [Sum.elim_inl, subIsSymm.one, mul_one] at x1
  refine gen T (fun o => ?_) x
  cases o with
  | inl o =>
    refine tMembership_2 (a := w) (k := valuationSubringInProof_3 j o) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := cardSubmodule (.inl o)
      rwa [Sum.elim_inl] at this
    · simp only [eval_X, Sum.elim_inl, subIsSymm.eq]
      exact it _ _ (subIsSymm.isHomogeneousIdentity o)
  | inr i =>
    refine subringIdentity_3 t finsuppStrictBound ?_
    rw [← map_pow (polynomialMvPolynomial_6 D.X _ _)]
    refine tMembership_2 (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := (cardSubmodule (.inr i)).pow w
      rwa [Sum.elim_inr, smul_eq_mul] at this
    · simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, subIsSymm.eq]
      exact it _ _ (subringGtPow (subringInProof_505 i) w)
theorem SubmoduleSystemMatrixCondition.existsMvPolynomialAeval (S : SubmoduleSystemMatrixCondition D M w z) (boundedDegreePolynomial : SubringBaseCondition) (it : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (subIsSymm : AlgebraicCoordinates.K.IsSymmSubCondition M w z (valuationSubringInProof_3 j) u some) : ∃ h i, (∃ x ∈ addSubgroupLam D.X (valuationSubringInProof_3 j) u, eval (x ∘ some) h ≠ 0) ∧ ∀ x ∈ ZcImpl D.X (valuationSubringInProof_3 j) u,
      eval (x ∘ some) h ≠ 0 → x ∈ addSubgroupLam D.X (valuationSubringInProof_3 j) u ∧ x (some i) ≠ 0 := by
  obtain ⟨r', θ, 𝒯, b⟩ := boundedDegreePolynomial D M S.m0 S.maxLeMaxRightMap
  obtain ⟨k, mvPolynomialInProof, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero mvPolynomialInProof.ne'
  have subringInProof_505 : ∀ i, D.subringInProof_4 M (k + 1) (θ · i) := fun i => by simpa using (hk 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  have := c.mvPolynomialEqAdjoin (k := 1) (wt := Sum.elim (fun o => w * valuationSubringInProof_3 j o) fun _ => k + 1) (u := fun y => Sum.elim (u y) (θ y)) fun o => by
    rw [one_mul]
    cases o
    exacts [subIsSymm.isHomogeneousIdentity _, subringInProof_505 _]
  have al := analyticAtMatrix_2 subIsSymm S.finsuppStrictBound it subringInProof_505
  obtain ⟨T, t1, t2⟩ := b.model.aevalIdentity_3 _ mvPolynomialEqSum
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (b.model.ne _ mvPolynomialEqSum)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 (S.ne _ mvPolynomialEqSum)
  obtain ⟨h, q, h0, hq⟩ := renameDistinct_2 (polynomialMvPolynomial_6 D.X (Sum.elim (fun o => w * valuationSubringInProof_3 j o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) surjectiveInProof_7
    (fun i => .inl (some i)) al (χ := X (.inl (some i₁)) * (X (.inr i₀) * ∏ i ∈ T, X (.inr i))) fun e => by
      have := evalIff_5.1 e _ ⟨_, mvPolynomialEqSum, 1, rfl⟩
      simp only [map_mul, map_prod, eval_X, one_pow, one_mul, Sum.elim_inl, Sum.elim_inr, subIsSymm.eq] at this
      exact mul_ne_zero hi₁ (mul_ne_zero hi₀ t2) this
  rw [evalIff_5] at hq
  refine ⟨h, i₁, by_contra fun n => h0 (evalIff_5.2 ?_), fun x a e => ?_⟩
  · rintro _ ⟨y, m, l, rfl⟩
    rw [eval_rename]
    refine by_contra fun e => n ⟨_, ⟨y, m, l ^ w, rfl⟩, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, pow_mul l w] at e ⊢
    exact e
  have := up (Y := D.X) (w := Sum.elim (fun o => w * valuationSubringInProof_3 j o) fun _ : Fin r' => k + 1) (u := fun y => Sum.elim (u y) (θ y))
    fun o : Option (Fin r) => (X (Sum.inl o) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ)
  obtain ⟨v, v1, v2⟩ := this (fun T t s => al T t fun i => s (some i)) x fun F hF => a F (by
    rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l S.finsuppStrictBound
    have := evalIff_5.1 hF _ ⟨y, hy, l, rfl⟩
    rw [evalIdentity_19] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this)
  simp only [eval_X] at v2
  obtain rfl : v ∘ .inl = x := funext v2
  have e2 := v1 _ hq
  rw [map_sub, sub_eq_zero, eval_rename, show (v ∘ fun i => Sum.inl (some i)) = (v ∘ .inl) ∘ some from rfl] at e2
  have e3Impl := e2.symm.trans_ne e
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at e3Impl
  exact ⟨subringIdentityDistinct subIsSymm b.model (fun j f a => (hk j f).1 a) v1 e3Impl.1.1 (Function.ne_iff.2 ⟨i₀, e3Impl.1.2.1⟩) ⟨T, t1, e3Impl.1.2.2⟩, e3Impl.1.1⟩
theorem SubmoduleSystemMatrixCondition.isHomogeneousEqEval_11 (S : SubmoduleSystemMatrixCondition D M w z) (boundedDegreePolynomial : SubringBaseCondition) (it : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (subIsSymm : AlgebraicCoordinates.K.IsSymmSubCondition M w z (valuationSubringInProof_3 j) u some) : ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧
      (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧ ∀ y ∈ D.X, u y none * eval (z y) Q = eval (z y) P := by
  simp only [show ∀ y, z y = u y ∘ some from fun y => funext fun i => (subIsSymm.eq y i).symm]
  obtain ⟨h, i₁, ⟨x, x1, x2Impl⟩, hh⟩ := S.existsMvPolynomialAeval c boundedDegreePolynomial it subIsSymm
  have := c.mvPolynomialEqAdjoin subIsSymm.isHomogeneousIdentity
  refine isHomogeneousEqEval (fun T t s => gen T fun o => tMembership_2 (a := 1) (k := valuationSubringInProof_3 j o) (g := fun i => X (some i))
    (fun i => isWeightedHomogeneous_X ℂ (valuationSubringInProof_3 j) (some i)) (by rw [one_mul]; exact isWeightedHomogeneous_X ℂ (valuationSubringInProof_3 j) o)
    (by simpa only [eval_X, subIsSymm.eq] using it _ _ (subIsSymm.isHomogeneousIdentity o)) t s) fun R tendstoGtAtTop => ?_
  obtain ⟨_, ⟨y, m, l, rfl⟩, e1⟩ : ∃ x ∈ addSubgroupLam D.X (valuationSubringInProof_3 j) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! n
    rw [← evalIff_5, map_mul] at n
    exact mul_ne_zero tendstoGtAtTop (fun e => x2Impl (by rw [← eval_rename]; exact evalIff_5.1 e x x1)) n
  rw [map_mul, mul_ne_zero_iff] at e1
  refine ⟨_, ⟨y, m, l, rfl⟩, e1.1, fun x' a e => ?_⟩
  obtain ⟨⟨y', m', l', rfl⟩, n1⟩ := hh x' a (by rw [e, ← eval_rename]; exact e1.2)
  have e5 := congrFun e
  simp only [Function.comp, subIsSymm.one, subIsSymm.eq, pow_one] at e5 n1
  have n2Impl := mul_ne_zero_iff.1 ((e5 i₁).symm.trans_ne n1)
  have toNNRealSubmodule := left_ne_zero_of_mul n1
  obtain ⟨γ, a1, rfl⟩ := S.sep y m y' m' ⟨l / l', div_ne_zero n2Impl.1 toNNRealSubmodule,
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e5, mul_div_cancel_left₀ _ toNNRealSubmodule]⟩
  have e6 := e5 i₁
  rw [show z _ i₁ = _ * z y i₁ from (S.isHomogeneousIdentity i₁).2 γ a1 y m, ← mul_assoc, mul_left_inj' n2Impl.2] at e6
  exact funext fun o => by rw [show u _ o = _ * u y o from (subIsSymm.isHomogeneousIdentity o).2 γ a1 y m, ← e6, mul_pow, pow_mul, mul_assoc]
theorem SubmoduleSystemMatrixCondition.aevalDistinct_2 (S : SubmoduleSystemMatrixCondition D M w z) (boundedDegreePolynomial : SubringBaseCondition) (it : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f z) (hf : D.subringInProof_4 M (w * j) f) :
    ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y * eval (z y) Q = eval (z y) P := by
  simpa only [Option.elim_none] using S.isHomogeneousEqEval_11 c boundedDegreePolynomial it (S.subIsSymm hf)

end PureShimuraBounds.CanonicalModels.BiUnionNeUnivOfTopNotMemFinsetSumTheory
