import P.InvariantKernelsAndNorms.InvariantDistanceBounds.BijInfDist

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.J
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.HeckeWronskians.P
open PureShimura.W (pderivEqTotalDegree existsFderivContDiff Int AlgebraicIndependentIntermediate IsStarProjectionCondition PrimeMatrixCondition TrdegOverCondition_2 BsImpl RankMatrixCondition idealEqLog SecNilIsNilpotentSecData submoduleResidueField subgroupRingAut idealMvPolynomial_8 PolynomialEvalCondition aevalIff_2 matrixInProof_6 DenMatrixCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (subalgebraInProof_14)
open MvPolynomial (eval aeval IsHomogeneous)

theorem submoduleMemSubring {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} {k : ℕ} (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (t a : ℂ) (x : κ → ℂ) : P.eval₂ (eval (t • x)) (t ^ k * a) = t ^ (P.natDegree * k) * P.eval₂ (eval x) a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))
  rw [RelAevalAllRelData.mvPolynomialIdentity_2 (h m), e, Nat.add_sub_cancel_left]
  ring

section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
def idealMvPolynomial_6 : Ideal (subalgebraInProof_14 (0 : Fin N → ℂ)) where
  carrier := {h | ∃ b : Fin m → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, h.1 z = ∑ i, b i z * l i z}
  zero_mem' := ⟨0, fun _ => analyticAt_const, .of_forall fun _ => by simp⟩
  add_mem' := fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', fun i => (p i).add (p' i), (q.and q').mono fun z e =>
    (congrArg₂ (· + ·) e.1 e.2).trans (by simp [add_mul, Finset.sum_add_distrib])⟩
  smul_mem' := fun a _ ⟨b, p, q⟩ => ⟨fun i => a.1 * b i, fun i => AnalyticAt.mul a.2 (p i), q.mono fun z e =>
    (congrArg (a.1 z * ·) e).trans (by simp [Finset.mul_sum, mul_assoc])⟩
theorem idealIdentity_4 {f g : subalgebraInProof_14 (0 : Fin N → ℂ)} (h : ∀ᶠ z in 𝓝 0, f.1 z = g.1 z) :
    Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l) f = Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l) g :=
  Ideal.Quotient.eq.2 ⟨0, fun _ => analyticAt_const, h.mono fun z e => (sub_eq_zero.2 e).trans (by simp)⟩
theorem isUnitIdeal_2 {f : subalgebraInProof_14 (0 : Fin N → ℂ)} (h : f.1 0 ≠ 0) : IsUnit (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l) f) :=
  .of_mul_eq_one (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l) ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ((map_mul _ _ _).symm.trans ((idealIdentity_4 l (g := 1)
    (((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀)).trans (map_one _)))
def toAffinePoint_6 (z : Fin N → ℂ) : subalgebraInProof_14 (0 : Fin N → ℂ) →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (subalgebraInProof_14 0).val
theorem isNilpotentIdeal {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} (p : P.Monic) {u : κ → subalgebraInProof_14 (0 : Fin N → ℂ)} {T : subalgebraInProof_14 (0 : Fin N → ℂ)}
    {s : κ → ℂ} (hu : ∀ i, u i - algebraMap ℂ _ (s i) ∈ idealMvPolynomial_6 l) (t : T.1 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun i => (u i).1 z) (T.1 z) = 0) : IsNilpotent (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l) T) := by
  obtain ⟨r, r1, r2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (p.map (eval s)).ne_zero 0
  rw [Polynomial.C_0, sub_zero] at r1 r2
  have e := idealIdentity_4 l (f := P.eval₂ (aeval u).toRingHom T) (g := 0) (h.mono fun z q => (Polynomial.hom_eval₂ _ _ (toAffinePoint_6 z).toRingHom _).trans
    ((congrArg (P.eval₂ · _) (RingHom.ext (aevalIdentity_41 (toAffinePoint_6 z) u))).trans q))
  have e' := (Polynomial.hom_eval₂ P _ (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l)).toRingHom T).symm.trans (e.trans (map_zero _))
  rw [show (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l)).toRingHom.comp (aeval u).toRingHom = (algebraMap ℂ _).comp (eval s) from
    RingHom.ext fun Q => (aevalIdentity_41 (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l)) u Q).trans ((congrArg (aeval · Q) (funext fun i =>
      Ideal.Quotient.eq.2 (hu i))).trans (aevalIdentity_41 (Algebra.ofId ℂ _) s Q).symm), ← Polynomial.eval₂_map, ← Polynomial.aeval_def, r1,
    map_mul, Polynomial.aeval_X_pow] at e'
  refine ⟨_, (IsUnit.mul_left_eq_zero ?_).1 e'⟩
  refine (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l)) T r).symm ▸ isUnitIdeal_2 l fun q => r2 (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  exact (congrArg (Polynomial.aeval · r) t.symm).trans ((Polynomial.aeval_algHom_apply (toAffinePoint_6 0) T r).trans q)
theorem analyticAtEqSum_2 {F : Fin N → subalgebraInProof_14 (0 : Fin N → ℂ)} {g : Matrix (Fin N) (Fin N) (subalgebraInProof_14 (0 : Fin N → ℂ))}
    (n : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l) (F j))) (h : ∀ j, ∀ᶠ z in 𝓝 0, (F j).1 z = ∑ i, z i * (g j i).1 z)
    (d : ∀ j i, fderiv ℂ (F j).1 0 (Pi.single i 1) = (1 : FlipCondition N ℂ) j i) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin N → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z := by
  let x : Fin N → subalgebraInProof_14 (0 : Fin N → ℂ) := fun j => ⟨fun z => z j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0⟩
  have g0Impl : (toAffinePoint_6 0).mapMatrix g = 1 := Matrix.ext fun j i => by
    rw [← d, (EventuallyEq.fderiv_eq (h j)).trans (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).fun_mul
      (AnalyticAt.differentiableAt (g j i).2).hasFDerivAt).fderiv]
    simp [Pi.single_apply, toAffinePoint_6]
  have u := isUnitIdeal_2 l (f := g.det) (((toAffinePoint_6 0).map_det g).trans_ne (by rw [g0Impl, det_one]; exact one_ne_zero))
  have : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l) (x j)) := fun j => by
    refine (u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 ?_
    rw [← map_mul, show g.det * x j = ∑ i, g.adjugate j i * (g *ᵥ x) i from
      congrFun ((smul_mulVec _ _ _).trans (congrArg _ (one_mulVec x))).symm j |>.trans
        (congrFun ((congrArg (· *ᵥ x) (adjugate_mul g).symm).trans (mulVec_mulVec _ _ _).symm) j), map_sum]
    refine isNilpotent_sum fun i _ => ?_
    rw [map_mul, ← idealIdentity_4 l (f := F i) (g := (g *ᵥ x) i) ((h i).mono fun z e => e.trans
      ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (map_sum (toAffinePoint_6 z) (fun p => g i p * x p) _).symm))]
    exact (Commute.all _ _).isNilpotent_mul_left (n i)
  choose μ hμ using this
  obtain ⟨ν, hν⟩ := Finite.exists_le μ
  exact ⟨ν, fun j => Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mkₐ ℂ (idealMvPolynomial_6 l)) (x j) ν).trans
    (pow_eq_zero_of_le (hν j) (hμ j)))⟩
end

variable {D : Dt} {M w : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (c : MatrixIsOpenConvexIsConnectedData D)
theorem valueNeZero_33 (boundedDegreePolynomial : SubringBaseCondition) {κ : Type} {s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (p : 0 < M) (d : 3 ∣ M) (h : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f s)
    (hy : y ∈ D.X) : s y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, b⟩ := boundedDegreePolynomial D M p d
  obtain ⟨k, wt⟩ : ∃ k, mvPolynomialInProof_2.submoduleInProof_3 D M θ k := b.full
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨P, p1, p2, p3Impl⟩ := h k _ (subringGtPow_2 (subringGt wt i) w)
  refine (p1.map (eval 0)).ne_zero (Polynomial.funext fun a => ?_)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / θ y i ^ w) wt.1
  have := submoduleMemSubring (fun m => (p2 m).1) t (θ y i ^ w) (s y)
  rw [show P.eval₂ (eval (s y)) (θ y i ^ w) = 0 from p3Impl y hy, mul_zero, ht, z, smul_zero,
    div_mul_cancel₀ _ (pow_ne_zero w (show θ y i ≠ 0 from hi))] at this
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact this
theorem analyticAtEqSum (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (boundedDegreePolynomial : SubringBaseCondition) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (he : IsOpenConvexCondition_3) {m : ℕ} {s : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ}
    (p : 0 < M) (d : 3 ∣ M) (finsuppStrictBound : 0 < w) (o : ∀ i, D.OpensDifferentiableAtToMulData (s · i)) (h : ∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f s) (hy : y ∈ D.X)
    {i₀ : Fin m} (n : s y i₀ ≠ 0) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin c.N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
      ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * natDegreeEqQ y c (fun x => s y i₀ * s x i - s y i * s x i₀) z := by
  obtain ⟨r, θ, 𝒯, b⟩ := boundedDegreePolynomial D M p d
  obtain ⟨k, wt⟩ : ∃ k, mvPolynomialInProof_2.submoduleInProof_3 D M θ k := b.full
  obtain ⟨I, hI⟩ := (wz D M _ θ 𝒯 p d b c y hy).2
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := isOpenMemSubringIdentity c hy
  have analyticAtGtPolynomial := fun f (a : D.OpensDifferentiableAtToMulData f) => subringIffValuation c finsuppAntidiagIffDegree hy (differentiableOnSubringIdentity c a)
  have analyticAtInProof : ∀ f, natDegreeEqQ y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (subringIdentityIdentity_11 c hy).2
  obtain ⟨A, hA⟩ : ∃ A, A * (of fun i => jt c (fun x => θ x (I i)) y) = 1 := ⟨_, nonsing_inv_mul _ hI.isUnit⟩
  have submoduleZMod_2 := fun j => subringGt_16 (θ := fun x i => θ x (I i)) (fun i => subringGt wt (I i)) A j
  have subfieldInProof_4 : ∀ j : Fin c.N, (A *ᵥ fun i => θ y (I i)) j.succ = 0 := fun j =>
    (congrFun₂ hA j.succ 0).trans (one_apply_ne j.succ_ne_zero)
  have : ∀ j : Fin c.N, ∃ g : Fin c.N → subalgebraInProof_14 (0 : Fin c.N → ℂ), ∀ᶠ z in 𝓝 0,
      natDegreeEqQ y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z = ∑ i, z i * (g i).1 z := fun j => by
    obtain ⟨a, C, e, q⟩ := (submoduleZMod_2 j.succ).1
    obtain ⟨g, g1, g2⟩ := he _ _ (e + 1) _ oneMemPow powBoundInProof oneBound mulBoundInProof_4 e.succ_pos (submoduleCompletionSubringIdentity c hc ce hy a (C := |C|) fun x m => (q x m).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (logBound_2 x) e.le_succ) (by positivity) (abs_nonneg C)))
    exact ⟨fun i => ⟨g i, subringIffValuation c finsuppAntidiagIffDegree hy (g1 i).1⟩, (oneMemPow.eventually_mem mulBoundInProof_4).mono fun z m => by rw [g2 z m, analyticAtInProof, subfieldInProof_4, zero_add]⟩
  choose g hg using this
  have s0 : ∀ᶠ z in 𝓝 0, natDegreeEqQ y c (s · i₀) z ≠ 0 := (analyticAtGtPolynomial _ (o i₀)).continuousAt.eventually_ne ((analyticAtInProof _).trans_ne n)
  have algebraicIndependentElim := (analyticAtGtPolynomial _ (o i₀)).inv ((analyticAtInProof _).trans_ne n)
  let t : subalgebraInProof_14 (0 : Fin c.N → ℂ) := s y i₀ • ⟨_, algebraicIndependentElim⟩
  refine analyticAtEqSum_2 _ (F := fun j => ⟨_, analyticAtGtPolynomial _ (submoduleZMod_2 j.succ).1.1⟩) (g := of g) (fun j => ?_) hg fun j i => ?_
  · obtain ⟨P, p1, p2, p3Impl⟩ := h k _ (subringGtPow_2 (submoduleZMod_2 j.succ) w)
    have := isNilpotentIdeal (fun i => natDegreeEqQ y c fun x => s y i₀ * s x i - s y i * s x i₀) p1 (u := fun i => t * ⟨_, analyticAtGtPolynomial _ (o i)⟩)
      (T := t ^ k * ⟨_, analyticAtGtPolynomial _ (submoduleZMod_2 j.succ).1.1⟩ ^ w) (s := s y) (fun i => ⟨Pi.single i (natDegreeEqQ y c (s · i₀))⁻¹, fun i' => by
        rcases eq_or_ne i' i with rfl | q
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne q]; exact analyticAt_const, s0.mono fun z q => by
        rw [Finset.sum_eq_single i (fun _ _ q => by rw [Pi.single_eq_of_ne q]; exact zero_mul _) (by simp), Pi.single_eq_same]
        change s y i₀ * (natDegreeEqQ y c (s · i₀) z)⁻¹ * natDegreeEqQ y c (s · i) z - s y i =
          (natDegreeEqQ y c (s · i₀) z)⁻¹ * (s y i₀ * natDegreeEqQ y c (s · i) z - s y i * natDegreeEqQ y c (s · i₀) z)
        field_simp⟩) (mul_eq_zero_of_right _ ((pow_eq_zero_iff finsuppStrictBound.ne').2
          ((analyticAtInProof fun x => (A *ᵥ fun i => θ x (I i)) j.succ).trans (subfieldInProof_4 j))))
      ((oneMemPow.eventually_mem mulBoundInProof_4).mono fun z m => (submoduleMemSubring (fun m => (p2 m).1) (t.1 z)
        (natDegreeEqQ y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z ^ w) (s (c.pt (c.cd y + z)))).trans
        (mul_eq_zero_of_right _ (p3Impl _ (c.bij.1 _ m).1)))
    rw [map_mul, map_pow, map_pow] at this
    exact ((((isUnitIdeal_2 _ (f := t) (mul_ne_zero n (inv_ne_zero ((analyticAtInProof (s · i₀)).trans_ne n)))).pow k).isNilpotent_unit_mul_of_commute_iff
      (.all _ _)).1 this).of_pow
  · refine Eq.trans ?_ ((congrFun₂ hA j.succ i.succ).trans (by simp [one_apply]))
    have natStarIdentityGt := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (analyticAtGtPolynomial _ (b.differentiableAtGtTop (I p)).1).differentiableAt.hasFDerivAt.const_mul (A j.succ p)
    refine (congrArg (fun l : _ →L[ℂ] ℂ => l (Pi.single i 1)) natStarIdentityGt.fderiv).trans ((ContinuousLinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (fun l : _ →L[ℂ] ℂ => A j.succ p * l (Pi.single i 1)) (fderivIdentity_16 c fun x => θ x (I p))

omit c in
theorem supportMemIdeal (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (fr : Lie.MatrixIsHomogeneousCondition) (lv : F.CanonicalHeightsImpl) (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition)
    (matrixInProof_30 : IsCompactIsOpenCondition) (comapIffValuation : IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (subIsSymm : MatrixSubmoduleCondition_2) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (he : IsOpenConvexCondition_3) (boundedDegreePolynomial : SubringBaseCondition) (dg : IsOpenConvexCondition_4) (starIdentity_2 : MatrixConditionSubringCondition_3) : MvPolynomialSpanBoundCondition := fun n => by
  obtain ⟨c₁, -, H⟩ := starIdentity_2 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d finsuppStrictBound fs h k hk y hy g rationalPointAlgebraicNumbersMem => ?_⟩
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (valueNeZero_33 boundedDegreePolynomial p d h hy)
  obtain ⟨μ, hμ⟩ := analyticAtEqSum c hc ce finsuppAntidiagIffDegree boundedDegreePolynomial wz he p d finsuppStrictBound (fun i => (fs i).1.1) h hy n0
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := isOpenMemSubringIdentity c hy
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ oneMemPow powBoundInProof oneBound mulBoundInProof_4 (by positivity) (fun i => by
    have f : D.subringInProof_4 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(subalgebraInProof_6 D).sub_mem ((subalgebraInProof_6 D).smul_mem (fs i).1 _)
      ((subalgebraInProof_6 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := matrixEqFinitePlace ch auImpl cn matrixInProof_30 comapIffValuation subIsSymm p d f
    exact submoduleCompletionSubringIdentity c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (logBound_2 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := zIdentity_22 c hy (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.idealMembership c hc ce fr) g1
  have mG : existsCastSubmatrix y c G ∈ subalgebraInProof_6 D := ⟨pullIffFunProp c g1.1, C, _, hC⟩
  have instLogDetMax := (subringIffValuation c finsuppAntidiagIffDegree hy g1.1).differentiableAt
  have subRightInProof := ((subringIffValuation c finsuppAntidiagIffDegree hy (differentiableOnSubringIdentity c rationalPointAlgebraicNumbersMem)).differentiableAt.fun_mul ((instLogDetMax.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => natDegreeEqQ y c g z * (G z ^ 2)⁻¹) 0 = a at subRightInProof
  have dA : Differentiable ℂ fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := oneBound.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (subringIdentityIdentity_11 c (x := x) (f := 0) m).1)
  have iterateAttributeLe : existsCastSubmatrix y c (fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ subalgebraInProof_6 D :=
    ⟨pullIffFunProp c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => bijAddSubCancelLeftEq c (y := y) (G := fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖existsCastSubmatrix y c (fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize existsCastSubmatrix y c (fun z => natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at iterateAttributeLe hA hC'
  have heightLeExp := mul_mem (_root_.pow_mem mG 2) iterateAttributeLe
  obtain ⟨f1, f2, f3Impl⟩ := H D hn M ((existsFderivContDiff D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d heightLeExp.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (s x) (s y) → ∀ γ ∈ D.subMembership M, arithmeticAction γ x ≠ y → existsCastSubmatrix y c G (arithmeticAction γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) m
    refine continuousLinearMapInProof _ (subringIdentityIdentity_11 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(subringIdentityIdentity_11 c m').2, show s (arithmeticAction γ x) j = _ from (fs j).2 γ i x m, show s (arithmeticAction γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have z1Impl : ∀ γ : D.subMembership M, γ ≠ 1 → existsCastSubmatrix y c G (arithmeticAction γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (vEqAlgebraicIndependent lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, AutomorphicForms.idealInProof D 1 k f x = f x := fun f x m => by
    rw [AutomorphicForms.idealInProof, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from idealIdentityEqOne, castGtEqOne cn m, one_pow, div_one]
  have analyticAtInProof : ∀ f, natDegreeEqQ y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (subringIdentityIdentity_11 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [z1Impl γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← analyticAtInProof A, hA _ mulBoundInProof_4, existsCastSubmatrix, sub_self, map_zero, add_zero, analyticAtInProof]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ MonodromyFramework.ExistsGtDetOneAddMulCommTheory.isUnitGtElim c hc ce v
    have smImpl := fun γ : D.subMembership M => fun f m => ((addBoundIdeal cn addBound_2 lv D).2.2 γ k f (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg γ.2)).1 m
    have fd : ∀ f, D.OpensDifferentiableAtToMulData f → pderivEqTotalDegree D (c.B *ᵥ u) f y = fderiv ℂ (natDegreeEqQ y c f) 0 u := fun f o => by rw [colEqFderiv c o hy, fderivIdentity_16]
    have differentiableOnGtEval := fun f (o : D.OpensDifferentiableAtToMulData f) => (subringIffValuation c finsuppAntidiagIffDegree hy (differentiableOnSubringIdentity c o)).differentiableAt.hasFDerivAt
    refine ((f3Impl y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (smImpl γ _ heightLeExp).1, (((differentiableOnGtEval _ (arithmeticActionMembership_2 c (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg γ.2) mG).1).pow 2).fun_mul (differentiableOnGtEval _ (smImpl γ _ iterateAttributeLe).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (natDegreeEqQ y c (AutomorphicForms.idealInProof D γ k (existsCastSubmatrix y c G ^ 2 * A))) _ 0).fderiv,
        analyticAtInProof, z1Impl γ q]
      simp
    rw [fd _ (smImpl 1 _ heightLeExp).1, fd _ rationalPointAlgebraicNumbersMem, ((instLogDetMax.hasFDerivAt.pow 2).fun_mul subRightInProof |>.congr_of_eventuallyEq
      ((instLogDetMax.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (natDegreeEqQ y c g) _ 0).fderiv,
      ((instLogDetMax.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (natDegreeEqQ y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((oneMemPow.eventually_mem mulBoundInProof_4).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (bijAddSubCancelLeftEq c m) (hA z m))) :
          HasFDerivAt (natDegreeEqQ y c (AutomorphicForms.idealInProof D (1 : D.subMembership M) k (existsCastSubmatrix y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]⟩]

end PureShimura.InvariantKernel.J
