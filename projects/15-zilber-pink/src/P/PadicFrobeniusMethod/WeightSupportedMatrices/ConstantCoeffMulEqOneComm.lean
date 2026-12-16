import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MatrixPowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.M
open MvPowerSeries PureShimura.PadicFrobenius PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.L Matrix Ideal.Quotient Topology
open Filter hiding mk map_map

theorem isUnitMulLeftCancelEq_2 {R B : Type} [CommRing R] [CommRing B] {f f' : R →+* B} (u : Rˣ) (h : f u = f' u) : f u⁻¹.1 = f' u⁻¹.1 :=
  (u.isUnit.map f).mul_left_cancel (by rw [← map_mul, h, ← map_mul, u.mul_inv, map_one, map_one])
open Polynomial in
theorem valueEqZero_836 {O R : Type} [CommRing O] [IsDomain O] [CharZero O] [CommRing R] [IsDomain R] {o : O →+* R} (i : ∀ a, o a = 0 → a = 0)
    {a : O} (h : IsIntegral ℤ a) (d : Derivation ℤ R R) : d (o a) = 0 := by
  have e : ∀ P : ℤ[X], aeval (o a) P = o (aeval a P) := aeval_algHom_apply o.toIntAlgHom a
  have := d.map_aeval (minpoly ℤ a) (o a)
  rw [e, e, minpoly.aeval, map_zero, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => (degree_derivative_lt (minpoly.ne_zero h)).not_ge
    (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (mt derivative_eq_zero.1 (minpoly.natDegree_pos h).ne') (i _ z))

variable {D : Dt} {addSubgroupLam : D.BaseBaseIsAlgebraicYData} {s : submoduleInProof_7} {K : IntermediateField ℚ ℂ} {N : ℕ} {g : matrixInProof_3.DomIsDomainIsUnitSubringData addSubgroupLam s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ : g.R →+* SubmoduleSystemMatrixCondition σ} {Y G : FlipCondition s.s.N (SubmoduleSystemMatrixCondition σ)} {W : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition σ)} {x : g.R →+* ℂ} {η : SubmoduleSystemMatrixCondition σ →+* SubmoduleSystemMatrixCondition τ} {Λ : ChevalleyGroups.LtImpl s.l}
section
variable {B B' : Type} [CommRing B] [CommRing B'] (j : ℂ →+* B) {q q' Y : FlipCondition s.s.N B} {Z W : MatrixMvPolynomialCondition s.s.N B}
theorem toFunMapOne_6 (a : SubmoduleCondition s.H s.μ Λ Z) (f : B →+* B') : SubmoduleCondition s.H s.μ Λ (f ∘ Z) := fun i e => a i fun z => e ((congrArg f z).trans (map_zero f))
theorem negNeZeroPowIdentity (a : SubmoduleCondition s.H s.μ Λ Z) : SubmoduleCondition s.H s.μ ⊤ (-Z) := fun i e => ⟨(a i (neg_ne_zero.1 e)).1, trivial⟩
theorem oneApplyNeAckMembership : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (1 : FlipCondition s.s.N B) := fun _ _ l => one_apply_ne fun e => l.ne (e ▸ rfl)
theorem conjIdentity_5 (a : MvPolynomialIsHomogeneousCondition s.H.L q) (e : q * q' = 1) (Z : MatrixMvPolynomialCondition s.s.N B) : ex s.H (q *ᵥ Z) = q * ex s.H Z * q' := by
  simp only [ex, a.singleIdentity_3 e, mul_add, add_mul, mul_one, e, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc q' q, mul_eq_one_comm.1 e, one_mul]
include j
theorem zEqZero_11 (a : DerivationSubmoduleDiagonalCondition s.H ⊤ q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) (l : SubmoduleCondition s.H s.μ ⊤ Z) (h : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (q * ex s.H Z)) : Z = 0 :=
  ((valuationLtOne j).factorialBound a ((valuationLtOne j).isUnitInProof_14 a f)).unique ⟨l, h⟩ ⟨fun _ e => (e rfl).elim, by simpa [ex, valueEqZero] using f⟩
theorem mapDomainEqDegree (a : DerivationSubmoduleDiagonalCondition s.H ⊤ q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) (l : SubmoduleCondition s.H s.μ Λ Z) (l' : SubmoduleCondition s.H s.μ ⊤ W) (h : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * ex s.H W))
    (h' : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * q * ex s.H W)) : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * ex s.H (q⁻¹ *ᵥ Z)) := by
  have e := nonsing_inv_mul _ (analyticAtGtDet a)
  rw [conjIdentity_5 (isAlgebraicValuation a).1.2 e, ← mul_assoc]
  refine mulEqSubmodule (aIdentityAddMem h' (analyticAtGtDet (addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff ((valuationLtOne j).submoduleIsUnitIffIsUnitDet (negNeZeroPowIdentity l)) a) ((valuationLtOne j).submoduleIsUnitIffIsUnitDet l'))).isRegular ?_) f
  simp only [mul_assoc]
  rwa [← mul_assoc (ex s.H Z), mul_eq_one_comm.1 ((valuationLtOne j).unfoldExpNegEq l), one_mul, ← mul_assoc _ q, e, one_mul]
theorem f3Impl {c : FlipCondition s.s.N ℂ} (h : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * c.map j * ex s.H W)) (f : B →+* B') {j' : ℂ →+* B'}
    (e : ∀ c, f (j c) = j' c) : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-(f ∘ Z)) * c.map j' * ex s.H (f ∘ W)) := by
  have := kerRange h f
  rwa [Matrix.map_mul, Matrix.map_mul, (valuationLtOne (s := s) j).expIdentity_6, (valuationLtOne (s := s) j).expIdentity_6, map_map, show f ∘ j = j' from funext e,
    show f ∘ (-Z) = -(f ∘ Z) from funext fun _ => map_neg f _] at this
end
omit [Fintype σ] in
theorem isUnitInProof_112 (h : IsUnit (G.map constantCoeff)) : IsUnit G := (isUnit_iff_isUnit_det _).2
  (isUnit_iff_constantCoeff.2 (RingHom.map_det constantCoeff G ▸ (isUnit_iff_isUnit_det _).1 h))
omit [Fintype σ] in
theorem oneLeValuation (a : DerivationSubmoduleDiagonalCondition s.H ⊤ G) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (G.map constantCoeff)) :
    ∃ W, (SubmoduleCondition s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (G * ex s.H W) := by
  obtain ⟨W, ⟨l, h⟩, -⟩ := (valuationLtOne C).factorialBound a (isUnitInProof_112 (by rw [sumIdentity_24]; exact (valuationLtOne (.id ℂ)).isUnitInProof_14 (aevalIdentity_7 a _) f))
  refine ⟨W, ⟨l, congrFun (zEqZero_11 (Z := constantCoeff ∘ W) (.id ℂ) (aevalIdentity_7 a _) f (toFunMapOne_6 l _) ?_)⟩, h⟩
  rw [← (valuationLtOne (s := s) C).expIdentity_6, ← Matrix.map_mul]; exact kerRange h _
omit [Fintype σ] in
theorem matrixSumIdentityEq_2 (δ : Derivation ℂ (SubmoduleSystemMatrixCondition σ) (SubmoduleSystemMatrixCondition σ)) (v : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition σ)) : (ad s.H.L _ v).map δ = ad s.H.L _ (δ ∘ v) :=
  Matrix.ext fun i j => by simp [sumIdentity_18, mul_comm]
theorem isUnitIsUnitOne (y : Y.map constantCoeff = 1) (e : submoduleMvPowerSeries g (evalEqCons σ) ψ Y) : DerivationSubmoduleDiagonalCondition s.H ⊤ Y := by
  refine ⟨⟨isUnitInProof_112 (y ▸ isUnit_one), LinearMap.congr_fun ((Pi.basisFun (SubmoduleSystemMatrixCondition σ) _).ext (f₁ := .mulLeft _ Y ∘ₗ matrixInProof_14 s.H.L _)
    (f₂ := .mulRight _ Y ∘ₗ matrixInProof_14 s.H.L _ ∘ₗ Y.mulVecLin) fun i => ?_)⟩, fun _ _ _ => trivial⟩
  unfold submoduleMvPowerSeries at e
  generalize hω : (∑ j, evalEqCons σ (ψ (g.t j)) • fun c => ψ (g.A j c)) = ω at e
  rw [Pi.basisFun_apply]
  refine sub_eq_zero.1 (expEqOne_5 (Y := Y * ad s.H.L _ (Pi.single i 1) - ad s.H.L _ (Y *ᵥ Pi.single i 1) * Y) (c := 0)
    (matrixMembership_25 (v := ω) fun c => ?_) (fun _ => ?_) ?_)
  · rw [← hω, Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (pderivIdentitySumMemMem _)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← algebraMapIdentity_2, ← algebraMapIdentity_2, ← ringHomMapMulVecEq, y]; simp
  · rw [Matrix.map_sub _ (map_sub _), mulEqAdd_6, mulEqAdd_6, matrixSumIdentityEq_2, matrixSumIdentityEq_2, show evalEqCons σ ∘ (Y *ᵥ Pi.single i 1) = Y.map (evalEqCons σ) *ᵥ Pi.single i 1 by
      rw [mulVec_single_one, mulVec_single_one]; rfl, show evalEqCons σ ∘ Pi.single i 1 = 0 from funext fun k => by
      simp [Pi.single_apply, apply_ite (evalEqCons σ)], e, ← mulVec_mulVec, mulIdentity_3, valueEqZero, zero_smul]
    noncomm_ring
variable (x ψ W) in
def MatrixPderivGtNotAndCases : Prop := ((∀ r, constantCoeff (ψ r) = x r) ∧ ∀ a, ψ (g.o a) = C (x (g.o a))) ∧ (SubmoduleCondition s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧
  ∃ Y : FlipCondition s.s.N (SubmoduleSystemMatrixCondition σ), Y.map constantCoeff = 1 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * ex s.H W) ∧ ∀ δ, submoduleMvPowerSeries g δ ψ Y
theorem MatrixPderivGtNotAndCases.map (h : MatrixPderivGtNotAndCases ψ W x) (l : ConstantCoeffRingHomCondition η) : MatrixPderivGtNotAndCases (η.comp ψ) (η ∘ W) x := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  refine ⟨⟨fun r => (l.2 _).trans (a.1 r), fun c => (congrArg η (a.2 c)).trans (l.1 _)⟩, ⟨toFunMapOne_6 b.1 η, fun i => (l.2 _).trans (b.2 i)⟩,
    Y.map η, (Matrix.ext fun _ _ => l.2 _).trans y, ?_, pderivMatrix (fun _ => e _) l⟩
  rw [← (valuationLtOne (s := s) C).expIdentity_6, ← Matrix.map_mul]; exact kerRange f η
theorem MatrixPderivGtNotAndCases.starIdentity (h : MatrixPderivGtNotAndCases ψ W x) : (∀ r, ψ r - C (x r) ∈ idealMvPowerSeries_5 σ ℂ ^ 2) ↔ ∀ i, W i ∈ idealMvPowerSeries_5 σ ℂ ^ 2 := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  have h1 : ∀ r, ψ r - (C.comp x) r ∈ idealMvPowerSeries_5 σ ℂ ^ 1 := fun r => (pow_one (idealMvPowerSeries_5 σ ℂ)).ge (constantCoeffIff.2 (by simp [a.1]))
  have y1Impl : Y - 1 ∈ (idealMvPowerSeries_5 σ ℂ ^ 1).matrix _ := (pow_one (idealMvPowerSeries_5 σ ℂ)).symm ▸ subMemMatrix (y.trans constantCoeffEqOne_2.symm)
  have e1 : submoduleMvPowerSeries g (evalEqCons σ) (C.comp x) 1 := Matrix.ext fun i j => by
    simp [show ∀ c, evalEqCons σ (C c) = 0 from (evalEqCons σ).map_algebraMap, valueEqZero, one_apply, apply_ite (evalEqCons σ)]
  replace f := kerRange f (mk (idealMvPowerSeries_5 σ ℂ ^ 2))
  rw [Matrix.map_mul, (valuationLtOne (s := s) C).expIdentity_6] at f
  refine ⟨fun h i => eq_zero_iff_mem.1 (congrFun (zEqZero_11 ((mk _).comp C) isUnitOneDiagonal oneApplyNeAckMembership (toFunMapOne_6 b.1 _) ?_) i), fun h =>
    (polynomialIdentity_2 one_ne_zero a.2 h1 y y1Impl (e _) e1 fun i j l => ?_).1⟩
  · rwa [← (mk (idealMvPowerSeries_5 σ ℂ ^ 2)).mapMatrix.map_one, show (mk _).mapMatrix 1 = Y.map (mk (idealMvPowerSeries_5 σ ℂ ^ 2)) from Matrix.ext fun i j =>
      (Ideal.Quotient.eq.2 ((sub_add_cancel (Y - 1) _ ▸ add_mem (integralBoundEqMin one_ne_zero h1 y y1Impl (e _) e1) (matrixMembership_25 fun c => by
        rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)) :) i j)).symm]
  · rw [show mk _ ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (h i)] at f
    simpa [ex, valueEqZero, oneApplyNeAckMembership i j l] using f i j l
theorem aevalIdentity_23 (h : ∀ a, x (g.o a) = (a : K)) (w : SubmoduleCondition s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) : ∃ ψ, MatrixPderivGtNotAndCases ψ W x := by
  obtain ⟨ψ, a, b⟩ := subMemI g.etaleLam (g := C.comp x) tendstoGtCompletion (MvPolynomial.eval₂Hom (C.comp (x.comp g.o)) fun i => C (x (g.t i)) + X i)
    (MvPolynomial.ringHom_ext (by simp) fun i => by simp [eq_zero_iff_mem.2 (idealMembership_3 (A := ℂ) i)])
  have o : ∀ c, ψ (g.o c) = C (x (g.o c)) := fun c => by simpa using a (.C c)
  have t : ∀ i, ψ (g.t i) = C (x (g.t i)) + X i := fun i => by simpa using a (.X i)
  have := g.dom
  have d : ∀ i r, pderiv i (ψ r) = ψ (g.d i r) := fun i r => sub_eq_zero.1 (valueEqZero_241 g.etaleLam (g := ψ) (δ := .mk'
    (fun r => pderiv i (ψ r) - ψ (g.d i r)) fun a b => by simp only [map_add]; ring) (fun a b => by simp; ring) (fun P => by
      refine sub_eq_zero.2 ?_
      induction P using MvPolynomial.induction_on with
      | C c => simp [o, valueEqZero_836 (o := g.o) (fun a z => by simpa [z] using (h a).symm) (NumberField.RingOfIntegers.isIntegral c)]
      | add p q u v => simp only [map_add, u, v]
      | mul_X p j u =>
        simp only [map_mul, Derivation.leibniz, u, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X', g.dt]
        simp [t, pderiv_X, Pi.single_apply, apply_ite ψ, eq_comm]) r)
  obtain ⟨Y, y, e⟩ := flat (A := fun i => ad s.H.L _ (ψ ∘ g.A i)) fun i j => by
    rw [matrixSumIdentityEq_2, matrixSumIdentityEq_2, ← subIdentity, ← mulIdentity_3, algebraMapIdentity_2, ringHomMapMulVecEq, s.hH.2.1]
    exact congrArg _ (funext fun c => by simp only [Pi.sub_apply, Function.comp_apply, d, ← map_sub, g.evalEqZero_7])
  have e' := pderivMatrixXIdentity (g := g) (ψ := ψ) fun i => (e i).trans (by simp [d, g.dt, apply_ite ψ]; rfl)
  obtain ⟨U, u, f⟩ := oneLeValuation (isUnitIsUnitOne y (e' _)) (y ▸ oneApplyNeAckMembership)
  have F : MatrixPderivGtNotAndCases ψ U x := ⟨⟨fun r => by simpa [sub_eq_zero] using constantCoeffIff.1 (b r), o⟩, u, Y, y, f, e'⟩
  have lo : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → ∃ k, (s.s.low k).1 = i := fun i l => ⟨s.s.low.symm ⟨i, Fin.ext (by
    have := s.hH.2.2 i; change (s.s.w i : ℕ) = 0; omega)⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨φ, p, -, q⟩ := fderivIdentity (G := fun k => U (s.s.low k).1) (fun _ => u.2 _) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v z => by
    obtain ⟨η, l⟩ := existsStarIdentityConstantCoeff v
    have := (F.map l.1).starIdentity.2 fun i => by_contra fun n => by
      obtain ⟨k, rfl⟩ := lo i (toFunMapOne_6 u.1 η i fun e => n (e ▸ zero_mem _)).1
      exact n (by simpa [u.2] using l.starIdentity z k)
    exact funext fun k => cEqZero_10 (k := 1) (by simpa [t, l.1.1, l.2] using this (g.t k)))
  obtain ⟨η, l, r⟩ := existsRingHomCongrFun (b := fun k => W (s.s.low k).1) fun _ => w.2 _
  refine ⟨_, (congrArg (MatrixPderivGtNotAndCases _ · x) (funext fun i => by_contra fun n => ?_)).mp (F.map (l.comp p))⟩
  obtain ⟨k, rfl⟩ := lo i ((ne_or_eq (W i) 0).elim (fun e => (w.1 i e).1) fun e => (toFunMapOne_6 u.1 _ i (e ▸ n)).1)
  exact n ((congrArg η (q k)).trans (r k))

variable {y : MatrixMvPolynomialCondition D.n ℝ} {E : frameInProof s D} {w : ℂ → MatrixMvPolynomialCondition D.n ℝ} {Z : MatrixMvPolynomialCondition s.s.N ℂ} {q : FlipCondition s.s.N ℂ}
theorem constantCoeffEqAlgebraMap (memConnectedComponentInMem : MatrixLieCondition_2) (h : g.subringInProof_3 x y E) (a : DerivationSubmoduleDiagonalCondition s.H ⊤ q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) {ψ : g.R →+* SubmoduleSystemMatrixCondition Unit} {W} (F : MatrixPderivGtNotAndCases ψ W x)
    (l : SubmoduleCondition s.H s.μ Λ Z) (k : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-fun i => X () * C (Z i)) * q.map C * ex s.H W)) (n : addSubgroupInProof s (q * E) Z w) (j) :
    SubringDerivationMvPowerSeriesData (fun z => SiegelModularVarieties.F.totalDegreeEqAeval (addSubgroupLam.θ 3) g.i (w z) j) (ψ (g.f j)) := by
  have e := nonsing_inv_mul _ (analyticAtGtDet a)
  obtain ⟨ψ', a1, a2, a3, a4Impl⟩ := matrixZeroSmul memConnectedComponentInMem D addSubgroupLam s K N g x y E (q⁻¹ *ᵥ Z) w h ⟨by
    have := congrArg (q⁻¹ * · * q) n.1
    simpa only [MvPolynomialIsHomogeneousCondition.singleIdentity_3 (isAlgebraicValuation a).1.2 e, pow_three, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet a), zero_mul, mul_zero]
      using this, n.2.mono fun z m => by
    have := matrixMvPolynomial_5.1 ((memConnectedComponentInMem D s _ _ (matrixMvPolynomial_5.2 m)).2.1 _ (isAlgebraicValuation a).1 (insertDistinct f (analyticAtGtDet a)))
    rw [matrixInProof_9, ← mulVec_smul, ← mulVec_neg, conjIdentity_5 (isAlgebraicValuation a).1.2 e, Matrix.mul_assoc, Matrix.mul_assoc]
    exact this⟩
  obtain ⟨b, c, Y, y, u, v⟩ := F
  have := mapDomainEqDegree C (aevalIdentity_7 a C) (kerRange f C) (fun i e => l i fun z => e (by rw [z, map_zero, mul_zero])) c.1 u k
  rw [← evalIff_3 (analyticAtGtDet a), show (fun i => X () * C (Z i)) = (X () : SubmoduleSystemMatrixCondition Unit) • C ∘ Z from rfl, mulVec_smul, ringHomMapMulVecEq] at this
  rw [toPIdentityMapMul D addSubgroupLam s K N g ψ ψ' _ (fun r => (b.1 r).trans (a1 r).symm) (fun r => (b.2 r).trans (a2 r).symm) ⟨Y, y, this, v (pderiv ())⟩ a3]
  exact a4Impl j
theorem replaceMatrix_2 (memConnectedComponentInMem : MatrixLieCondition_2) : SubmoduleMatrixCondition_7 := fun D addSubgroupLam s K N g x y E Λ q c n δ h a f hk valueEqZero_14 e => by
  classical
  replace a : DerivationSubmoduleDiagonalCondition s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  obtain ⟨-, l2Impl, expLeNorm, logLeMul, -⟩ := memConnectedComponentInMem D s E y (matrixInProof_248 h)
  obtain ⟨c', a', f', e'⟩ : ∃ c', DerivationSubmoduleDiagonalCondition s.H ⊤ c' ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ c' ∧ c' * c = 1 := by
    obtain ⟨β, -, b, -⟩ := hk.2.2
    have k : E * matrixInProof_3.idealEqFinrank β * matrixInProof_3.idealEqFinrank δ = E := by
      rw [Matrix.mul_assoc, show matrixInProof_3.idealEqFinrank β * matrixInProof_3.idealEqFinrank δ = 1 from (map_mul (Rat.castHom ℂ).mapMatrix β δ).symm.trans (b ▸ map_one _),
        Matrix.mul_one]
    obtain ⟨c', a', f', e'⟩ := expLeNorm _ (valueEqZero_14 ▸ logLeMul n δ _ hk k :)
    obtain ⟨S, r⟩ := matrixZModEqOne (matrixInProof_248 h)
    exact ⟨c', ⟨a', fun _ _ _ => trivial⟩, f', by
      rw [← mul_one (c' * c), ← r, ← Matrix.mul_assoc, Matrix.mul_assoc c', ← e, ← Matrix.mul_assoc c']
      exact congrArg (· * S) ((congrArg (fun F : frameInProof s D => (F * matrixInProof_3.idealEqFinrank δ : frameInProof s D)) e'.symm).trans k)⟩
  let ε : _ ≃ Fin (matrixIdentity_10 s Λ) := Finite.equivFin {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
  obtain ⟨Z, z, z0, z1Impl, z2Impl⟩ : ∃ Z : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition (Fin (matrixIdentity_10 s Λ))), SubmoduleCondition s.H s.μ Λ Z ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ k, Z (ε.symm k).1 = X k) ∧ ∀ v η, StarIdentityConstantCoeffCondition v η → ∃ V, SubmoduleCondition s.H s.μ Λ V ∧ η ∘ Z = fun i => X () * C (V i) :=
    ⟨fun i => if m : _ then X (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), fun i => by
      dsimp only; split_ifs <;> simp, fun k => (dite_eq_left (ε.symm k).2).trans (congrArg X (ε.apply_symm_apply k)), fun v η l =>
      ⟨fun i => if m : _ then v (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), funext fun i => by
        dsimp only [Function.comp_apply]; split_ifs <;> simp [l.2]⟩⟩
  have cl := fun {Z : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition (Fin (matrixIdentity_10 s Λ)))} {q : FlipCondition s.s.N ℂ} (l : SubmoduleCondition s.H s.μ ⊤ (-Z)) (z : ∀ i, constantCoeff (Z i) = 0)
    (a : DerivationSubmoduleDiagonalCondition s.H ⊤ q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) => oneLeValuation (addMemIsUnitNonsingInvIff ((valuationLtOne C).submoduleIsUnitIffIsUnitDet l) (aevalIdentity_7 a C)) (by
      rwa [Matrix.map_mul, constantCoeffEqOne_4 fun i => by simp [z], one_mul])
  obtain ⟨W, w, k⟩ := cl (negNeZeroPowIdentity z) z0 a f
  obtain ⟨W', w', k'⟩ := cl (negNeZeroPowIdentity w.1) w.2 a' f'
  have n := (valuationLtOne C).unfoldExpNegEq w.1
  obtain ⟨ψ, F⟩ := aevalIdentity_23 ((g.all x).1 ⟨_, _, h⟩) w
  obtain ⟨ψ', F'⟩ := aevalIdentity_23 ((g.all x).1 ⟨_, _, h⟩) w'
  obtain ⟨I, i⟩ := mvPolynomialIffEval (M := natDegreeNeEval (ψ ∘ g.f)) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => by
    obtain ⟨η, l⟩ := existsStarIdentityConstantCoeff v
    obtain ⟨u, u1, primrecGtUnpair⟩ := g.eta
    have G := F.map l.1
    have t : Subring.closure (Set.range g.o ∪ Set.range g.f) ≤ ((mk (idealMvPowerSeries_5 Unit ℂ ^ 2)).comp (η.comp ψ)).eqLocus ((mk _).comp (C.comp x)) :=
      Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun c => congrArg (mk _) (G.1.2 c))
        (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.2 (F.1.1 (g.f j) ▸ l.starIdentity o j :)))
    have r := f3Impl C (f3Impl C k η l.1.1) (mk (idealMvPowerSeries_5 Unit ℂ ^ 2)) (j' := (mk _).comp C) fun _ => rfl
    rw [show mk _ ∘ η ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (G.starIdentity.1 (xIdentity_54 primrecGtUnpair (g' := C.comp x) (RingHom.ext fun r =>
      (Subring.closure_le (t := RingHom.eqLocus _ _)).2 (Set.insert_subset (isUnitMulLeftCancelEq_2 u (t u1))
        (Subring.subset_closure.trans t)) r.2) fun r => constantCoeffIff.2 (by rw [map_sub, G.1.1]; exact sub_self _)) i),
      show ex s.H 0 = 1 by simp [ex, valueEqZero], mul_one] at r
    have := zEqZero_11 ((mk (idealMvPowerSeries_5 Unit ℂ ^ 2)).comp C) isUnitOneDiagonal oneApplyNeAckMembership (negNeZeroPowIdentity (toFunMapOne_6 (toFunMapOne_6 z η) (mk _)))
      (by rw [one_mul]; exact aIdentityAddMem (kerRange f _) (analyticAtGtDet (aevalIdentity_7 a _)).isRegular r)
    refine funext fun k => cEqZero_10 (k := 1) ?_
    rw [pow_one, ← l.2, ← z1Impl]
    exact eq_zero_iff_mem.1 (neg_eq_zero.1 (congrFun this (ε.symm k).1)))
  obtain ⟨φ, p, -, r⟩ := fderivIdentity (G := fun i => ψ (g.f (I i)) - C (x (g.f (I i)))) (by simp [F.1.1]) (by
    convert i; ext; simp [← constantCoeffEqCoeff_6])
  refine ⟨I, φ.comp ψ, φ.comp ψ', φ ∘ W, φ ∘ W', φ ∘ Z, ⟨(F.map p).1, (F.map p).2.1, (F.map p).2.2⟩,
    ⟨(F'.map p).1, (F'.map p).2.1, (F'.map p).2.2⟩, fun i => eq_add_of_sub_eq' (by rw [← r, map_sub, p.1]; rfl), toFunMapOne_6 z φ,
    fun v v' o => ?_, f3Impl C k φ p.1, f3Impl C ?_ φ p.1, fun R m => ?_⟩
  · refine mulVec_injective_of_isUnit (.of_mul_eq_one_right _ ((p.natDegreeNeEval _).symm.trans ((congrArg natDegreeNeEval (funext r)).trans sumIdentity_35)))
      (funext fun k => ?_)
    simpa [mulVec, dotProduct, ← z1Impl k] using congrFun o (ε.symm k).1
  · have u : ex s.H (-W') * c.map C * ex s.H W * (ex s.H (-W) * c'.map C * ex s.H W') = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (c.map C), ← Matrix.map_mul, mul_eq_one_comm.1 e',
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, (valuationLtOne C).unfoldExpNegEq w'.1]
    exact inv_eq_left_inv u ▸ insertDistinct k' (isUnit_det_of_left_inverse u)
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval _).toRingHom)
    (g := φ.comp (MvPolynomial.eval₂Hom C (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)))) (fun c => by simp [p.1]; rfl)
    (by rintro (j | j) <;> simp)) R).trans ((congrArg φ (evalIdentity_9 fun v η l => ?_)).trans (map_zero φ))
  obtain ⟨V, v1, v2⟩ := z2Impl v η l
  obtain ⟨w, b⟩ := ((memConnectedComponentInMem D s _ y (l2Impl q a.1 f)).2.2.2.2 V (by rw [pow_three]; exact (valuationLtOne (.id ℂ)).triImpl v1 v1 v1)).1
  have t := constantCoeffEqAlgebraMap memConnectedComponentInMem h a f (F.map l.1) v1 (v2 ▸ f3Impl C k η l.1.1) b
  have t' := constantCoeffEqAlgebraMap memConnectedComponentInMem h (addMemIsUnitNonsingInvIff a a') (mulEqSubmodule f f') (F'.map l.1) v1 (w := fun z => matrixInProof_3.algebraicIndependentEqZero δ (w z)) (v2 ▸ f3Impl C (by
    have := mulEqSubmodule k k'
    simp only [mul_assoc] at this
    rwa [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (q.map C), ← Matrix.map_mul, ← mul_assoc] at this) η l.1.1)
    ⟨b.1, b.2.mono fun z m => matrixMvPolynomial_5.1 ((memConnectedComponentInMem D s _ _ (matrixMvPolynomial_5.2 m)).2.2.2.1 _ δ _ hk (by
      simp only [Matrix.mul_assoc]; rw [e, ← Matrix.mul_assoc c', e', Matrix.one_mul]; rfl))⟩
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := η.comp _) (g := T.comp (MvPolynomial.eval₂Hom integralBound
    (Sum.elim (fun j => ⟨_, (t j).1⟩) fun j => ⟨_, (t' j).1⟩))) (fun c => by simp [integralBoundEqPowerSeries, l.1.1]; rfl) ?_) R).trans
    ((redDataEq.2 ((m V w v1 b).mono fun z m => (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (ev z).comp _)
      (g := MvPolynomial.eval _) (fun c => by simp; rfl) (by rintro (j | j) <;> simp <;> rfl)) R).trans
        (Set.mem_ofPred_eq.mp m))).trans (map_zero T))
  rintro (j | j)
  exacts [by simpa using (sIdentity_42 (t j)).symm, by simpa using (sIdentity_42 (t' j)).symm]

end PureShimura.PowerSeriesExpansions.M
