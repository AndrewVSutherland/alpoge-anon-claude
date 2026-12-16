import P.PadicFrobeniusMethod.WeightSupportedMatrices.NatMvPowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.T
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices submoduleInProof_18 K A MvPowerSeries Filter Topology
open SubgroupZModCondition (SubfieldWittVectorCondition)

theorem coeffEqSupport {R : Type} [CommRing R] (φ : R →+* PowerSeries ℂ) {a : R} (h : IsIntegral ℤ a) : φ a = .C (φ a).constantCoeff := by
  obtain ⟨r, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ (φ a) (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible
    (h.map_of_comp_eq (Int.castRingHom ℂ) φ (RingHom.ext_int _ _))))
  rw [← e]; exact congrArg _ (PowerSeries.constantCoeff_C r).symm
theorem aevalIdentity_55 {s : submoduleInProof_7} {m : ℕ} {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] {t : Fin m → R} {B t' B'}
    {ψ : R →+* PowerSeries A} {Z} (G : TwoFamGenSymData s.H s.μ A) (τ : A →+* A') (ι : R' →+* R)
    (e : ∀ i, ι (t' i) = t i ∧ ∀ c, ι (B' i c) = B i c) (h : SubMatrixRelEqCases s t B ψ Z) :
    SubMatrixRelEqCases s t' B' ((PowerSeries.map τ).comp (ψ.comp ι)) (τ ∘ Z) := by
  obtain ⟨Y, a, b, c⟩ := h
  have d : ∀ f : PowerSeries A, (f.map τ).derivativeFun = f.derivativeFun.map τ := fun f => PowerSeries.ext fun i =>
    (PowerSeries.coeff_derivative _ i).trans ((congrArg τ (PowerSeries.coeff_derivative f i)).trans (by simp)).symm
  have b := kerRange b (PowerSeries.map τ)
  have c := congrArg (Matrix.map · (PowerSeries.map τ)) c
  rw [Matrix.map_mul, (G.map PowerSeries.C).expIdentity_6] at b
  simp only [Matrix.map_mul, ← algebraMapIdentity_2] at c
  refine ⟨Y.map (PowerSeries.map τ), (congrArg τ.mapMatrix a).trans (map_one _), ?_, (Matrix.ext fun _ _ => d _).trans (c.trans ?_)⟩
  · convert b using 3; funext i; simp
  · congr 2; funext i; simp [d, e]

section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {Λ : ChevalleyGroups.LtImpl e.l} {P U : Pt e} {Δ : ValuationAlgebraMapNatTraceDualData Λ P} {ρ : ℝ}
  {ev evalEqZero_5 : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : FlipCondition e.s.N ℂ}
theorem idealSpan_32 (h3 : 3 < p) (o : Δ.subringInProof_3 ρ U ev g) {t : e.w.V} (t0 : t ≠ 0) (w1Impl : ∀ x, evalEqZero_5 (.C x) = e.ι x) (w2Impl : ∀ i, t ∣ evalEqZero_5 (X i) - ev (X i)) :
    distLeAdd (Ideal.span {t}) ev evalEqZero_5 := fun G => by
  obtain ⟨π, c, -, d⟩ := valuationBound (e := e.toLoc) p fun i => ev (X i)
  obtain ⟨k, hk⟩ := valuationBound_14 (s := π) (c.elim (fun u => by rw [u]; exact (subringInProof_131 h3).valuationStrictBound_2) fun ⟨i, u⟩ => by
    rw [u]; exact (o.2.2.1 i).trans_lt o.2.2.2.1) t0
  let q := Ideal.Quotient.mk (Ideal.span {t})
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (MvPowerSeriesSliceCondition.hom_ext_of_comp_eq (f := q.comp ev) (g := q.comp evalEqZero_5) (I := (Ideal.span {π}).map q)
    (isAdicCompleteInProof_2 (J := ⊥) (k := k) inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (hk.trans Ideal.mk_ker.ge)))
    (fun i => Ideal.mem_map_of_mem q (Ideal.mem_span_singleton.2 (d i))) (fun x => congrArg q ((o.2.1 x).trans (w1Impl x).symm)) fun i =>
    (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (w2Impl i))).symm) G).symm
theorem NormedAddCommGroupNormedSpaceAddData.on (E : NormedAddCommGroupNormedSpaceAddData e) (N : mulIdentity_60 e.toLoc Δ.a (subMemSubmodule Δ.c) Δ.F Δ.k⁻¹) (r1 : (p : ℝ)⁻¹ ≤ ρ) (o : Δ.subringInProof_3 ρ U ev g) {Y Z}
    (y : PrimrecPrimrecRelCondition e.H Δ.a (Ideal.span {(p : e.w.V)}) ev evalEqZero_5 Y) (t : ad e.H.L _ Z ^ 3 = 0) (fl : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-Z) * 1 * Y⁻¹)) :
    (∃ Q, ElimInrCondition_2 U g (morGt e Z) Q) ∧ ∀ Q, ElimInrCondition_2 U g (morGt e Z) Q → Δ.subringInProof_3 ρ Q evalEqZero_5 (g * comapIffValuation e Y⁻¹) := by
  obtain ⟨r, v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum⟩ := o
  have w := E.elimBound.2 p e.toLoc
  have ackBound_6 : DerivationSubmoduleDiagonalCondition e.H ⊤ Δ.k := ⟨Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Y', y', -⟩ := ((E.K ⊤).ty _ _ _ (subalgebraSubring isDedekindDomainHeightOneSpectrum.1) _ _ _ (ev.comp Δ.F) (evalEqZero_5.comp Δ.F) E.idealSpan fun f => y.1 _).1
  have q := N _ _ _ _ _ Y Y' E.idealSpan y.1 y y'
  rw [evalIff_3 (analyticAtGtDet ackBound_6), evalIff_3 (analyticAtGtDet ackBound_6)] at q
  replace q := congrArg (·⁻¹) q
  simp only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (analyticAtGtDet (aevalIdentity_7 ackBound_6 _))] at q
  have ay := submoduleInProof_18.T.subgroupEquiv_2 E.v (E.K Λ) Δ.ok.1 ⟨p, subringInProof_131 E.submoduleSubgroup, y⟩
  obtain ⟨_, matrixValuationSubring, isUnitMemMaximalIdeal⟩ := E.G
  have gi := mul_mem gLePow ((E.subgroupEquiv_2 e.ι (E.subgroupEquiv_2 e.ι (matrixValuationSubring.isOpenMemTarget (map_natCast e.ι _ ▸ isUnitMemMaximalIdeal.map e.ι) ay.1 ay.2)).2.1).2.2 e.w.V.subtype)
  have pf := perfectFieldResidueField (x := e.ι) (x' := evalEqZero_5.comp MvPowerSeries.C) w.2.2.2.1 w.2.2.2.2.1.2 E.v fun x => by rw [← v1]; exact y.1 _
  rw [mul_one] at fl
  refine (E.mk' t (E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) gLePow).1.1.1 (aevalIdentity_7 ackBound_6 ev) (kerRange Δ.iso.2.1 _) isDedekindDomainHeightOneSpectrum y' (by
    rw [mul_assoc, q, ← mul_assoc]; exact mulEqSubmodule fl (kerRange Δ.iso.2.1 _))).imp_right fun m Q s =>
    ⟨powBoundInProof_82 E.submoduleSubgroup r s.1.1, DFunLike.congr_fun pf, fun j => ?_, v3, gi, ?_⟩
  · rw [← sub_add_cancel (evalEqZero_5 _) (ev (X j))]
    exact (e.v.sumLeMul _ _).trans (max_le ((rootsIffNatDegree.1 (Ideal.mem_span_singleton.1 (y.1 _))).trans (valuationLePow_4.trans_le r1)) (v2 j))
  · have := m Q s
    rwa [q, map_mul, ← mul_assoc] at this

theorem subtypeGt_3 (uniformPoints_7 : MvPolynomialTotalDegreeCondition_11) (baseMvPolynomial : TopMvPolynomialCondition) (s : Top.CastAddCondition D) {M : ℕ} (L : SubgroupZModCondition.subringInProof p M) (idealSpan : IsRegularIsAdicCompleteCondition p e.w.V) {w : ℂ → MatrixMvPolynomialCondition D.n ℝ} {i}
    (analyticAtGtPolynomial : ∀ f ∈ D.castGtDet, AnalyticAt ℂ (fun ζ => f (w ζ)) 0) (casesZero : ∀ᶠ ζ in 𝓝 0, w ζ ∈ D.X) (z0 : C.θ 3 (w 0) i ≠ 0)
    {ρ : _ → PowerSeries e.w.V} (aevalIdentity_6 : ∀ j, SubringDerivationMvPowerSeriesData (fun ζ => SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i (w ζ) j) ((ρ j).map e.w.V.subtype))
    {y : (PowerSeries e.w.V →ₐ[e.w.V] e.w.V) → _} (subIffAsIdeal : ∀ ev, matrixInProof_3.HasDerivAtCondition e.w C i (y ev) ∧ ∀ j, (ev (ρ j) : ℂ) = C.θ 3 (y ev) j / C.θ 3 (y ev) i)
    (val : ∀ n f, SubfieldWittVectorCondition C e.v M n f → ∃ S : PowerSeries e.w.V, f (w 0) / C.θ 3 (w 0) i ^ n = S.constantCoeff ∧
      ∀ ev, f (y ev) / C.θ 3 (y ev) i ^ n = ev S) {n φ} (isHomogeneousIdentity : SubfieldWittVectorCondition C e.v M n φ) {S} (hS : ∀ ev, φ (y ev) / C.θ 3 (y ev) i ^ n = ev S) :
    SubringDerivationMvPowerSeriesData (fun ζ => φ (w ζ) / C.θ 3 (w ζ) i ^ n) (S.map e.w.V.subtype) := by
  have bs := (C.base 3 three_pos dvd_rfl).1
  have nz := casesZero.and ((analyticAtGtPolynomial _ (bs.differentiableAtGtTop i)).continuousAt.eventually_ne z0)
  obtain ⟨κ, wt⟩ := bs.full
  have existsNumberFieldFinrank := (uniformPoints_7 D C p e.v κ M wt L.1 L.2.1).1
  obtain ⟨m, G, instLogDetMax, hG⟩ := baseMvPolynomial D C κ M n φ i s wt L.1 L.2.1 ((existsNumberFieldFinrank n φ).1 isHomogeneousIdentity) _ casesZero.self_of_nhds z0
  have : ∀ b, ∃ T, SubringDerivationMvPowerSeriesData (fun ζ => G b (w ζ) / C.θ 3 (w ζ) i ^ (n + m)) T ∧
      (T, fun ev => G b (y ev) / C.θ 3 (y ev) i ^ (n + m)) ∈ BSImpl e.w.V := fun b => by
    obtain ⟨isHomogeneousIdentity, R, r1, r2⟩ := hG b
    obtain ⟨β, b0Impl, hUniformBoundsEqBy⟩ := (existsNumberFieldFinrank _ _).2 isHomogeneousIdentity
    obtain ⟨T, h0, hT⟩ := val _ _ hUniformBoundsEqBy
    have q : ∀ {y} {v : ℂ}, (β • G b) y / C.θ 3 y i ^ (n + m) = v → β⁻¹ * v = G b y / C.θ 3 y i ^ (n + m) := fun v => by
      rw [← v, Pi.smul_apply, smul_eq_mul, mul_div_assoc, inv_mul_cancel_left₀ b0Impl]
    have mm := (BSImpl _).smul_mem (subtypeMembership T) β⁻¹
    rw [Prod.smul_mk, show β⁻¹ • (fun ev => _) = _ from funext fun ev => q (hT ev)] at mm
    have matrixInProof_6 := fun j => subtypeMembership (ρ j)
    simp only [(subIffAsIdeal _).2] at matrixInProof_6
    exact ⟨_, powerSeriesCoeffMk_2 aevalIdentity_6 ((analyticAtGtPolynomial _ isHomogeneousIdentity.1).div ((analyticAtGtPolynomial _ (bs.differentiableAtGtTop _)).pow _) (pow_ne_zero _ z0)) (nz.mono fun ζ v => r1 _ v.1 v.2) r2
      (sEqZero_5 idealSpan (rel _ (r := fun ev => SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i (y ev)) matrixInProof_6 mm R) fun ev => r1 _ (subIffAsIdeal ev).1.1 (subIffAsIdeal ev).1.2.1) (q h0), mm⟩
  choose T t1 t2 using this
  have q : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → G true y / C.θ 3 y i ^ (n + m) - G false y / C.θ 3 y i ^ (n + m) = φ y / C.θ 3 y i ^ n :=
    fun y v z => by rw [← sub_div, ← instLogDetMax y v, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ z)]
  have z := sub_mem (sub_mem (t2 true) (t2 false)) (subtypeMembership S)
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk] at z
  rw [← sub_eq_zero.1 (sEqZero_5 idealSpan z fun ev => sub_eq_zero.2 ((q _ (subIffAsIdeal ev).1.1 (subIffAsIdeal ev).1.2.1).trans (hS ev)))]
  exact iteratedDerivEqConstantCoeff (subalgebraPowerSeries.sub_mem (x := (T true, _)) (y := (T false, _)) (t1 true) (t1 false)) (nz.mono fun ζ v => q _ v.1 v.2)
end
variable (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (auImpl : ChevalleyGroups.SubfieldCountableCondition) (elimBound : SubringCountableCondition) (red : PadicFrobenius.SubmoduleIsHomogeneousCondition)
include ty nat idealIdentity fb auImpl elimBound red
theorem mulLePow_8 (lx : MatrixLieCondition_2) (matrixMulVec : DerivationConditionMCondition) : SubringCondition_18 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := idealInProof_2 ty nat idealIdentity fb auImpl elimBound red lx D C g s
  obtain ⟨c2, -, h2⟩ := matrixMulVec _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : NormedAddCommGroupNormedSpaceAddData e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := elimBound.2 p e.toLoc
  obtain ⟨o, polynomialInProof, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, f3Impl, f4⟩ := Δ.iso
  obtain ⟨i, P₀, finrankEqProd, u⟩ := Δ.constantCoeffMemSubalgebra
  have ackBound_6 : DerivationSubmoduleDiagonalCondition e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : mulIdentity_60 e.toLoc Δ.a (subMemSubmodule Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (subalgebraSubring u.1) fun i =>
    h2 Λ p _ mvPolynomialIsHomogeneous (by omega) (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7) _ _ _ o _ _ _ _ ⊤ _ e.toRingHomSubtype Δ.a.φ (.id _) Δ.F Δ.a.G G _ (phiReplace e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (polynomialInProof i).2, pc⟩ ⟨1, K.ackMembership o (factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup o.pad.1) _, (one_mul _).symm⟩ f3Impl
      (mulNonsingInvCancelRightMulAssoc f4 (analyticAtGtDet ackBound_6)) _ (supportEqUpdate o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun natDegreeEqQ => ?_, fun ρ U ev g v => ⟨⟨(E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (aevalIdentity_7 ackBound_6 ev).1, kerRange f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s psImpl m => ?_, fun B evalEqZero_5 constantZeroImpl w1Impl w2Impl => ?_⟩⟩⟩
  · have := mulIdentityAdjoinIff (E.eq finrankEqProd natDegreeEqQ ⟨natDegreeEqQ.1, _, _, _, (aevalIdentity_7 ackBound_6 (e.ι.comp constantCoeff)).1, kerRange f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, polynomialIdentityIffValuation finrankEqProd.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.subgroupEquiv_2 e.W.subtype i).2.2 e.K.subtype, relativeInequalityAtIff u this⟩
  · obtain ⟨Z, rfl, t⟩ := evalEqZero_16 s
    rw [pow_one] at psImpl m
    have t := contDiffAtGtFderiv t p
    obtain ⟨evalEqZero_5, Y, -, y, -, f'⟩ := subgroupEquivEval K o E.idealSpan ev (addMemIsUnitNonsingInvIff (isUnitIffIsUnitDetIsUnitDetOfLeft E.valuationLtOne (powEqZero_4 t) (submoduleInProof_32.existsCharZeroIsAlgClosed fun i z => m i fun q => z (Subtype.ext q))) isUnitOneDiagonal)
      (mulDivisibility_2 oneApplyNeAckMembership)
    exact ⟨evalEqZero_5, _, (E.on N r1 v y t f').2 Q psImpl⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constantZeroImpl
  have pd := idealSpan_21 mvPolynomialIsHomogeneous E.submoduleSubgroup E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev evalEqZero_5 pd (idealSpan_32 E.submoduleSubgroup v (pow_ne_zero _ valuationBound_7) w1Impl fun i => rootsIffNatDegree.2 ((w2Impl i).trans (powIdentity_168 _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.idealIdentity _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [oneApplyNeAckMembership i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.valuationLtOne.triImpl z z z)
  have q := existsElimAlgebraicIndependent E.valuationLtOne (contDiffAtGtFderiv t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (contDiffAtGtFderiv t _) (insertDistinctDetMul (by rw [mul_one, q]; exact oneApplyNeAckMembership) fl (analyticAtGtDet (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), subringTotalDegree t, s, m Q s⟩

theorem sumBoundExistsPowLtOfLtOne (lx : MatrixLieCondition_2) : CardConditionSubmonoidEndCondition_2 := fun D C g s => (idealInProof_2 ty nat idealIdentity fb auImpl elimBound red lx D C g s).imp fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : DerivationSubmoduleDiagonalCondition e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := mvPowerSeries_24 (σ := Fin e.s.m) E.v
  have G := K.valuationLtOne _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.matrixInProof_50.fn _ c u.1
  obtain ⟨Z, hZImpl⟩ : ∃ Z : MatrixMvPolynomialCondition e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : SubmoduleCondition e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [hZImpl, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.triImpl z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := subgroupEquivEval K (subalgebraSubring u.1) (factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup pa) (MvPowerSeries.C.comp x)
    (addMemIsUnitNonsingInvIff (isUnitIffIsUnitDetIsUnitDetOfLeft G (powEqZero_4 (contDiffAtGtFderiv t p)) fun _ _ => trivial) (aevalIdentity_7 a MvPowerSeries.C)) (mulDivisibility_2 (kerRange f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      PrimrecPrimrecRelCondition e.H (subMemSubmodule c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := kerRange fl τ
    rw [Matrix.map_mul, Matrix.map_mul, evalIff_3 (analyticAtGtDet ay), G.expIdentity_6, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨idealSpan_5 τ y (idealBound_4 τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F psImpl r => ?_⟩
  · obtain ⟨y0Impl, pairIdentity⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [hZImpl, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, TwoFamGenSymData.oneIdentity,
      one_mul, show j.map (RingHom.id _) = j from rfl] at pairIdentity
    have a0 := aevalIdentity_7 ay constantCoeff
    have := mulEqSubmodule (insertDistinct pairIdentity (analyticAtGtDet (addMemIsUnitNonsingInvIff a (isAlgebraicValuation a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (analyticAtGtDet a0), nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet a)] at this
    have x0 := K.normLePadicAlgCl (subalgebraSubring u.1) E.idealSpan y0Impl.1 y0Impl this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v hvImpl using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : FrameCondition constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.matrixInProof_50.eta _ c u.1 i' f₀ co
    have d0 := existsMvPolynomialTotalDegree (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← hvImpl] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨y1Impl, f1⟩ := key L.dualNumber_4 (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup (dualNumber_12 E.v)
    rw [show L.dualNumber_4.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at y1Impl
    rw [(K.ty _ _ _ (subalgebraSubring u.1) _ _ _ _ _ pd y1Impl.1).1.unique y1Impl (K.ackMembership (subalgebraSubring u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.idealIdentity _ _ _ (subalgebraSubring u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 isUnitOneDiagonal fun i j l => by
      rw [oneApplyNeAckMembership i j l]; exact dvd_zero _).unique (y₁ := -(L.dualNumber_4 ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact aIdentityAddMem (kerRange f _) (analyticAtGtDet (aevalIdentity_7 a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, TwoFamGenSymData.oneIdentity, one_mul]; exact oneApplyNeAckMembership⟩
    refine funext fun k => (smul_eq_zero.1 ((hvImpl k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, hZImpl, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨y1Impl, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := subringEqMul_5 E.submoduleSubgroup dvd_rfl r ((E.mk' (contDiffAtGtFderiv (by rw [powIdentity_102, t, Matrix.map_zero _ (map_zero _)]) _) i a f u y1Impl f1).2 Q (by
        convert psImpl using 1; funext i; simp [hZImpl, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩

theorem aevalNeIdeal : YUConditionCondition := fun _ _ _ lx uniformPoints_7 baseMvPolynomial toPIdentityMapMul matrixZeroSmul algebIdentityAbsLe _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := idealInProof_2 ty nat idealIdentity fb auImpl elimBound red lx D C g s
  obtain ⟨c2, -, h2⟩ := algebIdentityAbsLe g.tosubmoduleInProof_7
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r smImpl ln
  have E : NormedAddCommGroupNormedSpaceAddData e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 algebIdentityAbsLe l c0
  have h3 := E.submoduleSubgroup
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, finiteIndexInProof_14, rfl⟩ := subringEqMul_5 h3 L.2.1 r u₀
  obtain ⟨g, lamBinEntropy, ξ, F₀, rationalPointAlgebraicNumbersMem, hξ⟩ := e.addGtCard.2.2.2.evalEqFderiv p mvPolynomialIsHomogeneous e.fix.1 e.w y (subringMatrix_2 finiteIndexInProof_14)
  obtain ⟨c, matrixInProof_8, ι, x, hx, ht, -, on⟩ := e.matrixInProof_50.ballContinuousAt g lamBinEntropy (ξ.codRestrict e.w.V hξ) y F₀ rationalPointAlgebraicNumbersMem
  have o : c.subringInProof_3 x y F₀ := (on _ _ _).2 (hx ▸ rationalPointAlgebraicNumbersMem)
  have lo := lx D _ _ _ (matrixInProof_451 o)
  obtain ⟨q, -, rfl⟩ := mulIdentity_384 lx (matrixInProof_451 o) (matrixInProof_451 finiteIndexInProof_14)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => relativeInequalityAt matrixInProof_8 v.2 (mulMemExistsSingle (kMemSubmonoid L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.aevalIdentity_5 u u₀
  rw [v, mul_assoc, show j₀.map _ * comapIffValuation e j = _ from (map_mul (comapIffValuation e) _ _).symm] at r ln u
  replace a := addMemIsUnitNonsingInvIff (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := mulEqSubmodule f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := evalEqZero_16 smImpl
  have t' := cIdentity_6 (isAlgebraicValuation a) t
  replace ln : addSubgroupInProof e.tosubmoduleInProof_7 F₀ (morGt e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(subringTotalDegree t').1, ln.2.mono fun ζ m => matrixIff_9.1 (by
    have := matrixInProof_502 lx (matrixIff_9.2 m) (aevalIdentity_7 (isAlgebraicValuation a) e.w.V.subtype).1 (kerRange (insertDistinct f (analyticAtGtDet a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      mulIdentity_465 (aevalIdentity_7 (isAlgebraicValuation a) _), mulVec_neg, mulVec_smul, ringHomMapMulVecEq, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * comapIffValuation e j = _ from (map_mul (comapIffValuation e) _ _).symm, nonsing_inv_mul _ (analyticAtGtDet a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, bindEqAdd, hEvalIdentity_13⟩ := h2 c.R (subMemSubmodule c) x _ (subalgebraSubring matrixInProof_8) t'
  clear h2 u₀ finiteIndexInProof_14 v
  obtain ⟨ψ', a1, a2, hAevalIdentity_237, aevalIdentity_6⟩ := matrixZeroSmul D C e.tosubmoduleInProof_7 _ _ g ξ y F₀ _ w rationalPointAlgebraicNumbersMem ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := toPIdentityMapMul D C e.tosubmoduleInProof_7 _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (coeffEqSupport _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (aevalIdentity_55 E.valuationLtOne _ ι ht bindEqAdd) hAevalIdentity_237
  have co : matrixInProof_3.OverSpecOpensData c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.aevalIdentity_3.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, ElimInrCondition_2 P h ((ev .X).1 • morGt e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, ElimInrCondition_2 P h ((ev .X).1 • morGt e ((p : e.w.V) • Z)) Q → ∃ h', RelativeInequalityAt Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := hEvalIdentity_13 ev
    rw [show (ev .X).1 • morGt e ((p : e.w.V) • Z) = morGt e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (contDiffAtGtFderiv t _) i a f u y (insertDistinctDetMul (by
      rwa [mul_assoc, mulIdentity_465 a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (analyticAtGtDet a), one_mulVec, ← mul_assoc, existsElimAlgebraicIndependent E.valuationLtOne (contDiffAtGtFderiv t _),
        one_mul]) f' (analyticAtGtDet (submoduleInProof_18.T.subgroupEquiv_2 E.v (E.K ⊤) (subalgebraSubring matrixInProof_8) ⟨p, subringInProof_131 h3, y⟩).1) (isUnit_det_of_left_inverse (existsElimAlgebraicIndependent E.valuationLtOne (contDiffAtGtFderiv t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.powerSeriesEqTeichmuller (k := k) (n := n) (f := f) uniformPoints_7 (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => existsExistsMatrixDvdMulLeft h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have subIffAsIdeal := fun ev => (subringEqMul_5 h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (morGt e _) ▸ ln.2.self_of_nhds)
  have analyticAtGtPolynomial : ∀ f ∈ D.castGtDet, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ isHomogeneousIdentity => ?_⟩
  obtain ⟨S, hS⟩ := val n φ isHomogeneousIdentity
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, subtypeGt_3 uniformPoints_7 baseMvPolynomial s L E.v analyticAtGtPolynomial (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) aevalIdentity_6 subIffAsIdeal (fun n f isHomogeneousIdentity =>
    (val n f isHomogeneousIdentity).imp fun T hT => ⟨(hT e0 P _ _ _ (powBoundInProof_82 h3 (hQ e0).1.1 (powBoundCoprimeMatrix h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) isHomogeneousIdentity fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩

end PureShimura.PowerSeriesExpansions.T
