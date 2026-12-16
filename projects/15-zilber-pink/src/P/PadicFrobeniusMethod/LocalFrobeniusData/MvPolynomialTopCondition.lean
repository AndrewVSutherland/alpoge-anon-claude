import P.PadicFrobeniusMethod.LocalFrobeniusData.ToEToP
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringNat
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt MvPowerSeries
open Lie (IsUnitCondition)
open Ideal (mem_span_singleton)
def MvPolynomialTopCondition_183 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 23)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {L a U _} I =>
  (∀ ψ, matrixInProof_3.Lift a ψ → IsUnit (coeffEqSum e.H e.μ ((e.Φ a ψ).map I.x))) ∧ ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' g θ,
    IsUnitCondition e.H.L g → SubmonoidExistsSingleCondition N a' κ (z.comp I.x) x' (g * n * I.e.map z) → U.matrixInProof_7 z θ → ∃ y, ∃ k : FlipCondition e.s.N (PadicFrobenius.SubmoduleSystemMatrixCondition e.s.m e.W), constantCoeff.comp y = x' ∧ k.map constantCoeff = g ∧
      IsUnitCondition e.H.L k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (k * n.map C * I.e.map θ) ∧ dualNumber a a' (θ.comp I.x) y (k * n.map C * I.e.map θ)
theorem matrixSubmodule_15 (w : SubringCountableCondition) (psImpl : PrimeLiftCondition) (mvPolynomialSubring : IsHausdorffCondition) (idealMvPolynomial : MvPolynomialTopCondition_147) (h : MvPolynomialTopCondition_116) (matrixInProof_23 : MvPolynomialTopCondition_12) (fb : MvPolynomialTopCondition_2) (cm : MvPolynomialTopCondition_70) (lw : MvPolynomialTopCondition_104) (sumLeIsNonarchimedean : MvPolynomialTopCondition_14) (nb : MvPolynomialTopCondition_26) (ty : MvPolynomialTopCondition_4)
    (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (rtImpl : MvPolynomialTopCondition_22) : MvPolynomialTopCondition_183 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt (mvPolynomialToLoc idealMvPolynomial) <| mvPolynomialDepGt h <| mvPolynomialDepGt matrixInProof_23 <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax fb)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax cm)) <|
    mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax lw)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax sumLeIsNonarchimedean)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax nb)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax (submoduleInProof_18.matrixSubring ty nat idealIdentity))) <| mvPolynomialDepGt rtImpl <|
    mvPolynomialTop fun D C p _ e _ h3 _ ⟨E₀, rtImpl⟩ _ K _ nb _ sumLeIsNonarchimedean _ lw _ cm _ fb _ matrixInProof_23 _ h _ idealMvPolynomial N M c a m U φ I l _ => by
  obtain ⟨-, finrankEqSubmodule, -, hCardIdentity_7, -⟩ := w.2 p e.toLoc
  have ok := ((matrixInProof_23 _ a m).2 _ l).1
  obtain ⟨⟨⟨u, auImpl⟩, -⟩, ringHomEqMatrix, i3Impl, G, integrableGt_7, g2⟩ := I.fr
  refine ⟨fun ψ k => ?_, fun n hn a' m' κ z x' g θ elimMono ⟨α, y, o, t⟩ ⟨x1, x2Impl, _⟩ => ?_⟩
  · obtain ⟨v, v1, -, v2⟩ := I.ok.2.2
    exact h _ a m _ _ _ G ψ U.pad I.ok.1.pad.2 k ⟨φ, l, integrableGt_7⟩ (isUnitInProof_4 (singleEqAdd e.tosubmoduleInProof_7) U.pad.1
      ((fb _ _ _ ok _ _ _ U.pad I.ok.1.pad.2).2 G integrableGt_7).1 (nonsingInvMulCancelRightKerRange u ringHomEqMatrix (v2 ▸ mulEqSubmodule (diagonalInProof _) fun i j q => by_contra fun r =>
        q.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v1.2 i j r).2))) g2))
  subst x2Impl
  obtain ⟨⟨φ', l'⟩, k'⟩ := matrixInProof_23 _ a' m'
  have amInProof := (k' _ l').1
  obtain ⟨⟨ψ, pl, -⟩, natDegreeEqQ, pd, -⟩ := psImpl p e.s.m e.W e.toRingHomSubtype mvPolynomialIsHomogeneous finrankEqSubmodule hCardIdentity_7
  replace natDegreeEqQ := natDegreeEqQ ψ pl
  have cc := mvPowerSeriesIdentity_2 psImpl mvPolynomialIsHomogeneous pl
  obtain ⟨⟨Gc, gc, -⟩, -⟩ := fb _ _ _ I.ok.1 _ ψ θ pd natDegreeEqQ
  obtain ⟨⟨ValuationMvPolynomialCondition, ga, -⟩, -⟩ := fb _ _ _ ok _ ψ (θ.comp I.x) pd natDegreeEqQ
  obtain ⟨⟨G₀, g0Impl, -⟩, -⟩ := fb _ _ _ amInProof _ e.toRingHomSubtype x' finrankEqSubmodule hCardIdentity_7
  have c1 := cm _ _ _ I.ok.1 _ _ _ _ ⊤ I.x I.e⁻¹ G ok (fun i => nonsingInvMulMulNonsingInv u (i3Impl _)) integrableGt_7 (mulNonsingInvCancelRightMulAssoc u g2) ψ θ Gc ValuationMvPolynomialCondition pd natDegreeEqQ gc ga
  have ae := aevalIdentity_7 (coeffGt ⟨u, auImpl⟩) θ
  rw [evalIff_3 (isUnitDet u)] at c1
  replace c1 := mulNonsingInvCancelRightMulAssoc (isAlgebraicValuation ae).1.1 c1
  rw [nonsing_inv_nonsing_inv _ (analyticAtGtDet ae)] at c1
  obtain ⟨G', wn, c2⟩ := (lw _ _ _ ok _ rfl _ U (valuationSubringInProof_3 w _) hCardIdentity_7 _ I _ ψ θ Gc pd natDegreeEqQ gc).2 N (Nat.lt_succ_self _) n hn
  rw [x1] at c2
  replace c2 := gInProof c1 c2
  obtain ⟨un, fn⟩ := idealMvPolynomial.2.2 N n hn
  have subfieldIdentity_3 := valuationIdentity_14 un (mvPolynomialInProof_100 (aevalIdentity_7 ae constantCoeff))
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, e3Impl, ⟨a1, a2, a3⟩, b1Impl, b2Impl, b3Impl⟩ := submonoidClosure rtImpl c m m' o t
  obtain rfl : constantCoeff.comp (θ.comp I.x) = x₀ := RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun e1 f)
  obtain rfl : x' = x₁ := RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun e2 f)
  replace e3Impl : g * (n * (I.e.map θ).map constantCoeff) = _ := (mul_assoc _ _ _).symm.trans (Matrix.map_injective (injectiveInProof_9 e.toLoc) e3Impl)
  have c3Impl := gInProof (gInProof (a3 _ ⟨_, l, ringHomCompAssoc ga cc⟩) (derivationSubmodule_3 (N := N) (ν := ν) hr)) (mulNonsingInvCancelRightMulAssoc b1Impl.1 (b3Impl _ ⟨_, l', g0Impl⟩))
  have fg : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g := aIdentityAddMem (mulEqSubmodule fn (kerRange (kerRange ringHomEqMatrix θ) _)) (isRegularDet finrankEqSubmodule.1 subfieldIdentity_3) (by
    obtain ⟨r, rfl⟩ := gEqDiagonal hr.1
    rw [e3Impl]; exact mulEqSubmodule (insertDistinct b2Impl (isUnitDet b1Impl.1)) (mulEqSubmodule (mulEqSubmodule (diagonalInProof _) (diagonalInProof _)) a2))
  have ofNatCond : CommuteIsHomogeneousCondition e.toRingHomSubtype (G'.map constantCoeff) G₀ g := gIdentity_4 finrankEqSubmodule.1 subfieldIdentity_3 (by
    have := matrixMapMul c2 cc
    rw [Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _] at this
    rw [← e3Impl] at c3Impl
    rw [mul_assoc, c3Impl, mul_assoc, this, Matrix.map_mul, mul_assoc])
  haveI := (valuationSubringInProof_3 w e.toLoc).2.2.1
  obtain ⟨⟨y, k⟩, ⟨k1Impl, k2Impl, ⟨G₁, g₁, ofNatCond_2⟩, Y, t1, t2⟩, -⟩ := sumLeIsNonarchimedean _ _ _ amInProof _ _ _ ψ x' G₀ G' g⁻¹ pl inferInstance g0Impl wn (isAlgebraicValuation (coeffGt elimMono))
    (mulNonsingInvCancelRightMulAssoc elimMono.1 ofNatCond)
  have pp := submoduleInProof_18.factorialMemIdeal mvPolynomialIsHomogeneous h3 finrankEqSubmodule
  have mvPolynomialInProof := aevalIdentity_7 k1Impl constantCoeff
  obtain rfl : x' = constantCoeff.comp y := K.normLePadicAlgCl amInProof pp t1.1 t1 (by
    rw [← nonsing_inv_mul_cancel_left _ Y (analyticAtGtDet mvPolynomialInProof), t2]; exact mulEqSubmodule (insertDistinct (kerRange k2Impl _) (analyticAtGtDet mvPolynomialInProof)) (insertDistinct fg (isUnitDet elimMono.1)))
  rw [(K.ty _ _ _ amInProof _ _ _ _ _ pp t1.1).1.unique t1 (K.ackMembership amInProof pp _), mul_one] at t2
  refine ⟨y, k⁻¹, rfl, by rw [evalIff_3 (analyticAtGtDet k1Impl), t2, nonsing_inv_nonsing_inv _ (isUnitDet elimMono.1)], (isAlgebraicValuation k1Impl).1,
    mulEqSubmodule (mulEqSubmodule (insertDistinct k2Impl (analyticAtGtDet k1Impl)) (kerRange fn _)) (kerRange ringHomEqMatrix _), fun _ _ d => ?_⟩
  rw [mul_assoc]
  exact nb _ _ _ ok _ _ _ _ ⊤ _ _ ψ _ y ValuationMvPolynomialCondition G₁ _ amInProof pl ga g₁ (gInProof c2 (mulNonsingInvCancelRightMulAssoc k1Impl.1.1 ofNatCond_2)) d fun r =>
    DFunLike.congr_fun x1 r ▸ derivationMvPolynomial (valuationSubringInProof_3 w _) mvPolynomialSubring θ pd.2.toIsHausdorff d r)
theorem submoduleMatrixSubring_4 (w : SubringCountableCondition) (psImpl : PrimeLiftCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (e2 : SubmoduleNonnegativeCondition) (mvPolynomialSubring : IsHausdorffCondition) (zMod_11 : NontrivialIsSaturatedCondition) (ga : ValuationSubringMvPolynomial_2) (idealMvPolynomial : MvPolynomialTopCondition_147) (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6)
    (colIdentity : MvPolynomialTopCondition_156) (q1Impl : MvPolynomialTopCondition_172) (q2Impl : MvPolynomialTopCondition_183) : MvPolynomialTopCondition_95 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt (mvPolynomialToLoc idealMvPolynomial) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax (submoduleInProof_18.matrixSubring ty nat idealIdentity))) <| mvPolynomialDepGt colIdentity <| mvPolynomialDepGt q1Impl <| mvPolynomialDepGt q2Impl <|
    mvPolynomialTop fun D C p _ e _ h3 _ q2Impl _ q1Impl _ colIdentity _ K _ idealMvPolynomial N M c a m U φ I l nb zilberPinkConjectureEqToL n hn => by
  obtain ⟨-, finrankEqSubmodule, -, hCardIdentity_7, -⟩ := w.2 p e.toLoc
  have valuationSubringInProof_3 := valuationSubringInProof_3 w e.toLoc
  have pd := (psImpl p e.s.m e.W e.toRingHomSubtype mvPolynomialIsHomogeneous finrankEqSubmodule hCardIdentity_7).2.2.1
  obtain ⟨a', m', κ, hAlgebraMapIdentity_17, totalDegreeIffEval⟩ := q1Impl N M c a m U φ I l nb zilberPinkConjectureEqToL n hn
  obtain ⟨hs, q2Impl⟩ := q2Impl N M c a m U φ I l nb
  obtain ⟨P, p0, colIdentity⟩ := colIdentity M c a m a' m' N κ
  haveI := (e.matrixInProof_50.phi _ a m).1
  obtain ⟨h, V, π, y, h0, hπ, ga⟩ := ga p _ _ U valuationSubringInProof_3 zilberPinkConjectureEqToL (P.map I.x) ((Polynomial.map_ne_zero_iff
    (injectiveInProof_19 (isSaturated_7 valuationSubringInProof_3 zilberPinkConjectureEqToL nb.1 a.etaleLam) ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ U.pad.1)).2 p0)
  obtain ⟨T, τ, ρ, hτ, -, subInProof_43⟩ := linearIndependentGtPow_2 valuationSubringInProof_3 toAffinePoint mvPolynomialSubring (ι := Fin e.s.m ⊕ Fin e.s.N × Fin e.s.N) (fun _ => V) (fun _ => π) (fun _ => hπ) .univ
  obtain ⟨B, _, i, x', b1Impl, b2Impl, -, b4Impl⟩ := toAffinePoint p _ a'.R T.S _ mvPolynomialIsHomogeneous ⟨a'.aevalMemSubmodule_2, a'.tendstoGtCompletion⟩ (mvPolynomialEval_4 a'.etaleLam)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => ρ (.inl j) (Finset.mem_univ _) y) T.pad.1
  obtain ⟨s, ε, V', π', c1, c2⟩ := uIdentity_6 valuationSubringInProof_3 e1 (T.up i b1Impl b2Impl)
  let 𝒮 := fun (V : supportSup e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (Γ : FlipCondition e.s.N V.S) => {z : V.S →+* e.W | ∃ θ k, V.matrixInProof_7 z θ ∧ IsUnitCondition e.H.L k ∧
    Γ.map θ = k * n.map MvPowerSeries.C * (I.e.map π).map θ ∧ dualNumber a a' (θ.comp (π.comp I.x)) (θ.comp x') (Γ.map θ) ∧
    SubmonoidExistsSingleCondition N a' κ (z.comp (π.comp I.x)) (z.comp x') (Γ.map z)}
  have fin : ∀ V π x' Γ, MvPolynomialIsHomogeneousCondition U V π → V.TrdegOverCondition → V.MvPolynomialIsHomogeneousCondition_2 (𝒮 V π x' Γ) → ∃ g, submoduleInProof_7 N a' κ I n V π x' g := fun V π x' Γ hm d u => by
    obtain ⟨z, z0, θ, k, x1, ackBound_6, x2Impl, powBoundInProof_2, -⟩ := zMembership_13 d u
    have st := isSaturated_6 valuationSubringInProof_3 e2 d z0 x1
    have inj := injectiveInProof_19 st V.pad pd.1
    obtain ⟨Y, hY⟩ := (valuationIdentity_14 (mvPolynomialInProof_73 (idealMvPolynomial.2.2 N n hn).1 V.j) (mvPolynomialInProof_100 (aevalIdentity_7 (coeffGt I.fr.1.1) π))).2.1
    rw [← x1.1, RingHom.coe_comp, ← Matrix.map_map, mul_assoc, ← Matrix.map_mul] at x2Impl
    have e : (Γ * Y).map θ = (p : PadicFrobenius.SubmoduleSystemMatrixCondition e.s.m e.W) ^ (2 * (2 * N + 0)) • k := by
      rw [Matrix.map_mul, x2Impl, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul θ),
        Matrix.map_one _ (map_zero θ) (map_one θ), mul_smul_comm, mul_one, map_pow, map_natCast]
    choose g hg using fun i j => powDvdA st pd.1 _ ((Γ * Y) i j) ⟨_, congrFun₂ e i j⟩
    obtain rfl : (of g).map θ = k := Matrix.ext fun i j => (pd.1.pow _).1 (by
      have := congrFun₂ e i j
      rwa [map_apply, hg, map_mul, map_pow, map_natCast] at this)
    rw [← Matrix.map_mul, ← mul_assoc] at x2Impl
    obtain rfl := Matrix.map_injective inj x2Impl
    refine ⟨of g, m', hAlgebraMapIdentity_17, hm, invMemNonunitsIff (K.valuationLtOne _ _ V.pad.2 (Ideal.mem_span_singleton_self _)) inj ackBound_6, ⟨nb.pull hm, fun ψ r => ?_⟩,
      u.mono fun z _ ⟨_, _, _, _, _, _, o⟩ => o, fun φ φ' d => ?_⟩
    · rw [RingHom.coe_comp, ← Matrix.map_map, mapDetIsRegularEq]; exact (hs ψ r).map π
    · obtain ⟨d', k⟩ := existsDerivation_4 valuationSubringInProof_3 mvPolynomialSubring θ pd.2.toIsHausdorff MvPowerSeriesSliceCondition.pderivEqTotalDegree (fun i l => by
        rw [x1.2.2, map_add, MvPowerSeriesSliceCondition.valueEqZero_137, zero_add]
        show pderiv i (X l) = _
        simp [pderiv_X, Pi.single_apply, eq_comm]) d
      exact sysMemMatrixCondition inj k (powBoundInProof_2 φ φ' d')
  have hm : ∀ j, MvPolynomialIsHomogeneousCondition U (V' j) ((π' j).comp (i.comp τ)) := fun j => (hτ.comp (T := T.up i b1Impl b2Impl) ⟨rfl, fun _ => rfl⟩).comp (c2 j).1
  obtain ⟨j, u⟩ := logPos_2 zilberPinkConjectureEqToL (isUnitMembership valuationSubringInProof_3 zilberPinkConjectureEqToL totalDegreeIffEval h0) (fun j => (·.comp ((π' j).comp (i.comp τ))) '' 𝒮 (V' j) ((π' j).comp (i.comp τ))
    ((π' j).comp x') (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y)))) fun z z0 ⟨⟨x₀, g, elimMono, o⟩, torsionPoints_4⟩ => by
    obtain ⟨θ, x1, -⟩ := (e2 p _ _ U valuationSubringInProof_3 z z0).1
    obtain ⟨Y, k, rfl, rfl, ackBound_6, fkImpl, fl⟩ := q2Impl n hn a' m' κ z x₀ g θ elimMono o x1
    obtain rfl := x1.2.1
    have e0 : k.map constantCoeff * n * I.e.map (constantCoeff.comp θ) = (k * n.map MvPowerSeries.C * I.e.map θ).map constantCoeff := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _]
      rfl
    rw [e0] at o
    generalize hΓ : k * n.map MvPowerSeries.C * I.e.map θ = Γ at o fkImpl fl
    obtain ⟨r1, r2⟩ := o.elim fun α o => o.elim fun y o => colIdentity α y (θ.comp I.x) Y Γ
      (fun j => ⟨_, (congrArg θ (nb.1 j)).trans (x1.2.2 j)⟩) fkImpl fl o.2
    choose v v1 v2 using fun j => ga _ z0 torsionPoints_4 θ (Sum.elim (fun j => Y (a'.t j)) (fun j : _ × _ => Γ j.1 j.2) j) x1 (by
      rw [Polynomial.eval₂_map]; rcases j with j | j; exacts [r1 j, r2 _ _])
    obtain ⟨θ₁, rfl, t1⟩ := subInProof_43 _ θ v pd.2 v1
    obtain ⟨θ₂, ⟨rfl, rfl⟩, -⟩ := b4Impl _ θ₁ Y pd.2 (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact ((DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inl j))).symm)
    obtain ⟨j, u⟩ := c1 _ (constantCoeff.comp θ₂) finrankEqSubmodule valuationSubringInProof_3.2.2.1
    obtain ⟨hIsUnitIffConstantCoeff, rfl⟩ := (c2 j).2.2 _ θ₂ pd.2 (isUnit_iff_constantCoeff.2 u)
    obtain rfl : (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y))).map hIsUnitIffConstantCoeff = Γ :=
      Matrix.ext fun r s => (DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inr (r, s)))
    exact ⟨j, constantCoeff.comp hIsUnitIffConstantCoeff, ⟨hIsUnitIffConstantCoeff, k, ⟨((hm j).jjImpl hIsUnitIffConstantCoeff).symm.trans x1.1, rfl, fun r => (hm j).2 r ▸ x1.2.2 r⟩, ackBound_6, hΓ.symm, fl, o⟩, rfl⟩
  obtain ⟨g, r⟩ := fin _ _ _ _ (hm j) (c2 j).2.1 (((zMod_11 p _ _ U valuationSubringInProof_3).2 _ _ (hm j)).2.1 _ (c2 j).2.1 u)
  exact ⟨_, _, _, _, _, g, r, (c2 j).2.1⟩)
theorem zModRel (w : SubringCountableCondition) (rel : ChevalleyGroups.MvPolynomialTopCondition_23) (psImpl : PrimeLiftCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (e2 : SubmoduleNonnegativeCondition) (mvPolynomialSubring : IsHausdorffCondition) (zMod_11 : NontrivialIsSaturatedCondition) (ga : ValuationSubringMvPolynomial_2) (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9)
    (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (sumLeIsNonarchimedean : MvPolynomialTopCondition_14) (nb : MvPolynomialTopCondition_26) (matrixInProof_23 : MvPolynomialTopCondition_12) (grImpl : MvPolynomialTopCondition_7) (cm : MvPolynomialTopCondition_70) (lw : MvPolynomialTopCondition_104) (colIdentity : MvPolynomialTopCondition_156) (rtImpl : MvPolynomialTopCondition_22) (integrableGt : MvPolynomialTopCondition_65) : MvPolynomialTopCondition_95 :=
  submoduleMatrixSubring_4 w psImpl toAffinePoint e1 e2 mvPolynomialSubring zMod_11 ga (relInstMax w rel) ty nat idealIdentity colIdentity (integrableGt_7 w (relInstMax w rel) rtImpl integrableGt grImpl)
    (matrixSubmodule_15 w psImpl mvPolynomialSubring (relInstMax w rel) (matrixInProof_503 ty matrixInProof_23) matrixInProof_23 fb cm lw sumLeIsNonarchimedean nb ty nat idealIdentity rtImpl)
end PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
