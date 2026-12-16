import P.PadicFrobeniusMethod.WeightSupportedMatrices.Trans
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.SelGrp
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTopCondition4
import P.PadicFrobeniusMethod.EffectiveInputBounds.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices K A MvPowerSeries
open matrixInProof_3 (EtaleCoordinates)
section
variable {n l p : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : FlipCondition n A}
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q : Pt e} {η : FlipCondition D.n (expAevalIdentity p)} {Λ : ChevalleyGroups.LtImpl e.l}
  {c c' : EtaleCoordinates e.w C e.s 3} {h h' b b' g : FlipCondition e.s.N e.K} {k k' : FlipCondition e.s.N ℂ} {G G' j : FlipCondition e.s.N e.W} {Y : FlipCondition e.s.N e.w.V}
variable (E : ackIterateSuccApply e)
include E
omit E
variable (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) (elimBound : SubringCountableCondition) (red : MvPolynomialTopCondition_5)
include ty nat idealIdentity fb auImpl elimBound red
theorem natIdealIdentity_3 : MvPolynomialTopCondition_11 := fun D C g s => (mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D C g s).instMaxInProof fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := existsRelativeInequalityAtToLoc n
    refine ⟨resInProof_10 (powBoundCoprimeMatrix E.submoduleSubgroup n.1) ((E.mulIdentity_493 (subalgebraSubring u.1) t).2.symm ▸ v) u (t.symm E.v K (subalgebraSubring u.1)), fun S w => w.elim (E.trans n) (subringInProof_140 n),
      fun η i => ?_, fun g => resInProof_10 (powEqFinrankIdentity n.1 g).2 (by rw [mul_assoc]; exact relativeInequalityAtFinrank u g) (relativeInequalityAtFinrank v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.valuationStrictBound n w
      exact resInProof_10 (E.comapInProof_2 P Q n.1 η (subgroupZModMembership i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.existsMatrixPts n a'
    obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := (E.hk P c _ _ a 1 oneMembership_2).2 _ _ _ ((hk1Impl P).symm ▸ w)
    have r : h⁻¹ * h' * (comapIffValuation e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← hValuationSubringGtPowerSeries, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := aIdentityAddMem j2Impl (analyticAtGtDet (E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) (adjoinEqTop_4 j1Impl)).1).isRegular
      (inv_eq_right_inv r ▸ insertDistinct f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.normLePadicAlgCl E.v K (subalgebraSubring w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact coprimeMatrix_2 E.submoduleSubgroup w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.toSubmoduleInProof_3 m
  have u := m.2.1
  have o := subalgebraSubring u.1
  have d := fun {g} (m : g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring e.K)) => analyticAtGtDet (E.subgroupEquiv_2 e.W.subtype m).1
  refine ⟨resInProof_10 ?_ (by rwa [map_one, mul_one]) u (.reflImpl E.v K o _), (E.subInProof m).elim fun j w => ⟨_, E.subInProof_6.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => continuousMultilinearMap.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact relativeInequalityAtFinrank u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := mulMemExistsSingle_2 u
    exact polynomialIdentityEqIdeal (coprimeMatrix w) (coprimeMatrix w) k (intermediateFieldFrame.reflImpl (subringMatrix_2 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, j1Impl, w⟩ := E.uEqSubalgebra m i w
    exact ⟨_, w.mk, _, E.subInProof_6.2 ⟨j, j1Impl, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = starIdentity_4 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.subgroupEquiv_2 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.toSubmoduleInProof_3 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, j1Impl, F, Y, y1Impl, w, t, q⟩ := E.mvPolynomialNeAeval m m' n.1
      obtain rfl : h = h' * padicIntDistinct e j * padicIntDistinct e Y := injectiveMatrix_2 ((E.uniformPoints_7 n u w.2.1 t).trans (map_mul (matrixInProof_23 e) _ (padicIntDistinct e Y)).symm)
      have s := differentiableAtEqToP w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.subgroupEquiv_2 (.id _) (mul_mem j1Impl y1Impl)
      exact ⟨(E.overEqLift m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.subInProof_6.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (analyticAtGtDet i.1), map_one, mul_one]⟩
    obtain ⟨z, j, j1Impl, F, Y, y1Impl, w, t, -⟩ := E.mvPolynomialNeAeval m m' r
    have i := mul_mem w.1 ((E.subgroupEquiv_2 (.id _) y1Impl).2.2 e.W.subtype)
    have s : ∀ g, matrixInProof_23 e g * matrixInProof_23 e (h' * padicIntDistinct e j) * comapIffValuation e (Y.map e.ι) = matrixInProof_23 e (g * (h' * padicIntDistinct e j * padicIntDistinct e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (padicIntDistinct e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.subgroupEquiv_2 e.W.subtype i).2.1, resInProof_10 (powEqFinrankIdentity r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (relativeInequalityAtFinrank w.2.1 _) t⟩, fun g n => by
        rw [injectiveMatrix_2 ((E.uniformPoints_7 n.2 u (relativeInequalityAtFinrank w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.idealIdentity E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 t.valuationStrictBound_2) (matrixInProof_23 e h * comapIffValuation e Y⁻¹)
  refine ⟨Q, c, x', _, resInProof_10 r ((E.mulIdentity_493 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = matrixInProof_23 e h * comapIffValuation e Y⁻¹ * comapIffValuation e Y from (E.mulIdentity_493 o t).1.symm, mul_assoc _ (comapIffValuation e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.subgroupEquiv_2 e.W.subtype m.1).1.1.1.map (matrixInProof_23 e)).mul ((isAlgebraicValuation (t.subgroupEquiv_2 E.v K o).1).1.1.map (comapIffValuation e))))]⟩
theorem natIdealIdentity_6 (algebIdentityImp : MvPolynomialTopCondition_118) (bothIdealIdentity : MvPolynomialTopCondition_14) : MvPolynomialTopCondition_71 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c2, -, h2⟩ := algebIdentityImp _ _ g.H g.hH.1
  obtain ⟨c3Impl, -, h3⟩ := bothIdealIdentity _ _ g.H g.hH.1
  refine ⟨c1 + c2 + c3Impl, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, mvPolynomialInProof, rfl⟩ i ⟨j, j0Impl, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, maxLeMaxRightMap, modelInProof⟩ := E.toSubmoduleInProof_3 m
  obtain ⟨k, k1Impl, rfl⟩ := E.subInProof_6.1 mvPolynomialInProof
  obtain ⟨j, j1Impl, rfl⟩ := E.subInProof_6.1 j0Impl
  have w := elimBound.2 p e.toLoc
  have ackBound_6 := (E.subgroupEquiv_2 (.id _) k1Impl).1
  have evalFderiv := (E.subgroupEquiv_2 (.id _) j1Impl).1
  obtain ⟨n, a, o, finrankEqSubmodule, polynomialInProof, g0Impl⟩ := h2 Λ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ e.toRingHomSubtype _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, isAlgebraicValuation evalFderiv, rfl⟩
  have cm : CommuteIsHomogeneousCondition e.toRingHomSubtype (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.overEqLift m1 modelInProof).1.mul_left_cancel (show _ * padicIntDistinct e _ = _ * padicIntDistinct e _ by
      rw [g0Impl, map_mul, ← mul_assoc, modelInProof, map_mul, show padicIntDistinct e (k.map e.toRingHomSubtype) = starIdentity_4 e (padicIntDistinct e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (analyticAtGtDet (E.subgroupEquiv_2 e.W.subtype i).1), mul_assoc (h * padicIntDistinct e k),
        show (h * padicIntDistinct e k)⁻¹ * b * starIdentity_4 e (h * padicIntDistinct e k) = _ from q, map_mul, show padicIntDistinct e (derivationSubmodule p e.H e.μ e.W) = _ from derivationSubmoduleIdentity _,
        mul_assoc (h * padicIntDistinct e k), mul_assoc (padicIntDistinct e j), ← mul_assoc (e.H.finrankEqSubmodule _ _), (powIdentity_141 (eNNRealLeMul e.tosubmoduleInProof_7) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (analyticAtGtDet evalFderiv), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, f3Impl, f4⟩, Y, y, f5⟩, -⟩ := h3 ⊤ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ _ _ (subalgebraSubring u.1) _ n e.toRingHomSubtype a.φ x G a.G k⁻¹ finrankEqSubmodule
    (E.valuationBound ▸ inferInstance) maxLeMaxRightMap (o.wn.imp fun _ t => ⟨adjoinEqTop_5 t.1, t.2⟩) (isAlgebraicValuation ackBound_6) (mulNonsingInvCancelRightMulAssoc cm (analyticAtGtDet ackBound_6))
  obtain ⟨Q, r, v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 (E.t y).valuationStrictBound_2) (matrixInProof_23 e (h * padicIntDistinct e k) * matrixInProof_23 e (padicIntDistinct e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(polynomialInProof i).1, finrankEqSubmodule.2.2.1 i⟩, finrankEqSubmodule.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, natDegreeEqQ u.1, f3Impl, f4⟩, _, i, Q, resInProof_10 r (by
    rwa [show comapIffValuation e (Y.map e.ι) = matrixInProof_23 e (padicIntDistinct e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from f5, mul_assoc, ← map_mul, mul_nonsing_inv _ (analyticAtGtDet ackBound_6), map_one, mul_one]) v (E.t y), v⟩, rfl⟩
theorem natIdealIdentity_7 (matrixMulVec : MvPolynomialTopCondition_26) : MvPolynomialTopCondition_101 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c2, -, h2⟩ := matrixMulVec _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, polynomialInProof, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, f3Impl, f4⟩, h, i, P, finrankEqProd, u⟩ Z ρ z cardIdentity_2 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := elimBound.2 p e.toLoc
  have ackBound_6 : DerivationSubmoduleDiagonalCondition e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, valuationLtOne_3, minpolyIdentity, t, fl⟩ := T.idealIdentity E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (cardIdentity_2 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.transitionMapImpl E.v (E.K ⊤) (subalgebraSubring u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (subalgebraSubring u.1) fun i =>
    h2 Λ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ _ a o _ _ _ _ ⊤ n e.toRingHomSubtype a.φ (.id _) F a.G G _ (phiReplace e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (polynomialInProof i).2, pc⟩ ⟨1, K.ackMembership o (factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup o.pad.1) a.φ, (one_mul _).symm⟩ f3Impl
      (mulNonsingInvCancelRightMulAssoc f4 (analyticAtGtDet ackBound_6)) _ (supportEqUpdate o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 t'.valuationStrictBound_2) (matrixInProof_23 e h * comapIffValuation e Y⁻¹ * comapIffValuation e (κ.map ev))
  have n' : subringInProof_13 Q U := E.trans finrankEqProd (resInProof_10 r (by
    rw [evalIff_3 (analyticAtGtDet ackBound_6), evalIff_3 (analyticAtGtDet ackBound_6)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (analyticAtGtDet (aevalIdentity_7 ackBound_6 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 ackBound_6 ev)), map_mul, ← mul_assoc, (E.mulIdentity_493 o t).1]) v t')
  obtain ⟨y, b, F', s, cardFactorial, -⟩ := mulMemExistsSingle_2 v
  obtain ⟨_, subalgebraAutSubmoduleMatrix, isUnitMemMaximalIdeal⟩ := E.G
  have ay := t.subgroupEquiv_2 E.v K o
  have gi := mul_mem ((E.subgroupEquiv_2 e.W.subtype i).2.2 e.K.subtype) ((E.subgroupEquiv_2 e.ι (E.subgroupEquiv_2 e.ι (subalgebraAutSubmoduleMatrix.isOpenMemTarget (map_natCast e.ι _ ▸ isUnitMemMaximalIdeal.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have iffIdealMemSpanSingleton : distLeAdd I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (minpolyIdentity f)
  refine ⟨_, ev, _, cardFactorial, subringInProof_140 n' s, ⟨(subringInProof_140 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (valuationEqOne_3 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, relativeInequalityAtIff v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.etaleLam _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => subSelfZeroMem _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using iffIdealMemSpanSingleton (.C (constantCoeff f)), fun j => by
        simp [(polynomialInProof j).1]⟩ ⟨subSelfZeroMem _, fun _ => rfl⟩) (.C x)
  · refine (rootsIffNatDegree.1 (by simpa using Ideal.mem_span_singleton.1 (minpolyIdentity (X j)))).trans (valuationLtOne_3.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ cardIdentity_2 i)
    rw [u, valuationLePow_4]
    exact r1
  rwa [show e.C h = matrixInProof_23 e h * comapIffValuation e Y⁻¹ * comapIffValuation e Y from (E.mulIdentity_493 o t).1.symm, mul_assoc _ (comapIffValuation e Y),
    nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) gi).1)]
end PureShimura.PadicFrobenius.submoduleInProof_18
