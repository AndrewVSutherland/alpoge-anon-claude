import P.TranscendenceValuations.CurveOrbitPoints.CenterInvariant
import P.TranscendenceValuations.CurveOrbitPoints.Restrict
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CharZeroSubmoduleCondition
open MvPolynomial IntermediateField FunctionFieldHeights Matrix ProjectiveDynamics.CurveOrbitUltraproduct ProjectiveDynamics.W
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition CharZeroValuationSubringCondition_3 Lift MvPolynomialAevalCondition IsAlgClosedCharZeroCondition_4 PolynomialDifferentiableCondition)
noncomputable section

theorem matrixIdentity_3 {κ W : Type} [Field κ] [Field W] [Algebra κ W] {Ψ : W →ₐ[κ] W} {w y : Fin 2 → W} {c : W} (c0 : c ≠ 0)
    (h : Ψ ∘ w = c • y) : Ψ (w 0 / w 1) = y 0 / y 1 :=
  (map_div₀ Ψ _ _).trans ((congrArg₂ (· / ·) (congrFun h 0) (congrFun h 1)).trans (mul_div_mul_left _ _ c0))

theorem baseRoot : PullCondition_10 := by
  intro _ aevalDistinct_2 bijectiveIdentity base distIdentity_6 root κ Ω _ _ _ _ _ _ f d2 kt subfieldInProof_130 b m ι q φ n proveClosedDistanceConstraints g ⟨M₀, h0, h3⟩
  haveI := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  haveI := nontrivialTensorProduct g.proveClosedDistanceConstraints
  choose φ' hφ using fun j => finitePlaceLeInfinitePlace (φ j) (g.subfieldIdentity_2 j)
  obtain rfl := _root_.funext hφ
  obtain ⟨W, _, _, _, w, hw⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := Ω) (ι := Fin 2) Ideal.isPrime_bot
  replace hw : AlgebraicIndependent Ω w := (RingHom.injective_iff_ker_eq_bot _).2 hw
  letI : Algebra κ W := ((algebraMap Ω W).comp (algebraMap κ Ω)).toAlgebra
  haveI : IsScalarTower κ Ω W := .of_algebraMap_eq' rfl
  haveI := charZero_of_injective_algebraMap (algebraMap Ω W).injective
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → W, t = (natDegreeNeEval M₀ h0).eNNRealIdentity w := ⟨_, rfl⟩
  have it : AlgebraicIndependent Ω t := ht ▸ algebraicIndependent_8 _ hw
  have K := centerInvariant aevalDistinct_2 subfieldInProof_130.subtype g.chartAtEqFderiv h0 h3 hw ht
  have p0 := (g.chartAtEqFderiv.pr 0).2
  have mem : SubalgebraCondition f b (map (algebraMap Ω W) (q 0)) := subalgebraCondition_6 (aevalDistinctStepGt aevalDistinct_2 (IsScalarTower.toAlgHom κ Ω W) g.chartAtEqFderiv)
  have ev : eval (mvPolynomialEqAeval (ι 0) t) (map (algebraMap Ω W) (q 0)) = 0 :=
    (eval_map _ _ _).trans ((aevalIdentity_82 t _).symm.trans (by rw [p0.on, map_zero]))
  have ixImpl : AlgebraicIndependent κ (mvPolynomialEqAeval (ι 0) t) := algebraicIndependent_iff.2 fun G e => g.gen G (polynomialDvdP p0
    (it.eq_zero_of_aeval_eq_zero _ ((aevalIdentity_82 t _).trans ((aeval_map_algebraMap Ω _ G).trans e))))
  have pxImpl : ∀ (L : Type) [Field L] [Algebra Ω L] (s : Fin 2 → L), mvPolynomialEqAeval (fun i => (natDegreeNeEval M₀ h0).pull (ι 0 i)) s =
    mvPolynomialEqAeval (ι 0) ((natDegreeNeEval M₀ h0).eNNRealIdentity s) := fun L _ _ s => _root_.funext fun i => (natDegreeNeEval M₀ h0).aevalIdentity_22 s _
  have co := fun l Ψ a ψ c => arithmeticActionIdentity_3 (f := f) (l := l) (Ψ := Ψ) (ψ := ψ) (c := c)
    (fun i => (natDegreeNeEval M₀ h0).pullIsHomogeneous (p0.hom.1 i)) (Nat.mul_pos one_pos p0.aIdentity) hw a
  rw [pxImpl, ← ht] at co
  generalize mvPolynomialEqAeval (ι 0) t = x at K ev ixImpl co
  generalize map (algebraMap Ω W) (q 0) = Q at K mem ev
  obtain ⟨Φ, hΦ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (k := κ) (y := x) (y' := f.eNNRealIdentity x) (((RingHom.injective_iff_ker_eq_bot _).1 ixImpl).trans
    ((RingHom.injective_iff_ker_eq_bot _).1 (algebraicIndependent_8 f ixImpl)).symm)
  have am : ∀ (σ : W →ₐ[κ] W) (G : EncPrimrecCondition κ 2), σ ∘ G.eNNRealIdentity x = G.eNNRealIdentity (σ ∘ x) := fun σ G =>
    _root_.funext fun _ => comp_aeval_apply _ _ _
  have finrankEqSubmodule : ∀ l, ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) ∘ x = (f.pow l).eNNRealIdentity x := fun l => by
    induction l with
    | zero => exact (f.powIdentity_22 0 x).symm
    | succ l ih => rw [EncPrimrecCondition.addEqPullDPos_2, EncPrimrecCondition.pullDPosIdentity, ← ih, ← am, ← hΦ, pow_succ]; rfl
  obtain ⟨w1Impl, w2Impl⟩ := bijectiveIdentity κ W f d2 b x ixImpl
  obtain ⟨l, analyticAtInProof, hl⟩ := w2Impl Φ (congrFun hΦ) Φ.bijective
  have hx := finrankEqSubmodule l
  have hq : Q ∣ up W (f.pow l) (aevalEquivEqMinpoly _ Q) := (hl Q mem ev).1
  generalize ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) = Ψ at hx hq
  have x0 := ixImpl.ne_zero 0
  obtain ⟨U, fin, K0⟩ := K 0
  replace K0 := fun (σ : W →ₐ[κ] W) (h : ∀ a ∈ totalDegreeEqAeval x ∪ prodGt Q, σ a = a) => K0 σ (σ (x 0) / x 0)
    (div_ne_zero ((_root_.map_ne_zero σ).2 x0) x0) (_root_.funext fun i => by
      rw [f.powIdentity_22, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
        ← h _ (.inl ⟨i, 0, rfl⟩), ← map_mul, mul_div_cancel₀ _ x0]; rfl)
    ((cNeMul_2 σ mem.1.ne_zero fun c e => h c (.inr e)).elim fun c e => by rw [onePointIdentity_2, e.2]; exact dvd_mul_left _ _)
  have auImpl : w 0 / w 1 ∈ isAlgClosedIsLocalRing κ (totalDegreeEqAeval x) := mBound_2 (Set.union_subset (sInclusion _) fun c e => closureIffIsAlgebraic.2 ((w1Impl Q mem ev).1 c e))
    (closureIffIsAlgebraic.2 (isAlgebraicInProof_40 (fin.subset (by
      rintro _ ⟨σ, rfl⟩
      exact (K0 (σ.restrictScalars κ).toAlgHom fun c e => σ.commutes ⟨c, subset_adjoin _ _ e⟩).1))))
  obtain ⟨-, carrierInProof_13, -, c₀, z₀, k₀⟩ := K0 (.id κ W) fun _ _ => rfl
  obtain ⟨_, -, K1⟩ := K l
  obtain ⟨-, carrierInProof_14, d₁, c₁, z₁, k₁⟩ := K1 Ψ 1 one_ne_zero (hx.trans (one_smul _ _).symm) hq
  obtain ⟨_, -, K2⟩ := K (l + l)
  obtain ⟨-, hOneNeZero, -, c₂, z₂, k₂⟩ := K2 (Ψ.comp Ψ) 1 one_ne_zero (by
    rw [one_smul, EncPrimrecCondition.addEqPullDPos, EncPrimrecCondition.pullDPosIdentity, ← hx, ← am, ← hx]; rfl) (by
    have := map_dvd (aevalEquivEqMinpoly Ψ) hq
    rw [mapBindMvPolynomialEq, MvPolynomial.map_map] at this
    rw [EncPrimrecCondition.addEqPullDPos, pullDPosIdentity_2]
    exact hq.trans (map_dvd _ this))
  have dl : 2 ≤ (f.pow l).d := f.powIdentity_24 l ▸ d2.trans (Nat.le_self_pow analyticAtInProof.ne' _)
  have submoduleInProof_36 : Transcendental κ (w 0 / w 1) := (matrixInProof_96 hw).of_tower_top κ
  obtain ⟨L, _, _, _, j, x, ψ, rfl, li, hj, sj⟩ := restrictImpl (f.pow l) ixImpl hx
  obtain ⟨u, hu⟩ := sj (mBound_2 (rangeInclusion_5 _) auImpl)
  have hInjectiveIffKerEqBot : u ∈ isAlgClosedIsLocalRing κ (totalDegreeEqAeval x) := (closedIffMvPolynomial j).1 (by rwa [mapDivEq, hu])
  have isTranscendenceBasisInProof_34 : Transcendental κ u := fun h => submoduleInProof_36 (hu ▸ h.algHom j)
  by_cases h : ψ u ∈ isAlgClosedIsLocalRing κ {u}
  · obtain ⟨θ, c, e1, e2⟩ := valuationBound_5 (κ := κ) hw ((natDegreeNeEval M₀ h0).pullDPos (ofRealIdentity_4 subfieldInProof_130.subtype carrierInProof_14)) (by
      have := (closedIffMvPolynomial j).2 h
      rwa [Set.image_singleton, hj, hu, matrixIdentity_3 z₁ k₁, ht, ← EncPrimrecCondition.pullDPosIdentity] at this)
    obtain ⟨R, r1, r2, addBound⟩ := co l Ψ hx θ (c / c₁) (by
      rw [e2, k₁, EncPrimrecCondition.pullDPosIdentity, ← ht, smul_smul, div_mul_cancel₀ _ z₁]) analyticAtInProof (dl.trans_eq (e1.trans ((one_mul _).trans d₁)).symm)
      fun y => by
        rw [← hu, baseIffEval, baseIffEval]
        exact base κ L (f.pow l) dl x ψ u ⟨li, closureIffIsAlgebraic.1 hInjectiveIffKerEqBot, isTranscendenceBasisInProof_34, closureIffIsAlgebraic.1 h⟩ y
    have z := g.fx l θ R M₀⁻¹ r1 (isUnit_nonsing_inv_det _ h0.isUnit).ne_zero fun s => by
      have := r2 (M₀⁻¹ *ᵥ s)
      rwa [pxImpl, evalIdentityAddSubmonoidEq, mulVec_mulVec, mul_nonsing_inv _ h0.isUnit, one_mulVec] at this
    exact (notBase submoduleInProof_36 (mBound_2 (rangeInclusion_5 _) auImpl) fun y => addBound y fun s P hP => by rw [z P hP, map_zero]).elim
  have x0 := li.ind.ne_zero 0
  refine root κ _ kt f.d _ l f.F (f.pow l).F proveClosedDistanceConstraints ⟨d2, f.hom, f.hYEqZero⟩ analyticAtInProof (_root_.funext (f.powIdentity_22 l))
    (distIdentity_6 κ _ (Fin 2) L kt _ _ x ψ ![ψ u, u] proveClosedDistanceConstraints ⟨dl, (f.pow l).hom, (f.pow l).hYEqZero⟩ li (fun r hr => ?_)
      (cardEqMinpoly j (pts it subfieldInProof_130.subtype g.pts ?_)))
  · rw [range_cons, range_cons_empty, Set.singleton_union]
    refine closureIffIsAlgebraic.1 (starIdentity (mt emptyIffIsAlgebraic.1 isTranscendenceBasisInProof_34) h (Set.Subset.trans ?_ (mBound_2 (closureInclusion x0))))
    rintro _ (rfl | rfl | rfl)
    exacts [sInclusion _ hr, mBound_2 (subsetAdjoinXIdentitySubset (f.pow l) x0) (by
      have := (closedIffMvPolynomial ψ).2 hInjectiveIffKerEqBot
      rwa [mapDivEq, show ψ ∘ x = (f.pow l).eNNRealIdentity x from _root_.funext li.app] at this), hInjectiveIffKerEqBot]
  · have e1 : j (ψ u) = _ := (hj u).trans ((congrArg Ψ hu).trans (matrixIdentity_3 z₁ k₁))
    exact Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨carrierInProof_14, e1⟩, carrierInProof_13, hu.trans (matrixIdentity_3 z₀ k₀)⟩, Fin.forall_fin_two.2
      ⟨⟨hOneNeZero, (hj _).trans ((congrArg Ψ ((hj u).trans (congrArg Ψ hu))).trans (matrixIdentity_3 z₂ k₂))⟩, carrierInProof_14, e1⟩⟩

end
end ProjectiveDynamics.CharZeroSubmoduleCondition
