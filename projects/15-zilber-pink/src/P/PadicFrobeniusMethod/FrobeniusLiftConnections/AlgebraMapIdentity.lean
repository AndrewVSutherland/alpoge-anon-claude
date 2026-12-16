import P.PadicFrobeniusMethod.FrobeniusLiftConnections.OverEqLift
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.EqZeroIffDvdResidue

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusLifts
open Matrix Filter PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}

theorem freeAlgebraLePow : ValuationConditionSubCondition := fun p _ _ _ _ _ _ _ _ _ V _ hp pa P pV singleMembership _ etaleLam n d u =>
  have := pa.2
  rangeMembership_2 hp pa.1 P (fun c => pV.ne (by simpa using (V.valuation_eq_one_iff _).1 c)) singleMembership etaleLam n d u
theorem isUnitIffIsUnitDetOfMulEqOne (G : TwoFamGenSymData H μ S) (i : Function.Injective η) {g : FlipCondition n R} (a : DerivationSubmoduleDiagonalCondition H Λ (g.map η)) : DerivationSubmoduleDiagonalCondition H Λ g := by
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (.of_mul_eq_one g.det (i ?_)), fun x => Matrix.map_injective i ?_⟩,
    fun r c e => a.2 r c ((map_ne_zero_iff _ i).2 e)⟩
  · have := congrArg (fun M => (M * g.map η).det) (mulIdentity_338 a)
    simp only [nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet a), det_mul, det_transpose] at this
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
    exact G.k.mul_left_cancel (by linear_combination this)
  · simpa only [Matrix.map_mul, ← algebraMapIdentity_2, ← ringHomMapMulVecEq] using a.1.2 (η ∘ x)
theorem submoduleInProof_438 (G : TwoFamGenSymData H μ S) (r : IsRegular (p : S)) (sat : ∀ z, (p : S) ∣ η z → (p : R) ∣ z) (i : Function.Injective η)
    {M : FlipCondition n R} (a : submoduleInProof_38 p H μ Λ (M.map η)) : submoduleInProof_38 p H μ Λ M := by
  obtain ⟨k, k1Impl, k2Impl⟩ := a
  choose g hg using fun i j => powDvdA r sat _ (M i j) ⟨k i j, (congrFun₂ k2Impl i j).trans (diagonal_mul _ k i j)⟩
  have e : M = derivationSubmodule p H μ R * of g := Matrix.ext fun i j => by rw [derivationSubmodule, diagonal_mul]; exact hg i j
  rw [e, Matrix.map_mul, derivationSubmoduleIdentity] at k2Impl
  exact ⟨_, isUnitIffIsUnitDetOfMulEqOne G i (gIdentity_3 r k2Impl ▸ k1Impl), e⟩
theorem algebraMapIdentity_23 : PtsMatrixCondition := fun _ _ H s => by
  obtain ⟨c, c0, g⟩ := algebIdentity s
  obtain ⟨c', -, g'⟩ := starIdentity_3 _ _ H s
  refine ⟨c + c', by omega, fun Λ p μ hp l w m R S _ _ a b η o flipCondition r h rangeLeStar lc e => ?_⟩
  have o' := valuationBound_17 rangeLeStar
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨p3Impl, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := idealMemSpanSingletonSelf_2 hp p2 o.pad.1
  have T' := idealMemSpanSingletonSelf_2 hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, finrankEqProd⟩ := charPIdealIdeal p m R a.t hp r
  obtain ⟨r', inj, -⟩ := finrankEqProd S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.differentialEqAevalAeval pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (algebraMapIdentity_2 η _)
  have hj : ∀ u, o'.distBound_5.supportMemIdeal u = (o.distBound_5.supportMemIdeal u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [addSubgroupLam.supportMemIdeal, addSubgroupLam.supportMemIdeal, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, k1Impl, k2Impl⟩ := rangeLeStar.wn
  have fractionRingAlgebraMap : ∀ E, 0 < E → ∀ j, o.distBound_5.MvPolynomialCardCondition_2 p j (8 * E + j / E) := fun E subalgebraInProof_4 j I y u v =>
    (idealMembership T' o'.distBound_5 o'.etaleLam o'.dt (fun f => Ideal.mem_span_singleton.1 (rangeLeStar.pad.2 f)) (fun i => o'.differentialEqAevalAeval pS (b.d i))
      (fun i => (rangeLeStar.flat i).trans (congrArg (· * b.G) (sumIdentity_176 _))) (G' := k⁻¹ * derivationSubmodule p H (-μ) S) (by
        have := G.existsCharZeroIsAlgClosed.derivationSubmoduleEqPow (p := p)
        rw [neg_neg] at this
        rw [k2Impl, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (analyticAtGtDet k1Impl),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E subalgebraInProof_4 j I y u v).elim fun Q q => algebraMapIdentity_4 hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E subalgebraInProof_4 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ natDegreeEqQ => ?_⟩
  · choose Q q using fractionRingAlgebraMap E subalgebraInProof_4 _ I rfl
    exact ⟨of Q, o.elimIdentity_2 _ ▸ Matrix.ext q⟩
  obtain ⟨φ', complexCondition, cm⟩ := liftEqEval hp r' o.etaleLam r'.etaleLam natDegreeEqQ
  have valuationBound_23 : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', modelInProof_50, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b rangeLeStar S φ' (.id S) o'.pad complexCondition
  obtain ⟨wn, fl, -⟩ := f2 G' modelInProof_50
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [MvPowerSeriesLiftCondition, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← valuationBound_23, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.aevalMemSubmodule_2 k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have optionEquivLeftEqPolynomial : ∀ y, AlgImpl η y → subringAlgebraicNumbers p η y := fun y ⟨_, q0, q⟩ =>
    natDegreeStrongInductionOn P o'.pad.1 lc.2.2.1 inj rEqPow.1 (lc.evalIffFilter P) lc.2.1 lc.2.2.2 q0 q
  have pd := spanInProof_2 hp p2 o'.pad
  obtain ⟨-, _, f, ringHomEqMatrix, finiteTypeEqSpec⟩ := id r
  obtain ⟨_, _, -, al⟩ := castRingHomNeMvPolynomial ringHomEqMatrix finiteTypeEqSpec
  have rationalPointAlgebraicNumbersMem : ∀ i j, subringAlgebraicNumbers p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := modelInProof_50
    obtain ⟨v, b1Impl, b2Impl, -⟩ := o.keyImpl hp pd (x := η.comp φ) (x' := b.φ.comp η) (spanInProof_3 rangeLeStar.pad.2 natDegreeEqQ)
    simp only [RingHom.comp_apply, (e _).1] at b1Impl
    rw [((o'.centerInvariant hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [b1Impl, ← (e i).1, valuationBound_23]; ring).2 _).1 y, ← (finrankBound o.distBound_5 o'.distBound_5 o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from b2Impl.symm]
    exact idealSpan_19 hp p2 P (valuationBound_13 hp pd) rfl (fun _ _ => idealIffPow.1) o.distBound_5 φ (fun i => subringAlgebraicNumbers.evalLePow P o'.pad.1 lc.2.2.1 (b1Impl i ▸ optionEquivLeftEqPolynomial _ (a1 i)))
      fun i j => optionEquivLeftEqPolynomial _ (a2 i j)
  choose G₀ hG using rankIdentity hp o'.pad.1 lc.2.2.1 P distLeAdd.T.ht1Impl al (lc.evalIffFilter P) lc.2.1 lc.2.2.2 rationalPointAlgebraicNumbersMem (coeffEqSum T T' o.distBound_5 o'.distBound_5 o.etaleLam r'.etaleLam o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (natDegreeEqQ f)) (fun i => o.differentialEqAevalAeval (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (sumIdentity_176 _))) fractionRingAlgebraMap)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, natDegreeEqQ⟩, o.etaleLam, o.dt, o.sub, o.evalEqZero_7, flipCondition, fun i => Matrix.map_injective inj ?_,
    submoduleInProof_438 G o'.pad.1 lc.2.2.1 inj wn⟩, complexCondition, cm, modelInProof_50⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← algebraMapIdentity_2]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]

end PureShimura.FrobeniusLifts
