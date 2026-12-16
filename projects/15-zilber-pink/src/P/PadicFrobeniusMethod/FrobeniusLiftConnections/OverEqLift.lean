import P.PadicFrobeniusMethod.FrobeniusLiftConnections.LiftIsRegular
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.First
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ValuationEqMinpoly
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.MemOneAtPrime

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusLifts
open Matrix Filter PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : FlipCondition n A}

theorem subringPadicAlgCl.etaleLam (r : subringPadicAlgCl p t) : Et p t := fun B _ I c idealValuationSubring x τ s =>
  by simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    EqLiftRingHomFactorPowTheory.valuationEqMinpoly p m R t r.1 r.2.2 B I c idealValuationSubring ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem subringPadicAlgCl.isPrimeIffEval (r : subringPadicAlgCl p t) : Prime (p : R) :=
  have := r.2.1
  have := (Ideal.Quotient.mk (Ideal.span {(p : R)})).domain_nontrivial
  (Ideal.span_singleton_prime r.1.1.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 r.2.1)
theorem subringPadicAlgCl.charPIdeal (r : subringPadicAlgCl p t) (hp : p.Prime) : CharP (R ⧸ Ideal.span {(p : R)}) p :=
  have := r.2.1
  (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
theorem IsOpenIsConnectedCondition.evalIffFilter (P : Prime (p : R)) (c : IsOpenIsConnectedCondition p η h) : ¬ (p : R) ∣ h := fun d => P.not_dvd_one (c.2.2.1 1
  ((map_natCast η p ▸ map_dvd η d).trans c.2.1.dvd))
theorem charPIdealIdeal : PrimeIsDomainCondition := fun p m R _ t hp r => by
  have := Fact.mk hp
  have := r.charPIdeal hp
  obtain ⟨pa, _, f, ringHomEqMatrix, finiteTypeEqSpec⟩ := id r
  obtain ⟨_, _, -⟩ := castRingHomNeMvPolynomial ringHomEqMatrix finiteTypeEqSpec
  have := pa.2
  obtain ⟨φ, ⟨e, -⟩, -⟩ := EqLiftRingHomFactorPowTheory.valuationEqMinpoly p m R t pa r.2.2 R _ this (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => t i ^ p) fun i => rfl
  refine ⟨r.isPrimeIffEval, (isDomainIsIntegrallyClosed r.isPrimeIffEval pa.1).1, (isDomainIsIntegrallyClosed r.isPrimeIffEval pa.1).2, r.etaleLam, ⟨φ, fun f => Ideal.Quotient.eq.1
    (DFunLike.congr_fun e f)⟩, fun S _ η h c => ?_⟩
  obtain ⟨i1Impl, i2Impl⟩ := injectiveIdeal c.2.1 c.2.2.1 c.2.2.2
  let _ := (Ideal.quotientMap _ η (idealBound_13 (p := p) η)).toAlgebra
  have r' : subringPadicAlgCl p (η ∘ t) := ⟨c.1, IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (c.evalIffFilter r.isPrimeIffEval))), _, RingHom.Etale.stableUnderComposition _ _ ringHomEqMatrix
      (Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk _ h)), fun i => congrArg (Ideal.quotientMap _ η (idealBound_13 η)) (finiteTypeEqSpec i)⟩
  refine ⟨r', (injective_iff_map_eq_zero _).2 fun z e => (rEqPow (π := (p : R))).1 z fun k =>
    powDvdA c.1.1 c.2.2.1 k z (e ▸ dvd_zero _), fun A _ I x _ idealValuationSubring u => existsUnique_of_exists_of_unique ?_ fun y y' a b => ?_⟩
  · have u' : IsUnit (Ideal.quotientMap (I := .span {(p : R)}) I x ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
      (Ideal.Quotient.mk _ h)) := u.map (Ideal.Quotient.mk I)
    have k := fun z => IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ z)
    obtain ⟨y, ⟨y1Impl, y2⟩, -⟩ := EqLiftRingHomFactorPowTheory.valuationEqMinpoly p m S _ c.1 r'.2.2 A I ‹_› idealValuationSubring ((IsLocalization.Away.lift _ u').comp
      (Ideal.Quotient.mk (.span {(p : S)}))) (fun i => x (t i)) fun i => (k _).symm
    exact ⟨y, r.etaleLam.ext idealValuationSubring (fun z => Ideal.Quotient.eq.1 ((DFunLike.congr_fun y1Impl _).trans (k z))) y2⟩
  · have a : ∀ z, y (η z) = x z := DFunLike.congr_fun a
    have b : ∀ z, y' (η z) = x z := DFunLike.congr_fun b
    refine r'.etaleLam.ext idealValuationSubring (fun s => ?_) fun i => (a _).trans (b _).symm
    obtain ⟨k, z, w, e⟩ := c.2.2.2 s
    have e1 := congrArg y e
    have e2 := congrArg y' e
    simp only [map_sub, map_mul, map_pow, map_natCast, a, b] at e1 e2
    rw [← I.unit_mul_mem_iff_mem (u.pow k), show x h ^ k * (y s - y' s) = p * (y w - y' w) by linear_combination e1 - e2]
    exact I.mul_mem_right _ idealValuationSubring
theorem liftEqEval (hp : p.Prime) {t' : Fin m → S} (r : subringPadicAlgCl p t') (e : Et p t) (e' : Et p (η ∘ t)) {φ : R →+* R} (c : Lift p φ) :
    ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ := by
  obtain ⟨ψ, k⟩ := (charPIdealIdeal p m S t' hp r).2.2.2.2.1
  have := r.1.2
  obtain ⟨φ', ⟨a, b⟩, -⟩ := e' S _ this (Ideal.mem_span_singleton_self _) ψ (fun i => η (φ (t i))) fun i => by
    simpa using neg_mem (spanInProof_3 (x := η) k c (t i))
  have k' : Lift p φ' := fun f => by simpa using add_mem (a f) (k f)
  exact ⟨φ', k', e.ext (Ideal.mem_span_singleton_self _) (spanInProof_3 k' c) b⟩
theorem mapZeroAlgebIdentity (d : KillKillData A) (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ M) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (M.map d) := fun i j c => (congrArg d (a i j c)).trans (map_zero d)
theorem algebIdentityImp_3 : SubringIsUnitCondition_2 := fun _ _ H s => (algebIdentity s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' auImpl singleMembership fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (matrixInProof_40 H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.mulVecDotProductEq _ G.h, G.submoduleMvPolynomialEq]; simp [matrixInProof_40, arithmeticInProof_3, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (matrixInProof_40 H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet auImpl), ← mul_assoc k⁻¹ _ k, (isAlgebraicValuation auImpl).1.2,
      nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet auImpl), add_mulVec, mulVec_add, G.matrixEqZero_33 (mulEqSubmodule (insertDistinct singleMembership (analyticAtGtDet auImpl)) (mapZeroAlgebIdentity _ singleMembership)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : Et p (η ∘ a.t) := o'.etaleLam.differentiableAtEqToP o'.dt J
  obtain ⟨-, _, f, ringHomEqMatrix, finiteTypeEqSpec⟩ := id r
  obtain ⟨-, _, f', hSubMemKerIff, ft'⟩ := id r'
  have := r'.charPIdeal hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => liftEqEval hp r' o.etaleLam e', fun V _ _ x x' _ u v =>
    (castRingHomNeMvPolynomial hSubMemKerIff ft').2.2.1.elim fun _ y => e'.detLog y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (castRingHomNeMvPolynomial ringHomEqMatrix finiteTypeEqSpec).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.pEqZero (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩

theorem mapDetDetEq (τ : A →+* S) : τ (PadicFrobenius.coeffEqSum H μ M) = PadicFrobenius.coeffEqSum H μ (M.map τ) := τ.map_det _
theorem hasSumGtMul (c : ∀ i j k, H.wt i ⬝ᵥ μ = 1 → H.wt j ⬝ᵥ μ = 1 → H.wt k ⬝ᵥ μ ≠ 1 → M i k * N k j = 0) :
    PadicFrobenius.coeffEqSum H μ (M * N) = PadicFrobenius.coeffEqSum H μ M * PadicFrobenius.coeffEqSum H μ N := (congrArg det (Matrix.ext fun i j => by
  rw [submatrix_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := .univ) fun (k : {k // ¬ H.wt k ⬝ᵥ μ = 1}) _ => c _ _ _ i.2 j.2 k.2, add_zero]; rfl)).trans (det_mul _ _)
theorem mulIdentity_750 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ N) : PadicFrobenius.coeffEqSum H μ (M * N) = PadicFrobenius.coeffEqSum H μ M * PadicFrobenius.coeffEqSum H μ N :=
  hasSumGtMul fun _ j k _ a b => mul_eq_zero_of_right _ (f k j (by have := abs_le.1 (w k); omega))
theorem isUnitInProof_55 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : DerivationSubmoduleDiagonalCondition H Λ M) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ M) : IsUnit (PadicFrobenius.coeffEqSum H μ M) :=
  isUnit_of_mul_isUnit_right (x := PadicFrobenius.coeffEqSum H μ M⁻¹) (by
    rw [← mulIdentity_750 w f, nonsing_inv_mul _ (analyticAtGtDet a), PadicFrobenius.coeffEqSum, submatrix_one _ Subtype.val_injective, det_one]; exact isUnit_one)
theorem eventuallyGtAtTopMono_2 {a : HasDerivAtCondition n m R} {I : Ideal A} {x : R →+* A} : PrimrecPrimrecRelCondition H a I x x 1 := by
  refine ⟨fun _ => by simp, fun J => if J = 0 then 1 else 0, fun J => ?_, fun j => (eventually_gt_atTop 0).mono fun N z r c => ?_⟩
  · by_cases c : J = 0
    · simp [c]
    · simp only [if_neg c, sub_self, smul_zero]; exact (filterInProof.valueEqZero_740 c).symm
  · rw [Finset.sum_eq_single_of_mem 0 (by simpa using fun _ => z) fun J _ c => by simp only [if_neg c, zero_smul],
      show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] from
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    simp [PadicFrobenius.supportMemIdeal]
theorem overEqLift : HeightCanonCondition := fun _ _ H s => (algebIdentity s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := valuationBound_17 ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, k1Impl, k2Impl⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ eventuallyGtAtTopMono_2, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ rangeLeStar fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa natDegreeEqQ ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := spanInProof_2 hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.existsValuationBoundX hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := elimMono_2 x (atomBound x) t₀
    rw [CommuteIsHomogeneousCondition, (o.existsValuationBoundX hp h t₂.1).unique t₂ (o.xInProof_3 hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((valuationBound_17 rangeLeStar).mulIdentity_154 hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa natDegreeEqQ ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ auImpl singleMembership cm
    have a' := aevalIdentity_7 auImpl φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet a')] using mulEqSubmodule (insertDistinct (kerRange singleMembership φ) (analyticAtGtDet a')) (mulEqSubmodule z singleMembership),
      fun z => aIdentityAddMem singleMembership (analyticAtGtDet auImpl).isRegular (cm.symm ▸ mulEqSubmodule (kerRange singleMembership φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := isUnitInProof_55 w a' (kerRange singleMembership φ)
    obtain ⟨v, hvImpl⟩ := isUnitInProof_55 w auImpl singleMembership
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (PadicFrobenius.coeffEqSum H μ M)) cm
    beta_reduce at this
    rw [mulIdentity_750 w singleMembership, map_mul, mapDetDetEq, mapDetDetEq (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : FlipCondition _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.subalgebraIdeal hp (spanInProof_2 hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, hasSumGtMul (N := (derivationSubmodule p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [derivationSubmodule, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← mapDetDetEq] at this hu
    rw [← hu, ← hvImpl] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [k2Impl, show PadicFrobenius.coeffEqSum H μ (derivationSubmodule p H μ R * k) = PadicFrobenius.coeffEqSum H μ k from congrArg det (Matrix.ext fun i j => by simp [derivationSubmodule, i.2])]
    exact isUnitInProof_55 w k1Impl fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ k2Impl i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨z1Impl, z2Impl⟩, -⟩ := G.factorialBound (isAlgebraicValuation k1Impl) (G.isUnitInProof_24 k1Impl (by rwa [k2Impl, derivationSubmoduleEqDet] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * derivationSubmodule p H μ R := by
    rw [k2Impl, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet k1Impl), G.derivationSubmoduleIdentity_2 z1Impl]
  have d : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (derivationSubmodule p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H ((p : R) • Z)) ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * a.G) := fun Y =>
    ⟨fun z => aIdentityAddMem z2Impl (analyticAtGtDet (addMemIsUnitNonsingInvIff (isAlgebraicValuation k1Impl) (G.submoduleIsUnitIffIsUnitDet z1Impl))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact mulEqSubmodule z d),
      fun z => aIdentityAddMem d (by rw [derivationSubmodule, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact mulEqSubmodule z z2Impl)⟩
  obtain ⟨e, he⟩ := ok.flipCondition
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.existsIdealSpan_2 hp (spanInProof_2 hp p2 o.pad) G e he a.φ Z z1Impl)⟩

end PureShimura.FrobeniusLifts
