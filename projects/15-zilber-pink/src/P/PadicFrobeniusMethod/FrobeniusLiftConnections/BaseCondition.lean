import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ExplicitInequalities
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.DetLeSubgroup
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.AlgebraMapIdentity
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.FixedFieldMemIcc

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
variable {n l p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : FlipCondition n A} {x y Z Z' : MatrixMvPolynomialCondition n A} {S T U : Set (Fin l → ℤ)}
def _root_.PureShimuraBounds.M.BaseCondition {P : ∀ {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → ℕ → ChevalleyGroups.LtImpl l → Prop} (k : ℕ) (X : Prop) (_ : X = ChevalleyGroups.ForAllDataInProof P) : Prop :=
  ∀ n l (H : SingleSubmoduleSpanCoprimeData n l), ChevalleyGroups.Std H → ∃ c ≤ k * ((isKillingDistinct H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ Λ, P H c Λ
theorem existsDetNatAbs_2 (s : ChevalleyGroups.Std H) : ∃ c ≤ 1 * ((isKillingDistinct H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p →
    (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧ ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TwoFamGenSymData H μ A := by
  refine ⟨(isKillingDistinct H.L ℤ).det.natAbs + 6, by omega, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (isKillingDistinct H.L A).det = (isKillingDistinct H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (mapMatrixIdentity_6 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.isKillingDistinct (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
end PureShimura.PadicFrobenius.FrobeniusMatrices
namespace PureShimura.FrobeniusLifts
open Matrix Filter PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m m' m'' p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : FlipCondition n A} {u : Fin m → A}
theorem baseCondition_9 : PureShimuraBounds.M.BaseCondition 1 PointsUniformCondition rfl := fun _ _ H s => (existsDetNatAbs_2 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h minpolyIdentity => by
  have o := valuationBound_17 ok
  refine ⟨o.existsValuationBoundX hp h minpolyIdentity, fun Y t => ?_⟩
  obtain ⟨b1Impl, b2Impl⟩ := o.subalgebraIdeal hp h minpolyIdentity t
  have := h.2.2.1
  exact ⟨b1Impl, fun i j => Ideal.mem_span_singleton.2 (b2Impl i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).existsUnivIdentityConvLhs h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) b1Impl (low (e ▸ b2Impl)), fun _ _ => o.xInProof_3 hp h minpolyIdentity t⟩⟩
theorem baseCondition_7 : PureShimuraBounds.M.BaseCondition 1 MatrixConditionMatrixCondition rfl := fun _ _ _ _ => ⟨1, by omega, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ amInProof fl _ _ _ _ _ _ h minpolyIdentity t =>
  (valuationBound_17 ok).mulIdentity_154 hp h minpolyIdentity t (valuationBound_17 amInProof) fl⟩
theorem baseCondition_3 : PureShimuraBounds.M.BaseCondition 1 MvPolynomialSubringCondition_2 rfl := fun _ _ H s => (existsDetNatAbs_2 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa natDegreeEqQ => by
  have o := valuationBound_17 ok
  have h := spanInProof_2 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have minpolyIdentity := fun x : R →+* A => spanInProof_3 (x := x) natDegreeEqQ ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.existsValuationBoundX hp h (minpolyIdentity x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨b1Impl, b2Impl⟩ := o.subalgebraIdeal hp h (minpolyIdentity x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).existsUnivIdentityConvLhs h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) b1Impl (low b2Impl)
  obtain ⟨k, k1Impl, k2Impl⟩ := ok.wn
  refine ⟨⟨_, addMemIsUnitNonsingInvIff c1 (aevalIdentity_7 k1Impl x), by rw [k2Impl, Matrix.map_mul, derivationSubmoduleIdentity, ← mul_assoc, c2, mul_assoc]⟩, fun d => flatInProof_2
    (o.flat_map h.2.2.2.1 (flatStarIdentity ok) d) (o.keyMinpolyIdentity hp h (minpolyIdentity x) t (d.map_natCast p) (idealMembership_6 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have prodEqMul : distLeAdd _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.existsValuationBoundX hp h prodEqMul
  have z' := elimMono_2 φ (atomBound φ) z
  have t₃ := o.xInProof_3 hp h prodEqMul t₂ (minpolyIdentity x') t₁
  rw [CommuteIsHomogeneousCondition, mul_assoc, ← o.mulIdentity_154 hp h z.1 z o (flatStarIdentity ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.existsValuationBoundX hp h t₃.1).unique t₃ (o.xInProof_3 hp h (minpolyIdentity x) t z'.1 z')]⟩
theorem baseCondition_8 : PureShimuraBounds.M.BaseCondition 1 ValuationConditionInlCondition rfl := fun _ _ H s => (existsDetNatAbs_2 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.flipCondition.elim fun e he => (valuationBound_17 ok).existsIdealSpan_2 hp h G e he x, fun _ => G.existsIdealQuotient h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end PureShimura.FrobeniusLifts
namespace PureShimura.FrobeniusLifts
open Matrix Filter PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : FlipCondition n A}
theorem baseCondition_4 : PureShimuraBounds.M.BaseCondition 1 SubringIsUnitCondition_2 rfl := fun _ _ H s => (existsDetNatAbs_2 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' auImpl singleMembership fl => by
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
theorem baseCondition_6 : PureShimuraBounds.M.BaseCondition 1 HeightCanonCondition rfl := fun _ _ H s => (existsDetNatAbs_2 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ => by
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
namespace PureShimura.FrobeniusLifts
open Matrix Filter PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}
theorem baseCondition : PureShimuraBounds.M.BaseCondition 2 PtsMatrixCondition rfl := fun _ _ H s => by
  obtain ⟨c, _, c0, g⟩ := existsDetNatAbs_2 s
  obtain ⟨c', _, -, g'⟩ := baseCondition_3 _ _ H s
  refine ⟨c + c', by omega, by omega, fun Λ p μ hp l w m R S _ _ a b η o flipCondition r h rangeLeStar lc e => ?_⟩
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
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices Filter
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m m' p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : HasDerivAtCondition n m R} {a' : HasDerivAtCondition n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : FlipCondition n A} {π : A}
theorem baseConditionGt : PureShimuraBounds.M.BaseCondition 4 (CharZeroLieRingCondition fun p _ _ H μ Λ _ => submoduleSubmonoidEnd p H μ Λ) rfl := fun n l H s => by
  obtain ⟨c0, _, p0, h0⟩ := existsDetNatAbs_2 s
  obtain ⟨c1, _, -, h1⟩ := FrobeniusLifts.baseCondition_9 n l H s
  obtain ⟨c2, _, -, h2⟩ := FrobeniusLifts.baseCondition_7 n l H s
  obtain ⟨c3Impl, _, -, h3⟩ := FrobeniusLifts.baseCondition_8 n l H s
  exact ⟨c0 + c1 + c2 + c3Impl, by omega, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
end PureShimura.PadicFrobenius.submoduleInProof_18
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
theorem existsMatrix_37 {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) {n l R₀ : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} (σ : ChevalleyGroups.Std H) (B : PureShimuraBounds.ContainsSpecialLinearImpl R₀) (s₀ : PureShimuraBounds.subalgebraInProof_2.Sc R₀ H.L) :
    ∃ c ≤ 2 * ℱ R₀, matrixInProof_61 H c := by
  obtain ⟨c, _, -, h⟩ := PureShimuraBounds.subalgebraInProof_2.existsSubgroupIsUnit (σ := σ) (s := s₀) (h := PureShimuraBounds.subalgebraInProof_2.rBound_8 B)
  have := PureShimuraBounds.subalgebraInProof_2.subgroupAckBound (k := 3) equivFinInProof B
  obtain ⟨c', _, -, h'⟩ := (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero equivFinInProof).aut n l H σ R₀ B s₀
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have primeInProof : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → ChevalleyGroups.SubringLamCondition c' (⊤ : Subring R) := fun u =>
    (primeInProof u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : FlipCondition n R}, IsUnit ((c + c').factorial : R) → g ∈ ChevalleyGroups.G H Λ ⊤ →
      DerivationSubmoduleDiagonalCondition H Λ g ∧ g⁻¹ ∈ ChevalleyGroups.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.lieInProof_4 m, fun i j z => by_contra fun k => z (ChevalleyGroups.Decompositions.gMemSubmodule m i j k)⟩,
    ((h _ u).1.mulEqOne m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', by omega, fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (analyticAtGtDet a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((isAlgebraicValuation a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (aevalIdentity_7 a τ).1
  rw [ChevalleyGroups.valuationIdentityIdentity_5 (h _ u').1.two] at q'
  rw [ChevalleyGroups.valuationIdentityIdentity_5 t] at q
  obtain ⟨δ, ⟨d1, k, k1Impl, k2Impl⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', k3, k4⟩, -⟩ := (q 1).1 (isUnitOneDiagonal (Λ := ⊤)).1
  have mp : ∀ {δ : FlipCondition n ℤ} {g k : FlipCondition n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, ChevalleyGroups.mapMatrixMemTop τ t k1Impl, mp k2Impl⟩ ⟨d2, _, mul_mem (ChevalleyGroups.mapMatrixMemTop τ t k3) m, by
    rw [← mul_assoc, ← mp k4, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from gIdentity_2 (primeInProof u).isRegular (by
    rw [k2Impl, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, k4, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (a1 u k3).1)])]
  exact mul_mem (a1 u k3).2 k1Impl
end PureShimura.PadicFrobenius.submoduleInProof_18
namespace PureShimura.FrobeniusDivisibility
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.A PureShimura.PadicFrobenius.submoduleInProof_18
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open SubgroupZModCondition (isAlgebraicIff)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d : ℕ} {α β : FlipCondition D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {u : ℕ → FlipCondition D.n ℤ}
theorem subalgebraGtAdd {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) : PureShimuraBounds.subalgebraInProof_2.argInProof_2 (fun R => 2 * ℱ R + 1) SubalgebraForAllDataCondition_2 rfl := fun _ _ H s R₀ B s₀ =>
  (existsMatrix_37 equivFinInProof s B s₀).elim fun c ⟨b₀, g⟩ => ⟨c + 1, Nat.succ_le_succ b₀, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ ChevalleyGroups.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ ChevalleyGroups.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ ChevalleyGroups.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ ChevalleyGroups.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (aevalIdentity_7 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          ChevalleyGroups.mapMatrixMemTop (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
end PureShimura.FrobeniusDivisibility
