import P.TranscendenceValuations.CurveOrbitPoints.AssociatesMkEqMkIffAssociated
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.W
open MvPolynomial IntermediateField FunctionFieldHeights ProjectiveDynamics.CurveOrbitUltraproduct
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f g : EncPrimrecCondition κ 2} {q : addSubmonoidInProof Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

structure submoduleInProof_29 (g : EncPrimrecCondition κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (q : addSubmonoidInProof Ω 2) (u : Ω) : Prop where
  ind : AlgebraicIndependent κ x
  app : φ ∘ x = g.eNNRealIdentity x
  bi : Function.Bijective φ
  prime : Prime q
  form : SubfieldWittVectorCondition q
  on : eval x q = 0
  one : prodGt q ⊆ isAlgClosedIsLocalRing κ {u}
  alg : prodGt q ⊆ isAlgClosedIsLocalRing κ (Set.range x)
  dvd : q ∣ up Ω g (aevalEquivEqMinpoly φ q)
theorem evalIdentity_81 (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → κ) (q : addSubmonoidInProof Ω 2) :
    eval (algebraMap κ Ω ∘ y) (aevalEquivEqMinpoly σ q) = σ (eval (algebraMap κ Ω ∘ y) q) := by
  rw [← evalIdentity_51, show σ ∘ algebraMap κ Ω ∘ y = algebraMap κ Ω ∘ y from funext fun i => σ.commutes _]
theorem algebraMapIdentity_365 (g : EncPrimrecCondition κ 2) (y : Fin 3 → κ) : g.eNNRealIdentity (algebraMap κ Ω ∘ y) = algebraMap κ Ω ∘ g.eNNRealIdentity y :=
  funext fun i => aeval_algebraMap_apply Ω y (g.F i)
theorem algebraMapIdentity_4 {A B : addSubmonoidInProof κ 2} (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [coeff_sum, coeff_monomial, h]
variable [IsAlgClosed κ]
theorem lo (g : EncPrimrecCondition κ 2) {p p' : addSubmonoidInProof κ 2} (h : ∀ a, p ∣ g.pull a → p' ∣ a) {y : Fin 3 → κ} (e : eval y p' = 0) :
    ∃ z, eval z p = 0 ∧ g.eNNRealIdentity z = y := by
  have key : ∀ (A B : Type) [CommRing A] [CommRing B] (j : A →+* B), j.IsIntegral → ∀ (P : Ideal A) [P.IsMaximal] (I : Ideal B),
      I.comap j ≤ P → ∃ Q ≥ I, Q.IsMaximal ∧ Q.comap j = P := fun A B _ _ j hj P _ I h => by
    letI := j.toAlgebra
    haveI : Algebra.IsIntegral A B := ⟨hj⟩
    obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I h
    exact ⟨Q, a, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap j hj Q (by rw [show Q.comap j = P from c]; infer_instance), c⟩
  obtain ⟨Q, a, b, c⟩ := key _ _ _ g.pullToRingHom (vanishingIdeal κ {y}) (Ideal.span {p}) fun A hA =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (evalEqZero_11 (h A (Ideal.mem_span_singleton.1 hA)) e)
  obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 b
  refine ⟨z, (mem_vanishingIdeal_singleton_iff _ _).1 (a (Ideal.mem_span_singleton_self p)), funext fun i => ?_⟩
  have := (mem_vanishingIdeal_singleton_iff _ _).1 (c.ge ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).2 (by simp)))
  simpa [sub_eq_zero] using (g.aevalIdentity_22 z _).symm.trans this
theorem existsAdjoinRange (matrixInProof_23 : IsAlgClosedPrimeCondition_6) {E H : addSubmonoidInProof κ 2} (hE : Prime E) (submoduleZMod : SubfieldWittVectorCondition E) (H0 : H ≠ 0) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, E ∣ (f.pow n).pull H) : SubElimCondition f E := by
  choose P p1 p2 p3Impl using fun n => (matrixInProof_23.1 κ 2 (f.pow n)).1 E hE
  obtain ⟨a, -, b, -, lt, e⟩ := hS.exists_lt_map_eq_of_mapsTo (f := fun n => Associates.mk (P n))
    (fun n hn => Associates.mk_dvd_mk.2 ((p3Impl n H).1 (h n hn))) (associatesDivisibility H0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨submoduleZMod, fun E' h1 h2 => ⟨P a, a, ⟨p1 a, p2 a submoduleZMod, c + 1, c.succ_pos, (p3Impl a _).1 ?_⟩, h2.trans ((p3Impl a _).2 dvd_rfl)⟩⟩
  rw [← EncPrimrecCondition.pullDPosEqPull, ← EncPrimrecCondition.addEqPullDPos]
  exact (p3Impl _ _).2 (Associates.mk_eq_mk_iff_associated.1 e).symm.dvd
variable [CharZero κ]
theorem polynomialIdentity [IrreducibleSubmoduleCondition κ Ω] (v : PlaceImpl κ Ω) {p : addSubmonoidInProof Ω 2} (h : SubfieldWittVectorCondition p) : ∃ (n : ℤ) (r : addSubmonoidInProof κ 2), SubfieldWittVectorCondition r ∧ (∀ α, v.WithTopCondition (p.coeff α) n) ∧
    (∃ α ∈ p.support, v.valuationIdentity (p.coeff α) = n) ∧ ∀ y, v.WithTopCondition (eval (algebraMap κ Ω ∘ y) p) n ∧
      (v.WithTopCondition (eval (algebraMap κ Ω ∘ y) p) (n + 1) ↔ eval y r = 0) := by
  classical
  obtain ⟨β, hβ, m⟩ := p.support.exists_min_image (fun α => v.valuationIdentity (p.coeff α)) (support_nonempty.2 h.1)
  have b0Impl := mem_support_iff.1 hβ
  have ge : ∀ α, v.WithTopCondition (p.coeff α) (v.valuationIdentity (p.coeff β)) := fun α => (v.valuationIdentityIff_4).2 ((em _).imp_right fun c => m α (mem_support_iff.2 c))
  have sc : ∀ a n, v.WithTopCondition ((p.coeff β)⁻¹ * a) n ↔ v.WithTopCondition a (v.valuationIdentity (p.coeff β) + n) := fun a n => by
    rw [PlaceImpl.mulIffValuationIdentity (inv_ne_zero b0Impl), PlaceImpl.orderIdentity, sub_neg_eq_add, add_comm]
  choose c hc using fun α => v.bNeMvPolynomial ((sc _ 0).2 (by simpa using ge α))
  have c1 : c β = 1 := (sub_eq_zero.1 ((v.algebraMapIff_6).1 (by simpa [b0Impl] using hc β))).symm
  refine ⟨_, ∑ α ∈ p.support, monomial α (c α), (SubfieldWittVectorCondition.totalDegreeEqM (.sum _ _ _ fun α a => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 a (h.2.coeff_eq_zero n))) fun e => ?_).1, ge, ⟨β, hβ, rfl⟩, fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, b0Impl, c1] using congrArg (·.coeff β) e
  have k : v.WithTopCondition ((p.coeff β)⁻¹ * eval (algebraMap κ Ω ∘ y) p - algebraMap κ Ω (eval y (∑ α ∈ p.support, monomial α (c α)))) 1 := by
    convert PlaceImpl.WithTopCondition.mprInProof fun α (_ : α ∈ p.support) => (hc α).smul (∏ i, y i ^ α i) using 1
    rw [eval_eq', map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp [eval_monomial, Algebra.smul_def]; ring
  generalize eval y (∑ α ∈ p.support, monomial α (c α)) = d at k ⊢
  rw [← sc, ← v.algebraMapIff_6]
  exact ⟨by simpa using (sc _ 0).1 (by simpa using (k.mono zero_le_one).add (v.algebraMapInProof_4 d)),
    fun a => by simpa using a.intermediateFieldGt k, fun a => by simpa using k.add a⟩
variable [IsAlgClosed Ω]
theorem submoduleInProof_29.pNeNatDegree_2 (matrixInProof_23 : IsAlgClosedPrimeCondition_6) (w : submoduleInProof_29 g x φ q u) (y : Fin 3 → κ) (h : eval (algebraMap κ Ω ∘ g.eNNRealIdentity y) q = 0) :
    eval (algebraMap κ Ω ∘ y) q = 0 := by
  have p := primeInProof_12 w.bi w.prime
  obtain ⟨r, r1, r2, addBound⟩ := primeEqZero (algebraMap κ Ω ∘ y) (up Ω g (aevalEquivEqMinpoly φ q)) ((toAffinePoint Ω g).pullEqTotalDegree (algebraMapIdentity_11 _ w.form).1).1.1
    ((aevalIdentity_51 g _ _).trans (by rw [algebraMapIdentity_365, evalIdentity_81, h, map_zero]))
  obtain ⟨s, s1, -, s2⟩ := (matrixInProof_23.1 Ω 2 (toAffinePoint Ω g)).1 r r1
  obtain ⟨z, z1Impl, z2Impl⟩ := lo (toAffinePoint Ω g) (fun a => (s2 a).1) (y := g.eNNRealIdentity x) (evalEqZero_11 (s1.associated_of_dvd p ((s2 _).1 r2)).symm.dvd (by
    rw [← w.app, evalIdentity_51, w.on, map_zero]))
  rw [aevalMapAlgebraMapMvPolynomialEq] at z2Impl
  obtain ⟨σ, rfl, k⟩ := pull w.ind w.app w.bi w.prime w.form w.on w.one w.alg w.dvd z2Impl
  have a := evalLeUniv (u := φ u) (.mapNeZeroIffIsHomogeneousX (w.ind.map' (f := σ.toAlgHom) σ.injective)) r1 (primeInProof_12 (σ := σ.toAlgHom) σ.bijective w.prime) z1Impl
    (by rw [evalIdentity_51, w.on, map_zero]) p (algebraMapIdentity_11 _ w.form).1
    (prodGtInclusion_2 φ w.one) r2 ((_root_.map_dvd _ w.dvd).trans
      (((logDet_3 p.ne_zero subset_rfl).up g).mulIdentity_10 _ (by rintro _ ⟨α, β, rfl⟩; rw [coeffIdentity_19]; exact k _ ⟨α, β, rfl⟩)).dvd)
  exact (map_eq_zero σ.toAlgHom).1 ((evalIdentity_81 _ y q).symm.trans (evalEqZero_11 a.dvd addBound))

theorem submoduleInProof_29.lNeCard (matrixInProof_23 : IsAlgClosedPrimeCondition_6) (den : FramePlaceDimDimData.IsAlgClosedMvPolynomialCondition_2) (d2 : 2 ≤ f.d) {l : ℕ} (analyticAtInProof : 0 < l) (w : submoduleInProof_29 (f.pow l) x φ q u) : IsClosedIsOpenCondition f := by
  classical
  have notBallCountable := yNotMemAlgebraMap (.mapNeZeroIffIsHomogeneousX w.ind) w.form w.on
  obtain ⟨t, t1, t2⟩ := Set.not_subset.1 notBallCountable
  haveI := (prodGt_22 q).to_subtype
  haveI : IrreducibleSubmoduleCondition κ (adjoin κ (prodGt q)) := essFiniteTypeFgTopIff (fun c : prodGt q => ⟨c, subset_adjoin _ _ c.2⟩)
    (map_injective (adjoin κ (prodGt q)).val (by
      rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; exact congrArg _ Subtype.range_coe))
    (adjoinIff.2 ⟨t, subset_adjoin _ _ t1, mt emptyIffIsAlgebraic.2 t2, w.one.trans (mBound_2 (Set.singleton_subset_iff.2 (by
      simpa using Matroid.mem_closure_insert t2 (by simpa using w.one t1))))⟩).le (t := ⟨t, subset_adjoin _ _ t1⟩)
    fun c => t2 (emptyIffIsAlgebraic.2 (c.algebraMap (A := Ω)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin κ (prodGt q) →ₐ[κ] adjoin κ (prodGt q), ∀ a, (ψ a : Ω) = φ a :=
    ⟨(φ.comp (adjoin κ (prodGt q)).val).codRestrict (adjoin κ (prodGt q)).toSubalgebra fun a =>
      (adjoin_le_iff (T := (adjoin κ (prodGt q)).comap φ)).2 (by
        rintro _ ⟨α, β, rfl⟩
        exact mvPolynomialIffMatrix matrixInProof_23 w.prime (primeInProof_12 w.bi w.prime) w.dvd ⟨α, β, (coeffIdentity_19 _ q α β).symm⟩) a.2, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
  obtain ⟨Q, hQ⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap (adjoin κ (prodGt q)) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, subset_adjoin _ _ ⟨α, β, rfl⟩⟩, by rw [coeff_C_mul, ← div_eq_inv_mul]; rfl⟩
  have aQ : Associated (MvPolynomial.map (algebraMap _ Ω) Q) q := hQ ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  clear hQ
  generalize adjoin κ (prodGt q) = L at *
  have mvPolynomialEval_2 : SubfieldWittVectorCondition Q := (SubfieldWittVectorCondition.totalDegreeEqM (.of_map (algebraMap L Ω).injective (w.form.actionInProof aQ.dvd).2) fun z =>
    aQ.ne_zero_iff.2 w.form.1 (by rw [z, map_zero])).1
  have ev : ∀ y, eval (algebraMap κ L ∘ y) Q = 0 ↔ eval (algebraMap κ Ω ∘ y) q = 0 := fun y => by
    rw [← map_eq_zero (algebraMap L Ω), map_eval]
    exact ⟨evalEqZero_11 aQ.dvd, evalEqZero_11 aQ.symm.dvd⟩
  obtain ⟨R, hR⟩ : Q ∣ up L (f.pow l) (aevalEquivEqMinpoly ψ Q) := algebraMapIdentity_4 (Ω := Ω) (aQ.dvd.trans (w.dvd.trans ((_root_.map_dvd _
    (_root_.map_dvd _ aQ.symm.dvd)).trans (dvd_of_eq (by
      simp only [up, map_bind₁, MvPolynomial.map_map]
      congr 3
      exact RingHom.ext fun a => (hψ a).symm)))))
  have submoduleZMod_10 : SubfieldWittVectorCondition R := SubfieldWittVectorCondition.actionInProof (SubfieldWittVectorCondition.totalDegreeEqM ((toAffinePoint L (f.pow l)).pullIsHomogeneous (algebraMapIdentity_11 (ψ : L →+* L) mvPolynomialEval_2).1.2)
    fun e => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval (algebraMap κ Ω ∘ z) q = 0 => w.form.1 (funext_set
        (fun _ => Set.range (algebraMap κ Ω)) (fun _ => Set.infinite_range_of_injective (algebraMap κ Ω).injective) fun z hz => by
          choose z' hz' using fun i => hz i trivial
          exact (funext hz' : algebraMap κ Ω ∘ z' = z) ▸ h z')
      refine hz (w.pNeNatDegree_2 matrixInProof_23 z ((ev _).1 ((map_eq_zero ψ).1 ?_)))
      rw [← evalIdentity_81, ← algebraMapIdentity_365, ← aevalIdentity_51]
      exact (congrArg _ e).trans (map_zero _)).1 (Dvd.intro_left Q hR.symm)
  choose n r r1 r2 addBound zMod_4 using fun v : PlaceImpl κ L => polynomialIdentity v mvPolynomialEval_2
  have step : ∀ v y, eval y (r v) = 0 → eval ((f.pow l).eNNRealIdentity y) (r (finrankBound ψ v)) = 0 := fun v y h => by
    obtain ⟨m, s, s1, -, -, s2⟩ := polynomialIdentity v submoduleZMod_10
    have e : ∀ y, ψ (eval (algebraMap κ L ∘ (f.pow l).eNNRealIdentity y) Q) = eval (algebraMap κ L ∘ y) Q * eval (algebraMap κ L ∘ y) R :=
      fun y => by rw [← evalIdentity_81, ← algebraMapIdentity_365, ← aevalIdentity_51, hR, map_mul]
    obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval z (r v * s) = 0 => ((r1 v).mul s1).1 (MvPolynomial.funext h)
    rw [map_mul, mul_eq_zero, not_or, ← (zMod_4 v z).2, ← (s2 z).2] at hz
    have le : comapDistinct ψ v * n (finrankBound ψ v) ≤ n v + m := not_lt.1 fun c => hz.2 (PlaceImpl.WithTopCondition.aInProof
      ((e z ▸ (comapDistinctIffFinrankBound ψ v _ _).2 (zMod_4 _ _).1).mono (by omega)) hz.1)
    have := e y ▸ ((zMod_4 v y).2.2 h).mul (s2 y).1
    rw [PlaceImpl.valuationIdentityIff_4, valuationIdentityEqComapDistinct, map_eq_zero] at this
    exact (zMod_4 _ _).2.1 ((PlaceImpl.valuationIdentityIff_4 _).2 (this.imp_right fun c => lt_of_mul_lt_mul_left (by omega) (Int.natCast_nonneg (comapDistinct ψ v))))
  have zero : ∀ a : L, Transcendental κ a → ∃ v : PlaceImpl κ L, 0 < v.valuationIdentity a := fun a ha => by_contra fun c =>
    (finrankBound_5 ha).ne' (Int.natCast_eq_zero.1 ((placeIdentity_2 a).symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun v => max_eq_right (not_lt.1 fun h => c ⟨v, h⟩))))
  obtain ⟨v₀, -⟩ := zero _ (IrreducibleSubmoduleCondition.out (k := κ) (Φ := L)).choose_spec.1
  intro G EvalEvalCondition
  obtain ⟨y, a, b, lt, cyc, hy⟩ := den κ (Fin 3) _ (f.pow l).F ⟨(f.powIdentity_24 l).symm ▸ d2.trans (Nat.le_self_pow analyticAtInProof.ne' _),
    (f.pow l).hom, (f.pow l).hYEqZero⟩ _ (mul_ne_zero EvalEvalCondition (r1 v₀).1)
  change (f.pow l).eNNRealIdentity^[a] y = (f.pow l).eNNRealIdentity^[b] y at cyc
  rw [map_mul, mul_ne_zero_iff] at hy
  have nb : ∀ i, eval (algebraMap κ L ∘ (f.pow l).eNNRealIdentity^[i] y) Q ≠ 0 := fun i => by
    induction i with
    | zero => exact fun e => hy.2 ((zMod_4 v₀ y).2.1 (e.symm ▸ v₀.genInProof_2 _))
    | succ i ih => rw [Function.iterate_succ_apply']; exact fun e => ih ((ev _).2 (w.pNeNatDegree_2 matrixInProof_23 _ ((ev _).1 e)))
  have fin : (⋃ i < a, {v | eval ((f.pow l).eNNRealIdentity^[i] y) (r v) = 0}).Finite := (Set.finite_lt_nat a).biUnion fun i _ =>
    ((placeDistinct_2 _).union (Q.support.finite_toSet.biUnion fun α _ => placeDistinct_2 (Q.coeff α))).subset fun v hvImpl =>
      or_iff_not_imp_left.2 fun c => by
        obtain ⟨α, h1, h2⟩ := addBound v
        have := (v.valuationIff_3 (nb i)).1 ((zMod_4 v _).2.2 hvImpl)
        rw [not_not.1 c] at this
        exact Set.mem_biUnion h1 (show v.valuationIdentity _ ≠ 0 by omega)
  have aLePow_7 : eval (algebraMap κ L ∘ y) Q ≠ 0 := nb 0
  obtain ⟨α, hα⟩ : ∃ α, Transcendental κ (eval (algebraMap κ L ∘ y) Q / Q.coeff α) := not_forall.1 fun h => notBallCountable (by
    rintro _ ⟨α, β, rfl⟩
    rw [coeffIdentity_49 aQ, coeff_map, coeff_map, ← map_div₀, ← div_div_div_cancel_left' _ _ aLePow_7, div_eq_mul_inv (_ / _)]
    exact emptyIffIsAlgebraic.2 (((h β).mul (h α).inv).algebraMap))
  obtain ⟨v, hvImpl⟩ := zero _ hα
  have a0 : Q.coeff α ≠ 0 := fun e => by simp [e] at hvImpl
  rw [v.valuationIdentityIdentity_2 aLePow_7 a0] at hvImpl
  obtain ⟨E, e1, e2, e3Impl⟩ := primeEqZero y (r v) (r1 v).1 ((zMod_4 v y).2.1 ((v.valuationIff_3 aLePow_7).2 (by
    have := (v.valuationIff_3 a0).1 (r2 v α); omega)))
  have it : ∀ i z, eval z E = 0 → eval ((f.pow l).eNNRealIdentity^[i] z) (r ((finrankBound ψ)^[i] v)) = 0 := fun i z h => by
    induction i with
    | zero => exact evalEqZero_11 e2 h
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  have low : ∀ i, ∃ j < a, (f.pow l).eNNRealIdentity^[i] y = (f.pow l).eNNRealIdentity^[j] y := fun i => by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      obtain ⟨j, h, e⟩ := ih
      rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (f.pow l).eNNRealIdentity]
      exact (Nat.succ_le_of_lt h).eq_or_lt.elim (fun c => ⟨b, lt, c.symm ▸ cyc⟩) fun c => ⟨_, c, rfl⟩
  refine ⟨E, e1, existsAdjoinRange matrixInProof_23 e1 ((r1 v).actionInProof e2) (Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ fin.toFinset) => (r1 v).1)
    (Set.infinite_range_of_injective (mul_right_injective₀ analyticAtInProof.ne')) ?_, fun d => hy.1 (evalEqZero_11 d e3Impl)⟩
  rintro _ ⟨i, rfl⟩
  haveI := (Ideal.span_singleton_prime e1.ne_zero).2 e1
  refine Ideal.mem_span_singleton.1 ((IsPrime.vanishingIdeal_zeroLocus (K := κ) _).le fun z hz => ?_)
  obtain ⟨j, h, e⟩ := low i
  rw [EncPrimrecCondition.aevalIdentity_22, EncPrimrecCondition.powIdentity_22, Function.iterate_mul, ← funext (f.powIdentity_22 (L := κ) l)]
  exact evalEqZero_11 (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 (Set.mem_biUnion h (show eval _ _ = 0 from e ▸ it i y e3Impl))))
    (it i z (hz E (Ideal.mem_span_singleton_self E)))

end
end ProjectiveDynamics.W
