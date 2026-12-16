import P.TranscendenceValuations.CurveOrbitPoints.MatroidERkInsertEqAddOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.W
open MvPolynomial IntermediateField FunctionFieldHeights ProjectiveDynamics.CurveOrbitUltraproduct
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x y : Fin 3 → Ω} {f : EncPrimrecCondition κ 2} {q q' A : addSubmonoidInProof Ω 2} {b : ℕ} {s : Set Ω} {u : Ω}

theorem evalEqZero_11 {G G' : addSubmonoidInProof Ω 2} (d : G ∣ G') (e : eval y G = 0) : eval y G' = 0 := zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval y) d)
theorem associatesDivisibility {G : addSubmonoidInProof Ω 2} (h : G ≠ 0) : {a : Associates (addSubmonoidInProof Ω 2) | a ∣ Associates.mk G}.Finite := by
  haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (Associates.mk_ne_zero.2 h)
  exact Finite.of_fintype {a // a ∣ Associates.mk G}
theorem mulIdentity_1343 (σ τ : Ω →ₐ[κ] Ω) (q : addSubmonoidInProof Ω 2) : aevalEquivEqMinpoly σ (aevalEquivEqMinpoly τ q) = aevalEquivEqMinpoly (σ * τ) q := MvPolynomial.map_map _ _ _
theorem coeffIdentity_19 (σ : Ω →ₐ[κ] Ω) (q : addSubmonoidInProof Ω 2) (α β) : (aevalEquivEqMinpoly σ q).coeff α / (aevalEquivEqMinpoly σ q).coeff β = σ (q.coeff α / q.coeff β) := by
  rw [coeff_map, coeff_map, map_div₀]; rfl
theorem logDet.mulIdentity_10 (h : logDet κ s A) (σ : Ω →ₐ[κ] Ω) (e : ∀ a ∈ s, σ a = a) : Associated (aevalEquivEqMinpoly σ A) A := by
  obtain ⟨c, c0, d⟩ := h σ e
  exact d ▸ associated_unit_mul_left _ _ (c0.isUnit.map C)
theorem logDet.up (h : logDet κ s A) (f : EncPrimrecCondition κ 2) : logDet κ s (up Ω f A) := fun σ e => (h σ e).imp fun c h =>
  ⟨h.1, by rw [mapBindMvPolynomialEq, h.2, map_mul, algHom_C, algebraMap_eq]⟩
theorem derivativeIdentity_8 (s : Set Ω) (A : addSubmonoidInProof κ 2) : logDet κ s (MvPolynomial.map (algebraMap κ Ω) A) := fun σ _ =>
  ⟨1, one_ne_zero, by rw [MvPolynomial.map_map, AlgHom.comp_algebraMap, map_one, one_mul]⟩
theorem kroneckerMapApplyOneApplyEq (σ : Ω →ₐ[κ] Ω) (f : EncPrimrecCondition κ 2) (y : Fin 3 → Ω) : σ ∘ f.eNNRealIdentity y = f.eNNRealIdentity (σ ∘ y) :=
  funext fun _ => comp_aeval_apply _ _ _
theorem matrixCast_6 (σ : Ω →ₐ[κ] Ω) {a : Ω} (h : a ∈ isAlgClosedIsLocalRing κ {u}) : σ a ∈ isAlgClosedIsLocalRing κ {σ u} := by
  rw [closureIffIsAlgebraic, ← Set.image_singleton, ← adjoin_map]
  exact (closureIffIsAlgebraic.1 h).ringHom_of_comp_eq (equivMap _ σ) σ (equivMap _ σ).injective (by ext; rfl)
theorem prodGtInclusion_2 (σ : Ω →ₐ[κ] Ω) (h : prodGt q ⊆ isAlgClosedIsLocalRing κ {u}) : prodGt (aevalEquivEqMinpoly σ q) ⊆ isAlgClosedIsLocalRing κ {σ u} := by
  rintro _ ⟨α, β, rfl⟩
  rw [coeffIdentity_19]
  exact matrixCast_6 σ (h ⟨α, β, rfl⟩)
theorem prodGt_22 (q : addSubmonoidInProof Ω 2) : (prodGt q).Finite := by
  classical
  have h : ∀ α, q.coeff α ∈ insert 0 (q.coeffs : Set Ω) := fun α => (em _).imp_right (coeff_mem_coeffs α)
  exact ((q.coeffs.finite_toSet.insert 0).image2 (· / ·) (q.coeffs.finite_toSet.insert 0)).subset
    fun _ ⟨α, β, e⟩ => ⟨_, h α, _, h β, e.symm⟩
theorem matroidIndepNotMem (h : AlgebraicIndependent κ x) : x 0 ∉ isAlgClosedIsLocalRing κ (totalDegreeEqAeval x) := fun c => by
  have n := (AddSubmonoidAevalCondition.mapNeZeroIffIsHomogeneousX h).evalIffFilter 0
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) h.to_subtype_range (by
    rintro _ ⟨i, rfl⟩
    exact mBound_2 (closureInclusion n) (mul_div_cancel₀ (x i) n ▸ closureIffIsAlgebraic.2 ((closureIffIsAlgebraic.1 c).mul (closureIffIsAlgebraic.1 (sInclusion _ ⟨i, 0, rfl⟩)))))).trans
    ((Matroid.eRk_closure_eq _ _).trans_le ((Matroid.eRk_le_encard _ _).trans (Set.encard_insert_le _ _)))
  rw [h.injective.encard_range, Set.encard_singleton, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)
theorem evalEqUniv_2 {M : Type} [Field M] [Algebra M Ω] {t : Ω} (ht : Transcendental M t) (y : Fin 3 → M) (P : addSubmonoidInProof M 2)
    (h : aeval (t • algebraMap M Ω ∘ y) P = 0) (n : ℕ) : eval y (homogeneousComponent n P) = 0 := by
  rw [← coeffEqHomogeneousComponent, ← Polynomial.coeff_map, _root_.transcendental_iff.1 ht ((mvPolynomialPolynomial_8 P).map (eval y)), Polynomial.coeff_zero]
  rw [← h]
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialPolynomial_8]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.map_mul, hp]; simp [mvPolynomialPolynomial_8]; exact .inl (mul_comm _ _)
theorem existsHaveIFin {H T : Type} (c : H → T) (fin : (Set.range c).Finite) (θ : H → H) (h : ∀ a b, c (θ a) = c (θ b) → c a = c b)
    (b : H) : ∃ a, c (θ a) = c b := by
  haveI := fin.to_subtype
  obtain ⟨a, e⟩ := Finite.surjective_of_injective (f := fun t : Set.range c => ⟨c (θ t.2.choose), _, rfl⟩) (fun t t' e =>
    Subtype.ext (t.2.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val e)).trans t'.2.choose_spec))) ⟨_, b, rfl⟩
  exact ⟨_, congrArg Subtype.val e⟩

variable [CharZero κ] [IsAlgClosed Ω]
theorem cardEqAlgebraMap {G : addSubmonoidInProof Ω 2} (h : G ≠ 0) (d : ∀ σ : Ω →ₐ[κ] Ω, Function.Bijective σ → (∀ a ∈ s, σ a = a) → aevalEquivEqMinpoly σ q ∣ G) :
    prodGt q ⊆ isAlgClosedIsLocalRing κ s := by
  rintro _ ⟨α, β, rfl⟩
  refine closureIffIsAlgebraic.2 (isAlgebraicInProof_40 (((associatesDivisibility h).image fun a => (Quot.out a).coeff α / (Quot.out a).coeff β).subset ?_))
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, Associates.mk_dvd_mk.2 (d (σ.restrictScalars κ).toAlgHom σ.bijective fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩),
    (coeffIdentity_49 (Associates.mk_eq_mk_iff_associated.1 (Quot.out_eq _).symm) α β).trans (coeffIdentity_19 _ q α β)⟩
theorem polynomialDvdP (hq : Prime q) (h : SubfieldWittVectorCondition q) (hA : SubfieldWittVectorCondition A) (hs : logDet κ s q) (hs' : logDet κ s A) (e : eval y q = 0) (e' : eval y A = 0)
    (n : ¬ totalDegreeEqAeval y ⊆ isAlgClosedIsLocalRing κ s) : q ∣ A := by_contra fun c => n (mvPolynomialNeAeval s h hA (hq.irreducible.isRelPrime_iff_not_dvd.2 c) hs hs' e e')
omit [CharZero κ] in
theorem aevalNeIdeal (hq : Prime q) (h : SubfieldWittVectorCondition q) {t : Ω} (ht : t ∉ isAlgClosedIsLocalRing κ s) : ∃ y, eval y q = 0 ∧ ¬ totalDegreeEqAeval y ⊆ isAlgClosedIsLocalRing κ s := by
  have d : 0 < q.totalDegree := Nat.pos_of_ne_zero fun e => hq.not_unit (by
    rw [totalDegree_eq_zero_iff_eq_C.1 e] at hq ⊢
    exact (Ne.isUnit fun c => hq.ne_zero (by rw [c, map_zero])).map C)
  have l : ((∑ i : Fin 3, C (t ^ i.1) * X i : addSubmonoidInProof Ω 2) ^ q.totalDegree).IsHomogeneous q.totalDegree := by
    simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ _ fun (i : Fin 3) _ => (isHomogeneous_X Ω i).C_mul (t ^ i.1)).pow q.totalDegree
  by_contra! c
  generalize hp : (∑ i : Fin 3, C (t ^ i.1) * X i : addSubmonoidInProof Ω 2) ^ q.totalDegree = p at l
  refine absurd (X_injective (EncPrimrecCondition.injectivePull ⟨![q, p, p], _, d, fun i => by fin_cases i; exacts [h.2, l, l], fun y e =>
    funext fun j => by_contra fun n => ht (mBound_2 (c y (e 0)) (closureIffIsAlgebraic.2 ⟨∑ i : Fin 3, Polynomial.monomial i.1
      ⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩, fun z => n ?_, ?_⟩))⟩
    ((bind₁_X_right ![q, p, p] 1).trans (bind₁_X_right ![q, p, p] 2).symm))) (show (1 : Fin 3) ≠ 2 by decide)
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (·.coeff j.1) z
  · have := pow_eq_zero_iff d.ne' |>.1 ((map_pow _ _ _).symm.trans ((congrArg (eval y) hp).trans (e 1)))
    simp only [map_sum, map_mul, eval_C, eval_X, Polynomial.aeval_monomial] at this ⊢
    rw [← zero_div (y j), ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_div_assoc _ _ _).symm
variable [IsAlgClosed κ]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem const (h : SubfieldWittVectorCondition q) (c : prodGt q ⊆ isAlgClosedIsLocalRing κ ∅) : ∃ A : addSubmonoidInProof κ 2, SubfieldWittVectorCondition A ∧ Associated (MvPolynomial.map (algebraMap κ Ω) A) q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h.1
  obtain ⟨A, e⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap κ Ω)) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    rw [coeff_C_mul, ← div_eq_inv_mul]
    exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (emptyIffIsAlgebraic.1 (c ⟨α, β, rfl⟩)).isIntegral))
  have a : Associated (MvPolynomial.map (algebraMap κ Ω) A) q := e ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  exact ⟨A, (SubfieldWittVectorCondition.totalDegreeEqM (.of_map (algebraMap κ Ω).injective (h.actionInProof a.dvd).2) fun z =>
    a.ne_zero_iff.2 h.1 (by rw [z, map_zero])).1, a⟩
omit [IsAlgClosed κ] in
theorem rootMapDvd (hq : Prime q) (h : SubfieldWittVectorCondition q) (c : ¬ prodGt q ⊆ isAlgClosedIsLocalRing κ ∅) (e : eval y q = 0) (n : ¬ totalDegreeEqAeval y ⊆ isAlgClosedIsLocalRing κ (prodGt q)) : AddSubmonoidAevalCondition κ y :=
  fun A a z => c (cardEqAlgebraMap (algebraMapIdentity_11 _ a).1.1 fun σ _ k => (_root_.map_dvd (aevalEquivEqMinpoly σ) (polynomialDvdP hq h (algebraMapIdentity_11 _ a).1 (logDet_3 h.1 subset_rfl)
    (derivativeIdentity_8 _ A) e ((eval_map _ _ _).trans z) n)).trans ((derivativeIdentity_8 ∅ A).mulIdentity_10 σ k).dvd)
theorem evalLeUniv (h : AddSubmonoidAevalCondition κ x) {p p' : addSubmonoidInProof Ω 2} (hp : Prime p) (hp' : Prime p') (e : eval x p = 0) (e' : eval x p' = 0) (hq : Prime q)
    (algebraMapIdentity_5 : SubfieldWittVectorCondition q) (hu : prodGt q ⊆ isAlgClosedIsLocalRing κ {u}) (d : p ∣ up Ω f q) (d' : p' ∣ up Ω f q) : Associated p p' := by_contra fun n => by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨r, hr⟩ := (hp.irreducible.isRelPrime_iff_not_dvd.2 fun c => n (hp.associated_of_dvd hp' c)).mul_dvd d d'
  obtain ⟨c, hc⟩ := pderivDivisibility_2 hq hq.squarefree dvd_rfl
  have j := h.arithmeticEqMvPolynomial f
  rw [EncPrimrecCondition.arithmeticEqMvPolynomial, RingHom.map_det] at j
  have g := Matrix.eq_zero_of_vecMul_eq_zero j (v := fun i => eval (f.eNNRealIdentity x) (pderiv i q)) (funext fun i => by
    have := congrArg (eval x) ((toAffinePoint Ω f).pderivEqPull q i)
    rw [show (toAffinePoint Ω f).pull = up Ω f from rfl, hr] at this
    simpa [e, e', aevalIdentity_51, Matrix.vecMul, dotProduct, Derivation.leibniz] using this.symm)
  exact hc (polynomialDvdP (s := prodGt q) hq algebraMapIdentity_5 (SubfieldWittVectorCondition.totalDegreeEqM algebraMapIdentity_5.2.pderiv fun z => hc (z ▸ dvd_zero q)).1 (logDet_3 algebraMapIdentity_5.1 subset_rfl)
    (fun σ k => (cNeMul_2 σ algebraMapIdentity_5.1 k).imp fun c h => ⟨h.1, by rw [← pderiv_map, h.2, pderiv_C_mul]⟩)
    (aevalIdentity_51 f x q ▸ evalEqZero_11 d e) (congrFun g c) fun k => (h.eNNRealIdentity f).notIndAlgebraicIndependent u (k.trans (mBound_2 hu)))

theorem prodGtInclusion (d2 : 2 ≤ f.d) (h : AddSubmonoidAevalCondition κ x) (m : SubalgebraCondition f b q) (e : eval x q = 0) : prodGt q ⊆ isAlgClosedIsLocalRing κ (totalDegreeEqAeval x) := by
  obtain ⟨G, g0Impl, g⟩ := qDvdG d2 b (h.smul (inv_ne_zero (h.evalIffFilter 0)))
  refine cardEqAlgebraMap g0Impl fun σ a k => g _ (subalgebraCondition_2 a m) ?_
  rw [show (x 0)⁻¹ • x = σ ∘ ((x 0)⁻¹ • x) from funext fun i => (k _ ⟨i, 0, (div_eq_inv_mul _ _).symm⟩).symm, evalIdentity_51,
    show eval ((x 0)⁻¹ • x) q = 0 from (mvPolynomialIdentity_14 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ e), map_zero]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem yNotMemAlgebraMap (h : AddSubmonoidAevalCondition κ x) (algebraMapIdentity_5 : SubfieldWittVectorCondition q) (e : eval x q = 0) : ¬ prodGt q ⊆ isAlgClosedIsLocalRing κ ∅ := fun c =>
  (const algebraMapIdentity_5 c).elim fun A a => h A a.1 ((eval_map _ _ _).symm.trans (evalEqZero_11 a.2.symm.dvd e))
theorem uNotMemProdGt (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) (m : SubalgebraCondition f b q) (e : eval x q = 0) :
    ∃ u ∈ prodGt q, u ∉ isAlgClosedIsLocalRing κ ∅ ∧ prodGt q ⊆ isAlgClosedIsLocalRing κ {u} := by
  have n := yNotMemAlgebraMap (.mapNeZeroIffIsHomogeneousX h) m.2.1 e
  obtain ⟨u, u1, primrecGtUnpair⟩ := Set.not_subset.1 n
  refine ⟨u, u1, primrecGtUnpair, fun d hd => by_contra fun c => ?_⟩
  obtain ⟨y, y1Impl, y2⟩ := aevalNeIdeal m.1 m.2.1 fun k => matroidIndepNotMem h (mBound_2 (prodGtInclusion d2 (.mapNeZeroIffIsHomogeneousX h) m e) k)
  have p := rootMapDvd m.1 m.2.1 n y1Impl y2
  have w := (prodGtInclusion d2 p m y1Impl).trans (mBound_2 (closureInclusion (p.evalIffFilter 0)))
  exact y2 fun a ha => mBound_2 (Set.pair_subset (sInclusion _ hd) (sInclusion _ u1))
    (starIdentity primrecGtUnpair c (Set.insert_subset (closureInclusion (p.evalIffFilter 0) ha) (Set.pair_subset (w hd) (w u1))))
theorem mvPolynomialIffMatrix (matrixInProof_23 : IsAlgClosedPrimeCondition_6) (hq : Prime q) (hq' : Prime q') (d : q ∣ up Ω f q') : prodGt q' ⊆ adjoin κ (prodGt q) := by
  rintro _ ⟨α, β, rfl⟩
  obtain ⟨p, p1, -, p2⟩ := (matrixInProof_23.1 Ω 2 (toAffinePoint Ω f)).1 q hq
  obtain ⟨c, hc⟩ := aevalEqU (κ := adjoin κ (prodGt q)) (a := q'.coeff α / q'.coeff β) fun σ =>
    (coeffIdentity_19 (σ.restrictScalars κ).toAlgHom q' α β).symm.trans (coeffIdentity_49 ((p1.associated_of_dvd hq' ((p2 _).1 d)).symm.trans
      (p1.associated_of_dvd (primeInProof_12 σ.bijective hq') ((p2 _).1 (((logDet_3 hq.ne_zero subset_rfl).mulIdentity_10 _ fun c hc =>
        σ.commutes ⟨c, subset_adjoin _ _ hc⟩).symm.dvd.trans ((_root_.map_dvd _ d).trans (mapBindMvPolynomialEq _ f q').dvd))))) α β)
  exact hc ▸ c.2

theorem qDvdPow_2 (matrixInProof_23 : IsAlgClosedPrimeCondition_6) (d2 : 2 ≤ f.d) (b : ℕ) (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.eNNRealIdentity x)
    (bi : Function.Bijective φ) : ∃ l, 0 < l ∧ ∀ q, SubalgebraCondition f b q → eval x q = 0 → q ∣ up Ω (f.pow l) (aevalEquivEqMinpoly (φ ^ l) q) := by
  obtain ⟨G, g0Impl, g⟩ := qDvdG d2 b (.mapNeZeroIffIsHomogeneousX h)
  have ex : ∀ q, SubalgebraCondition f b q → eval x q = 0 → ∃ q', (SubalgebraCondition f b q' ∧ eval x q' = 0) ∧ q ∣ up Ω f (aevalEquivEqMinpoly φ q') := fun q m e => by
    obtain ⟨p, p1, p3Impl, p2⟩ := (matrixInProof_23.1 Ω 2 (toAffinePoint Ω f)).1 q m.1
    have k : aevalEquivEqMinpoly φ (aevalEquivEqMinpoly (AlgEquiv.ofBijective φ bi).symm.toAlgHom p) = p :=
      MvPolynomial.ext _ _ fun α => by rw [coeff_map, coeff_map]; exact (AlgEquiv.ofBijective φ bi).apply_symm_apply _
    have d : q ∣ up Ω f p := (p2 p).2 dvd_rfl
    refine ⟨_, ⟨subalgebraCondition_2 (AlgEquiv.ofBijective φ bi).symm.bijective ⟨p1, p3Impl m.2.1, fun i => (m.2.2 (1 + i)).imp fun r a =>
      ⟨a.1, a.2.1, (p2 _).1 (a.2.2.trans (by rw [EncPrimrecCondition.addEqPullDPos, pullDPosIdentity_2, EncPrimrecCondition.fIdentity_7]; exact dvd_rfl))⟩⟩, bi.1 ?_⟩, k.symm ▸ d⟩
    rw [← evalIdentity_51, k, hφ, ← aevalIdentity_51, evalEqZero_11 d e, map_zero]
  let S := {a : Associates (addSubmonoidInProof Ω 2) // ∃ q, (SubalgebraCondition f b q ∧ eval x q = 0) ∧ Associates.mk q = a}
  haveI : Finite S := (associatesDivisibility g0Impl).subset (by rintro _ ⟨q, m, rfl⟩; exact Associates.mk_dvd_mk.2 (g q m.1 m.2))
  choose r r1 r2 using fun a : S => a.2
  have T : ∀ a : S, ∃ a' : S, r a ∣ up Ω f (aevalEquivEqMinpoly φ (r a')) := fun a => (ex _ (r1 a).1 (r1 a).2).elim fun q' k =>
    ⟨⟨_, q', k.1, rfl⟩, k.2.trans (_root_.map_dvd _ (_root_.map_dvd _ (Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q', k.1, rfl⟩).symm).dvd))⟩
  choose T hT using T
  have inj : Function.Injective T := fun a a' e => by
    have m := subalgebraCondition_2 bi (r1 (T a)).1
    obtain ⟨u, -, -, hu⟩ := uNotMemProdGt d2 (h.map' bi.1) m (by rw [evalIdentity_51, (r1 _).2, map_zero])
    exact Subtype.ext ((r2 a).symm.trans ((Associates.mk_eq_mk_iff_associated.2 (evalLeUniv (.mapNeZeroIffIsHomogeneousX h) (r1 a).1.1 (r1 a').1.1
      (r1 a).2 (r1 a').2 m.1 m.2.1 hu (hT a) (e ▸ hT a'))).trans (r2 a')))
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm S, ∀ a, e a = T a := ⟨.ofBijective T (Finite.injective_iff_bijective.1 inj), fun _ => rfl⟩
  have it : ∀ n a, r a ∣ up Ω (f.pow n) (aevalEquivEqMinpoly (φ ^ n) (r ((e ^ n) a))) := fun n a => by
    induction n with
    | zero => rw [onePointIdentity_2, pow_zero, pow_zero]; exact (MvPolynomial.map_id _).symm.dvd
    | succ n ih =>
      rw [EncPrimrecCondition.pow, pullDPosIdentity_2, pow_succ, ← mulIdentity_1343, ← mapBindMvPolynomialEq, pow_succ', Equiv.Perm.mul_apply, he]
      exact ih.trans (_root_.map_dvd _ (_root_.map_dvd _ (hT _)))
  refine ⟨orderOf e, orderOf_pos e, fun q m z => ?_⟩
  have a := Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q, ⟨m, z⟩, rfl⟩)
  have := it (orderOf e) ⟨_, q, ⟨m, z⟩, rfl⟩
  rw [pow_orderOf_eq_one] at this
  exact a.symm.dvd.trans (this.trans (_root_.map_dvd _ (_root_.map_dvd _ a.dvd)))
omit [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω] in
theorem bijectiveInProof_13 {φ : Ω →ₐ[κ] Ω} (bi : Function.Bijective φ) (l : ℕ) : Function.Bijective (φ ^ l : Ω →ₐ[κ] Ω) :=
  AlgHom.coe_pow φ l ▸ bi.iterate l

theorem pull (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.eNNRealIdentity x) (bi : Function.Bijective φ) (hq : Prime q)
    (algebraMapIdentity_5 : SubfieldWittVectorCondition q) (e : eval x q = 0) (hu : prodGt q ⊆ isAlgClosedIsLocalRing κ {u}) (al : prodGt q ⊆ isAlgClosedIsLocalRing κ (Set.range x)) (d : q ∣ up Ω f (aevalEquivEqMinpoly φ q))
    (hy : f.eNNRealIdentity y = f.eNNRealIdentity x) : ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = y ∧ ∀ c ∈ prodGt q, σ (φ c) = φ c := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Ω ≃ₐ[κ] Ω, φ = Φ.toAlgHom := ⟨.ofBijective φ bi, rfl⟩
  obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (k := κ) (y := x) (y' := y) (((RingHom.injective_iff_ker_eq_bot _).1 h).trans
    (eq_bot_iff.2 fun P hP => by_contra fun n => by
      obtain ⟨p, p1, p2⟩ := f.pullToRingHom P
      refine Ideal.comap_ne_bot_of_root_mem n hP p1.ne_zero p2 (eq_bot_iff.2 fun A a => ?_)
      exact (map_eq_zero_iff _ (h.map' bi.1)).1 (by rw [hφ, ← hy, ← f.aevalIdentity_22]; exact a)).symm)
  haveI := (prodGt_22 q).to_subtype
  obtain ⟨σ, hσ⟩ := existsHaveIFin (H := {σ : Ω ≃ₐ[κ] Ω // σ ∘ x = x}) (fun σ (c : prodGt q) => σ.1 c)
    ((Set.Finite.pi' fun c : prodGt q => Polynomial.rootSet_finite (minpoly (adjoin κ (Set.range x)) c.1) Ω).subset (by
      rintro _ ⟨σ, rfl⟩ c
      refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (closureIffIsAlgebraic.1 (al c.2)).isIntegral)).2 ?_
      exact (Polynomial.aeval_algHom_apply (⟨σ.1.toAlgHom.toRingHom, fun a => (adjoin_le_iff (T := fixedField (MulAction.stabilizer _ x))).2
        (by rintro _ ⟨i, rfl⟩ g; exact congrFun g.2 i) a.2 ⟨σ.1, σ.2⟩⟩ : Ω →ₐ[adjoin κ (Set.range x)] Ω) c.1 _).trans
        (by rw [minpoly.aeval, map_zero])))
    (fun σ => ⟨Φ⁻¹ * (τ * (σ.1 * Φ)), funext fun i => Φ.symm_apply_eq.2 (by
      have := kroneckerMapApplyOneApplyEq (τ * σ.1).toAlgHom f x
      rw [show (τ * σ.1).toAlgHom ∘ x = y from (congrArg (τ ∘ ·) σ.2).trans hτ, hy, ← hφ] at this
      exact congrFun this i)⟩) (fun a b k => funext fun ⟨_, α, β, rfl⟩ => by
      have k1Impl : ∀ c ∈ prodGt (aevalEquivEqMinpoly Φ.toAlgHom q), (a.1⁻¹ * b.1).toAlgHom c = c := by
        rintro _ ⟨α, β, rfl⟩
        rw [coeffIdentity_19]
        exact a.1.symm_apply_eq.2 (τ.injective (Φ⁻¹.injective (congrFun k ⟨_, α, β, rfl⟩))).symm
      have k2Impl : (a.1⁻¹ * b.1).toAlgHom ∘ x = x := funext fun i => a.1.symm_apply_eq.2 ((congrFun b.2 i).trans (congrFun a.2 i).symm)
      have p := primeInProof_12 bi hq
      have := coeffIdentity_49 (evalLeUniv (u := Φ u) (.mapNeZeroIffIsHomogeneousX h) hq (primeInProof_12 (σ := (a.1⁻¹ * b.1).toAlgHom) (a.1⁻¹ * b.1).bijective hq) e
        (by have := evalIdentity_51 (a.1⁻¹ * b.1).toAlgHom x q; rwa [k2Impl, e, map_zero] at this) p (algebraMapIdentity_11 _ algebraMapIdentity_5).1
        (prodGtInclusion_2 Φ.toAlgHom hu) d
        ((_root_.map_dvd _ d).trans (((logDet_3 p.ne_zero subset_rfl).up f).mulIdentity_10 _ k1Impl).dvd)) α β
      rw [coeffIdentity_19] at this
      exact (a.1.symm_apply_eq.1 this).symm) ⟨1, rfl⟩
  exact ⟨τ * σ.1, (congrArg (τ ∘ ·) σ.2).trans hτ, fun c hc => Φ.symm_apply_eq.1 (congrFun hσ ⟨c, hc⟩)⟩

omit [CharZero κ] in
theorem bijectiveInProof_11 {φ : Ω →ₐ[κ] Ω} (h : FramePlaceDimDimData.Lift f.F x φ) : Function.Bijective φ := ⟨φ.injective, fun a => by
  haveI : IsAlgClosed φ.fieldRange := .of_ringEquiv Ω _ (AlgEquiv.ofInjectiveField φ).toRingEquiv
  have k : a ∈ isAlgClosedIsLocalRing κ φ.fieldRange := mBound_2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, p1, p2⟩ := f.pullToRingHom (X i)
    refine closureIffIsAlgebraic.2 (IsIntegral.isAlgebraic ⟨p.map (aeval fun j => (⟨φ (x j), subset_adjoin _ _ ⟨_, rfl⟩⟩ :
      adjoin κ (φ.fieldRange : Set Ω))).toRingHom, p1.map _, ?_⟩)
    have := congrArg (aeval x).toRingHom p2
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, ← this]
    congr 1
    · refine ringHom_ext (fun c => ?_) fun j => ?_
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_C _ c)).trans (((aeval x).comp f.pull).commutes c).symm
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_X _ j)).trans ((h.app j).trans (congrArg (aeval x) (bind₁_X_right _ j)).symm)
    · exact (aeval_X _ _).symm) (closureIffIsAlgebraic.2 (h.alg a))
  rw [closureIffIsAlgebraic, adjoin_self] at k
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible k.isIntegral))
  exact c.2⟩

theorem matrixAdjoinIff : PullCondition_2 := fun matrixInProof_23 _ _ _ _ _ _ _ _ _ _ d b _ h => ⟨fun _ m e => ⟨fun _ c => closureIffIsAlgebraic.1 (prodGtInclusion d (.mapNeZeroIffIsHomogeneousX h) m e c),
  adjoinIff.2 ((uNotMemProdGt d h m e).imp fun _ k => ⟨subset_adjoin _ _ k.1, mt emptyIffIsAlgebraic.2 k.2.1, k.2.2⟩)⟩,
  fun _ a bi => (qDvdPow_2 matrixInProof_23 d b h (funext a) bi).imp fun l k => ⟨k.1, fun q m e => ⟨k.2 q m e, fun _ ⟨α, β, c⟩ =>
    mvPolynomialIffMatrix matrixInProof_23 m.1 (primeInProof_12 (bijectiveInProof_13 bi l) m.1) (k.2 q m e) ⟨α, β, c ▸ (coeffIdentity_19 _ q α β).symm⟩⟩⟩⟩
theorem adjoinIffElim : MatrixPullCondition := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hq algebraMapIdentity_5 e t d _ hy => (adjoinIff.1 t).elim fun _ k =>
  pull h.ind (funext h.app) (bijectiveInProof_11 h) hq algebraMapIdentity_5 e k.2.2 (fun c _ => closureIffIsAlgebraic.2 (h.alg c)) d hy

end
end ProjectiveDynamics.W
