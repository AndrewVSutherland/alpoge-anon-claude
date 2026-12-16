import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
import P.TranscendenceValuations.CurveOrbitPoints.FractionRingTranscendentalAlgebraMapIff
import P.TranscendenceValuations.CurveOrbitPoints.CardBound
import P.TranscendenceValuations.CurveOrbitPoints.Closed
import P.TranscendenceValuations.UltraproductPlaces.IntermediateField
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.W
open MvPolynomial IntermediateField FunctionFieldHeights ProjectiveDynamics.CurveOrbitUltraproduct
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

abbrev isAlgClosedIsLocalRing (κ : Type) [Field κ] [Algebra κ Ω] (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid κ Ω).closure s
theorem closureIffIsAlgebraic {s : Set Ω} {a : Ω} : a ∈ isAlgClosedIsLocalRing κ s ↔ IsAlgebraic (adjoin κ s) a := by
  rw [isAlgebraic_adjoin_iff, isAlgClosedIsLocalRing, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem mBound_2 {s t : Set Ω} (h : s ⊆ isAlgClosedIsLocalRing κ t) : isAlgClosedIsLocalRing κ s ⊆ isAlgClosedIsLocalRing κ t := Matroid.closure_subset_closure_of_subset_closure h
theorem intermediateFieldSubsetClosure {s : Set Ω} {a : Ω} (h : a ∈ adjoin κ s) : a ∈ isAlgClosedIsLocalRing κ s := closureIffIsAlgebraic.2 (isAlgebraic_algebraMap (⟨a, h⟩ : adjoin κ s))
theorem sInclusion (s : Set Ω) : s ⊆ isAlgClosedIsLocalRing κ s := fun _ h => intermediateFieldSubsetClosure (subset_adjoin _ _ h)
theorem emptyIffIsAlgebraic {a : Ω} : a ∈ isAlgClosedIsLocalRing κ ∅ ↔ IsAlgebraic κ a := by
  rw [closureIffIsAlgebraic, adjoin_empty]
  exact ⟨fun h => h.restrictScalars κ, fun h => h.tower_top _⟩
theorem starIdentity {a b c d e : Ω} (hc : c ∉ isAlgClosedIsLocalRing κ ∅) (hd : d ∉ isAlgClosedIsLocalRing κ {c}) (h : {e, d, c} ⊆ isAlgClosedIsLocalRing κ {a, b}) : e ∈ isAlgClosedIsLocalRing κ {d, c} :=
  by_contra fun n => by
    have := ((Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans
      (Set.encard_insert_le _ _))
    rw [Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, n⟩, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hd⟩,
      ← insert_empty_eq c, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hc⟩, Matroid.eRk_empty, Set.encard_singleton] at this
    exact absurd this (by decide)
theorem adjoinIff {s : Set Ω} : algebraicIndependentEqZero κ s = 1 ↔ ∃ u ∈ adjoin κ s, Transcendental κ u ∧ s ⊆ isAlgClosedIsLocalRing κ {u} := by
  have k : ∀ u a : adjoin κ s, IsAlgebraic (Algebra.adjoin κ (Set.range fun _ : Unit => u)) a ↔ a.1 ∈ isAlgClosedIsLocalRing κ {u.1} := fun u a => by
    have e := (Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective
    rw [closureIffIsAlgebraic, isAlgebraic_adjoin_iff, Set.range_const, show Algebra.adjoin κ {u.1} = (Algebra.adjoin κ {u}).map (adjoin κ s).val by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl]
    exact (isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective)
      (adjoin κ s).val Subtype.val_injective (by ext; rfl)).symm
  have t : ∀ u : adjoin κ s, AlgebraicIndependent κ (fun _ : Unit => u) ↔ Transcendental κ u.1 := fun u =>
    algebraicIndependent_unique_type_iff.trans (transcendental_algebraMap_iff (A := Ω) Subtype.val_injective).symm
  constructor
  · intro h
    obtain ⟨ι, v, hvImpl⟩ := exists_isTranscendenceBasis' κ (adjoin κ s)
    obtain ⟨e⟩ := Cardinal.eq.1 ((hvImpl.cardinalMk_eq_trdeg.trans h).trans Cardinal.mk_unit.symm)
    have w := (isTranscendenceBasis_equiv e.symm).2 hvImpl
    exact ⟨_, (v (e.symm ())).2, (t _).1 w.1, fun a ha => (k _ ⟨a, subset_adjoin _ _ ha⟩).1 (w.isAlgebraic.isAlgebraic _)⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ((((t ⟨u, hu⟩).2 h1).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => (k _ a).2 (mBound_2 h2 (intermediateFieldSubsetClosure a.2))⟩).cardinalMk_eq_trdeg).symm.trans Cardinal.mk_unit

theorem conj [IsAlgClosed Ω] {a b : Ω} (h : ∀ p : Polynomial κ, Polynomial.aeval a p = 0 ↔ Polynomial.aeval b p = 0) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ a = b := by
  have e : ∀ (c : Ω) (P : MvPolynomial Unit κ), aeval (fun _ => c) P = Polynomial.aeval c (aeval (fun _ => Polynomial.X) P) :=
    fun c P => by rw [comp_aeval_apply]; simp
  exact (ValuationHeightToolkit.D.subgroupEquiv_2 (y := fun _ : Unit => a) (y' := fun _ => b) (Ideal.ext fun P => by
    simp only [colLeSpan, RingHom.mem_ker, e, h])).imp fun σ h => congrFun h ()
theorem isAlgebraicInProof_40 [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : (Set.range fun σ : Ω ≃ₐ[κ] Ω => σ a).Finite) : IsAlgebraic κ a :=
  by_contra fun n => Set.infinite_range_of_injective (f := fun c : κ => a + algebraMap κ Ω c)
    (fun _ _ e => (algebraMap κ Ω).injective (add_left_cancel e)) (h.subset (by
      rintro _ ⟨c, rfl⟩
      have m : Transcendental κ (a + algebraMap κ Ω c) := fun e => n (by simpa using e.sub (isAlgebraic_algebraMap c))
      exact conj fun p => ⟨fun e => by simp [_root_.transcendental_iff.1 n p e], fun e => by simp [_root_.transcendental_iff.1 m p e]⟩))
theorem aevalEqU [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : ∀ σ : Ω ≃ₐ[κ] Ω, σ a = a) : a ∈ (algebraMap κ Ω).range := by
  classical
  have i := (isAlgebraicInProof_40 ((Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact h σ))).isIntegral
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos i))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible i).separable (IsAlgClosed.splits _)]
  have k : ∀ b : (minpoly κ a).rootSet Ω, b.1 = a := fun b => by
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (Polynomial.aeval_eq_zero_of_mem_rootSet b.2) (minpoly.monic i)
    obtain ⟨σ, hσ⟩ := conj (κ := κ) (a := a) (b := b) fun p => by rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← e]
    exact hσ.symm.trans (h σ)
  exact Fintype.card_le_one_iff.2 fun b c => Subtype.ext ((k b).trans (k c).symm)

variable (κ) in
def AddSubmonoidAevalCondition (x : Fin 3 → Ω) : Prop := ∀ A : addSubmonoidInProof κ 2, SubfieldWittVectorCondition A → aeval x A ≠ 0
variable {x y : Fin 3 → Ω} {f : EncPrimrecCondition κ 2} {q q' A : addSubmonoidInProof Ω 2} {b : ℕ}
theorem AddSubmonoidAevalCondition.mapNeZeroIffIsHomogeneousX (h : AlgebraicIndependent κ x) : AddSubmonoidAevalCondition κ x := fun _ a => (map_ne_zero_iff _ h).2 a.1
theorem AddSubmonoidAevalCondition.evalIffFilter (h : AddSubmonoidAevalCondition κ x) (i) : x i ≠ 0 := by simpa using h _ (SubfieldWittVectorCondition.totalDegreeEqM (isHomogeneous_X κ i) (X_ne_zero i)).1
theorem AddSubmonoidAevalCondition.smul (h : AddSubmonoidAevalCondition κ x) {c : Ω} (hc : c ≠ 0) : AddSubmonoidAevalCondition κ (c • x) := fun A a => by
  rw [mvPolynomialIdentity_14 a.2]; exact mul_ne_zero (pow_ne_zero _ hc) (h A a)
theorem closureInclusion (h : x 0 ≠ 0) : totalDegreeEqAeval x ⊆ isAlgClosedIsLocalRing κ {x 1 / x 0, x 2 / x 0} := by
  have m : ∀ i, x i / x 0 ∈ adjoin κ {x 1 / x 0, x 2 / x 0} := fun i => by
    fin_cases i
    · exact (div_self h).symm ▸ one_mem _
    · exact subset_adjoin _ _ (.inl rfl)
    · exact subset_adjoin _ _ (.inr rfl)
  rintro _ ⟨i, j, rfl⟩
  exact intermediateFieldSubsetClosure (div_div_div_cancel_right₀ h (x i) (x j) ▸ div_mem (m i) (m j))
theorem AddSubmonoidAevalCondition.notIndAlgebraicIndependent (h : AddSubmonoidAevalCondition κ x) (u : Ω) : ¬ totalDegreeEqAeval x ⊆ isAlgClosedIsLocalRing κ {u} := fun c => by
  have ind : AlgebraicIndependent κ fun i : Fin 2 => x i.succ / x 0 := algebraicIndependent_iff.2 fun P e => by
    obtain ⟨G, g1, g2⟩ := aevalIdentity_151 (rename Fin.succ P) 0 le_rfl
    have g0Impl : G = 0 := by_contra fun n => h.smul (inv_ne_zero (h.evalIffFilter 0)) G (SubfieldWittVectorCondition.totalDegreeEqM g1 n).1 (by
      rw [g2 _ _ (inv_mul_cancel₀ (h.evalIffFilter 0)), aeval_rename, ← e]
      exact congrArg (aeval · P) (funext fun i => (div_eq_inv_mul _ _).symm))
    have := g2 _ (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) rfl
    rwa [g0Impl, map_zero, aeval_rename, show (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) ∘ Fin.succ = X from rfl,
      aeval_X_left_apply, eq_comm] at this
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range
    (by rintro _ ⟨i, rfl⟩; exact c ⟨_, _, rfl⟩)).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [ind.injective.encard_range, Set.encard_singleton] at this
  simp at this
theorem algebraMapIdentity_11 {Ω' σ : Type} [Field Ω'] (j : Ω →+* Ω') {A : MvPolynomial σ Ω} (h : SubfieldWittVectorCondition A) :
    SubfieldWittVectorCondition (MvPolynomial.map j A) ∧ (MvPolynomial.map j A).totalDegree = A.totalDegree :=
  SubfieldWittVectorCondition.totalDegreeEqM (h.2.map j) ((map_ne_zero_iff _ (map_injective j j.injective)).2 h.1)
abbrev aevalEquivEqMinpoly (σ : Ω →ₐ[κ] Ω) : addSubmonoidInProof Ω 2 →+* addSubmonoidInProof Ω 2 := MvPolynomial.map (σ : Ω →+* Ω)
theorem mapBindMvPolynomialEq (σ : Ω →ₐ[κ] Ω) (f : EncPrimrecCondition κ 2) (r : addSubmonoidInProof Ω 2) : aevalEquivEqMinpoly σ (up Ω f r) = up Ω f (aevalEquivEqMinpoly σ r) := by
  simp only [up, map_bind₁, MvPolynomial.map_map, AlgHom.comp_algebraMap]
theorem primeInProof_12 {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : Prime q) : Prime (aevalEquivEqMinpoly σ q) :=
  (MulEquiv.prime_iff (mapEquiv _ (RingEquiv.ofBijective (σ : Ω →+* Ω) hσ))).2 h
theorem subalgebraCondition_2 {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : SubalgebraCondition f b q) : SubalgebraCondition f b (aevalEquivEqMinpoly σ q) :=
  ⟨primeInProof_12 hσ h.1, (algebraMapIdentity_11 _ h.2.1).1, fun i => (h.2.2 i).elim fun r ⟨a, c, d⟩ =>
    ⟨_, (algebraMapIdentity_11 _ a).1, (algebraMapIdentity_11 _ a).2.trans_le c, mapBindMvPolynomialEq σ _ r ▸ _root_.map_dvd (aevalEquivEqMinpoly σ) d⟩⟩
theorem coeffIdentity_49 (h : Associated q q') (α β) : q'.coeff α / q'.coeff β = q.coeff α / q.coeff β := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [e, mul_comm, coeff_C_mul, coeff_C_mul, mul_div_mul_left _ _ hc.ne_zero]
theorem cNeMul_2 (σ : Ω →ₐ[κ] Ω) (h0 : q ≠ 0) (h : ∀ c ∈ prodGt q, σ c = c) : ∃ c, c ≠ 0 ∧ aevalEquivEqMinpoly σ q = C c * q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h0
  have n := (_root_.map_ne_zero σ).2 hβ
  refine ⟨σ (q.coeff β) / q.coeff β, div_ne_zero n hβ, MvPolynomial.ext _ _ fun α => ?_⟩
  have := h _ ⟨α, β, rfl⟩
  rw [map_div₀, div_eq_iff n] at this
  rw [coeff_map, coeff_C_mul]
  exact this.trans (by ring)
variable (κ) in
def logDet (s : Set Ω) (A : addSubmonoidInProof Ω 2) : Prop := ∀ σ : Ω →ₐ[κ] Ω, (∀ a ∈ s, σ a = a) → ∃ c, c ≠ 0 ∧ aevalEquivEqMinpoly σ A = C c * A
theorem logDet_3 {s : Set Ω} (h0 : q ≠ 0) (h : prodGt q ⊆ s) : logDet κ s q := fun σ e => cNeMul_2 σ h0 fun c hc => e c (h hc)
theorem evalIdentity_51 (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → Ω) (q : addSubmonoidInProof Ω 2) : eval (σ ∘ y) (aevalEquivEqMinpoly σ q) = σ (eval y q) :=
  (map_eval (σ : Ω →+* Ω) y q).symm

variable [IsAlgClosed κ]
variable (Ω) in
def toAffinePoint {N : ℕ} (f : EncPrimrecCondition κ N) : EncPrimrecCondition Ω N where
  F i := MvPolynomial.map (algebraMap κ Ω) (f.F i)
  d := f.d
  d_pos := f.d_pos
  hom i := (f.hom i).map (algebraMap κ Ω)
  hYEqZero y h := by_contra fun c => f.valueNeZero_29 c (funext fun i => by rw [EncPrimrecCondition.eNNRealIdentity, aeval_def, ← eval_map, h, Pi.zero_apply])
theorem aevalMapAlgebraMapMvPolynomialEq (f : EncPrimrecCondition κ 2) (y : Fin 3 → Ω) : (toAffinePoint Ω f).eNNRealIdentity y = f.eNNRealIdentity y := funext fun i => aeval_map_algebraMap Ω y (f.F i)
theorem mvPolynomialIdentity_515 (f : EncPrimrecCondition κ 2) : (toAffinePoint Ω f).arithmeticEqMvPolynomial = MvPolynomial.map (algebraMap κ Ω) f.arithmeticEqMvPolynomial := by
  rw [EncPrimrecCondition.arithmeticEqMvPolynomial, EncPrimrecCondition.arithmeticEqMvPolynomial, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem aevalIdentity_51 (f : EncPrimrecCondition κ 2) (y : Fin 3 → Ω) (r : addSubmonoidInProof Ω 2) : eval y (up Ω f r) = eval (f.eNNRealIdentity y) r :=
  ((toAffinePoint Ω f).aevalIdentity_22 y r).trans (by rw [aevalMapAlgebraMapMvPolynomialEq]; rfl)
theorem pullDPosIdentity_2 (f g : EncPrimrecCondition κ 2) (r : addSubmonoidInProof Ω 2) : up Ω (f.pullDPos g) r = up Ω f (up Ω g r) :=
  (congrArg (bind₁ · r) (funext fun _ => map_bind₁ _ _ _)).trans ((toAffinePoint Ω f).pullDPosEqPull (toAffinePoint Ω g) r)
omit [IsAlgClosed κ] in
theorem onePointIdentity_2 (f : EncPrimrecCondition κ 2) (r : addSubmonoidInProof Ω 2) : up Ω (f.pow 0) r = r := by simp [up, EncPrimrecCondition.pow, EncPrimrecCondition.ackMembership]
theorem AddSubmonoidAevalCondition.eNNRealIdentity (h : AddSubmonoidAevalCondition κ x) (f : EncPrimrecCondition κ 2) : AddSubmonoidAevalCondition κ (f.eNNRealIdentity x) := fun A a => f.aevalIdentity_22 x A ▸ h _ (f.pullEqTotalDegree a).1
theorem AddSubmonoidAevalCondition.pullDivisibilityAevalIdentity (h : AddSubmonoidAevalCondition κ (f.eNNRealIdentity x)) : AddSubmonoidAevalCondition κ x := fun A a e => by
  obtain ⟨U, u, V, d⟩ := f.pullDivisibility a
  exact h U u (by rw [← f.aevalIdentity_22, d, map_mul, e, zero_mul])
variable [CharZero κ]
theorem AddSubmonoidAevalCondition.arithmeticEqMvPolynomial (h : AddSubmonoidAevalCondition κ x) (f : EncPrimrecCondition κ 2) : eval x (toAffinePoint Ω f).arithmeticEqMvPolynomial ≠ 0 := by
  rw [mvPolynomialIdentity_515, eval_map]
  exact h _ (SubfieldWittVectorCondition.totalDegreeEqM f.isHomogeneousInProof_2 f.valueNeZero_18).1
variable [IsAlgClosed Ω]
omit [IsAlgClosed κ] in
theorem mvPolynomialNeAeval (s : Set Ω) (h : SubfieldWittVectorCondition q) (hA : SubfieldWittVectorCondition A) (c : IsRelPrime q A) (hs : logDet κ s q) (hs' : logDet κ s A)
    (e : eval y q = 0) (e' : eval y A = 0) : totalDegreeEqAeval y ⊆ isAlgClosedIsLocalRing κ s := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  rintro _ ⟨i, j, rfl⟩
  by_cases n : y j = 0
  · exact intermediateFieldSubsetClosure (by rw [n, div_zero]; exact zero_mem _)
  refine closureIffIsAlgebraic.2 (isAlgebraicInProof_40 (((evalIdentity_125 h hA c j).image (· i)).subset ?_))
  rintro _ ⟨σ, rfl⟩
  have k : ∀ G : addSubmonoidInProof Ω 2, SubfieldWittVectorCondition G → logDet κ s G → eval y G = 0 →
      eval ((σ.restrictScalars κ).toAlgHom ∘ ((y j)⁻¹ • y)) G = 0 := fun G g a e => by
    obtain ⟨c, c0, d⟩ := a (σ.restrictScalars κ).toAlgHom fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
    have := evalIdentity_51 (σ.restrictScalars κ).toAlgHom ((y j)⁻¹ • y) G
    rw [d, map_mul, eval_C, show eval ((y j)⁻¹ • y) G = 0 from (mvPolynomialIdentity_14 g.2 _ _).trans (mul_eq_zero_of_right _ e),
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  exact ⟨_, ⟨by simp [n], k q h hs e, k A hA hs' e'⟩,
    by simp [div_eq_inv_mul]⟩

theorem qDvdG (d2 : 2 ≤ f.d) (b : ℕ) (h : AddSubmonoidAevalCondition κ x) : ∃ G : addSubmonoidInProof Ω 2, G ≠ 0 ∧ ∀ q, SubalgebraCondition f b q → eval x q = 0 → q ∣ G := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨g, hg⟩ : ∃ g, g = f.pow (b * b * b) := ⟨_, rfl⟩
  have fin : {z : Fin 3 → Ω | g.eNNRealIdentity z = g.eNNRealIdentity x}.Finite := by
    choose p p1 p2 using fun i => g.pullToRingHom (X i)
    refine (Set.Finite.pi' fun i => ((p i).map (aeval (g.eNNRealIdentity x)).toRingHom).roots.finite_toSet).subset fun z hz i =>
      (Polynomial.mem_roots ((p1 i).map _).ne_zero).2 ?_
    have := congrArg (aeval z).toRingHom (p2 i)
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, ← this]
    congr 1
    · exact RingHom.ext fun A => (g.aevalIdentity_22 z A).symm
    · exact (aeval_X _ _).symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → Ω), ∀ z, z ∈ S ↔ ∃ w, g.eNNRealIdentity w = g.eNNRealIdentity x ∧ (w 0)⁻¹ • w = z :=
    ⟨(fin.image _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  have subringInProof_22 : ∀ w, g.eNNRealIdentity w = g.eNNRealIdentity x → AddSubmonoidAevalCondition κ w := fun w e => .pullDivisibilityAevalIdentity (f := g) (e ▸ h.eNNRealIdentity g)
  have key : ∀ q, SubalgebraCondition f b q → eval x q = 0 → ∀ q', SubalgebraCondition f b q' → (∀ z ∈ S, eval z q = 0 → eval z q' = 0) → q ∣ q' := by
    intro q m e q' m' sub
    have dg : ∀ q : addSubmonoidInProof Ω 2, SubalgebraCondition f b q → q.totalDegree ≤ b := fun q m => (m.2.2 0).elim fun r ⟨a, c, d⟩ =>
      (totalDegree_le_of_dvd_of_isDomain (onePointIdentity_2 f r ▸ d) a.1).trans c
    obtain ⟨P', a'⟩ := C.polynomialEqEval m.2.1 m.1
    obtain ⟨r, r1, r2, addBound⟩ := m.2.2 (b * b * b)
    obtain ⟨H, h1, h2, h3⟩ := primeEqZero ((toAffinePoint Ω g).eNNRealIdentity P'.y) r r1.1 (((toAffinePoint Ω g).aevalIdentity_22 _ _).symm.trans
      ((P'.mvPolynomialIffPowerSeries ((toAffinePoint Ω g).pullIsHomogeneous r1.2)).2 (a'.dvd.trans (hg ▸ addBound))))
    obtain ⟨P, a⟩ := C.polynomialEqEval (r1.actionInProof h2) h1
    obtain ⟨o⟩ := C.overInProof_4 (toAffinePoint Ω g) (P' := P') (P := P) (((P'.mvPolynomialIffPowerSeries ((toAffinePoint Ω g).pullIsHomogeneous
      (r1.actionInProof h2).2)).1 (((toAffinePoint Ω g).aevalIdentity_22 _ _).trans h3)).trans (_root_.map_dvd _ a.symm.dvd))
    have z0 : ∀ {G G' : addSubmonoidInProof Ω 2} {z}, G ∣ G' → eval z G = 0 → eval z G' = 0 := fun d e =>
      zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval _) d)
    obtain ⟨v, hvImpl⟩ := P'.valuationEqIdeal (fun c => h.evalIffFilter 0 (congrFun c 0)) (z0 a'.symm.dvd e)
    have le := o.cardBound_22 (finrankBound o.φ v) (S.filter fun z => eval z q = 0) fun w hw => by
      obtain ⟨z, hz⟩ := w.aevalEqMvPolynomial P'.valueNeZero_94
      obtain ⟨c, hc⟩ := (hw ▸ o.valuationLtOne_4 hz).isomorphicImpl (o.valuationLtOne_4 hvImpl)
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c g.d_pos
      rw [aevalMapAlgebraMapMvPolynomialEq, aevalMapAlgebraMapMvPolynomialEq, ← g.powIdentity_11] at hc
      have p := subringInProof_22 _ hc.symm
      have n := inv_ne_zero (p.evalIffFilter 0)
      have ce : w.AlgebraMapCondition_3 P'.y (((t • z) 0)⁻¹ • t • z) := by
        obtain ⟨-, c, hc⟩ := hz
        refine ⟨fun e => (p.smul n).evalIffFilter 0 (congrFun e 0), (((t • z) 0)⁻¹ * t) • c, fun i => ?_⟩
        convert (hc i).smul (((t • z) 0)⁻¹ * t) using 1
        simp [Algebra.smul_def, mul_sub, mul_assoc]
      refine ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨_, hc.symm, rfl⟩, (ce.aevalIff_9 m.2.1.2).1 ((PlaceImpl.aevalIff_9 m.2.1.2).2 ?_)⟩, ce,
        (p.smul n).arithmeticEqMvPolynomial g⟩
      rw [(P'.mvPolynomialIffPowerSeries m.2.1.2).2 a'.dvd]
      exact w.genInProof_2 _
    have e1 := o.rankBound_3
    have e2 : P.e ≤ b := (totalDegree_le_of_dvd_of_isDomain (a.dvd.trans h2) r1.1).trans r2
    have e3Impl : P'.e ≤ b := (totalDegree_le_of_dvd_of_isDomain a'.dvd m.1.ne_zero).trans (dg q m)
    have e4 : b * b * b < (toAffinePoint Ω g).d := by rw [hg]; exact (Nat.lt_pow_self d2).trans_eq (f.powIdentity_24 _).symm
    have one : ∀ z : S.filter fun z => eval z q = 0, z.1 0 = 1 := fun z => by
      obtain ⟨w, a, c⟩ := (hS _).1 (Finset.mem_filter.1 z.2).1
      exact c ▸ inv_mul_cancel₀ ((subringInProof_22 w a).evalIffFilter 0)
    refine a'.symm.dvd.trans (P'.aDivisibility_2 m'.2.1.2 Finset.univ (fun z : S.filter fun z => eval z q = 0 => z.1) ?_
      (fun z c => one_ne_zero ((one z).symm.trans (congrFun c 0))) (fun i j n c e => n (Subtype.ext ?_))
      (fun z _ => z0 a'.symm.dvd (Finset.mem_filter.1 z.2).2) fun z _ => (Finset.mem_filter.1 z.2).elim (sub _))
    · rw [Finset.card_univ, Fintype.card_coe]
      refine (Nat.mul_le_mul (dg q' m') e3Impl).trans_lt (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := b) ?_) le)
      exact e4.trans_le ((Nat.le_mul_of_pos_right _ P'.valuePos).trans (e1.ge.trans (Nat.mul_le_mul_left _ e2)))
    · rw [e, show c = 1 by simpa [one] using (congrFun e 0).symm, one_smul]
  have ch : ∀ Z : Finset (Fin 3 → Ω), ∃ G : addSubmonoidInProof Ω 2, G ≠ 0 ∧ ∀ q, SubalgebraCondition f b q → eval x q = 0 →
      (S.filter fun z => eval z q = 0) = Z → q ∣ G := fun Z => by
    by_cases e : ∃ q', SubalgebraCondition f b q' ∧ (S.filter fun z => eval z q' = 0) = Z
    · obtain ⟨q', m', e⟩ := e
      exact ⟨q', m'.1.ne_zero, fun q m a c => key q m a q' m' fun z hz d =>
        (Finset.mem_filter.1 ((c.trans e.symm).subset (Finset.mem_filter.2 ⟨hz, d⟩))).2⟩
    · exact ⟨1, one_ne_zero, fun q m _ c => absurd ⟨q, m, c⟩ e⟩
  choose G g1 g2 using ch
  exact ⟨∏ Z ∈ S.powerset, G Z, Finset.prod_ne_zero_iff.2 fun Z _ => g1 Z, fun q m a => (g2 _ q m a rfl).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))⟩

theorem matroidInProof : SubmoduleMatrixAlgebraicCondition_2 := fun _ _ _ _ _ _ _ _ _ d b _ h => qDvdG d b (.mapNeZeroIffIsHomogeneousX h)

end
end ProjectiveDynamics.W
