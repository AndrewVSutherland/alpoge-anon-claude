import P.AbcPolynomialMethod.WittTaylorShifts.Shift

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} {m : ℕ}

private lemma valuePos_35 [Fact p.Prime] {σ : Type} (v : elimInr fun _ : σ => m + 1) :
    0 < depInProof_2 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma hermiteCondition {σ S : Type} [CommRing S] {a b : ℕ} {P : idealMvPowerSeries S fun _ : σ => m + 1}
    (h : HermiteCondition p m a P) (hb : b ≤ a) : HermiteCondition p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma memUnionSupportAdd {σ S : Type} [CommRing S] {a : ℕ} {P R : idealMvPowerSeries S fun _ : σ => m + 1}
    (hP : HermiteCondition p m a P) (hR : HermiteCondition p m a R) : HermiteCondition p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma sumMembership_6 {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → idealMvPowerSeries S fun _ : σ => m + 1) (h : ∀ i ∈ s, HermiteCondition p m a (P i)) :
    HermiteCondition p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionSupportAdd (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma memAddSupportMul {σ S : Type} [CommRing S] {a b : ℕ} {P R : idealMvPowerSeries S fun _ : σ => m + 1}
    (hP : HermiteCondition p m a P) (hR : HermiteCondition p m b R) : HermiteCondition p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma finsuppGtDep_2 {σ S : Type} [CommRing S] (d : ProjectiveVarietiesCondition fun _ : σ => m + 1) (r : S) :
    HermiteCondition p m (Finsupp.weight (fun v => depInProof_2 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma valueEqZero_350 {σ S : Type} [CommRing S] {w : ℕ} {P : idealMvPowerSeries S fun _ : σ => m + 1}
    (h : HermiteCondition p m (w + 1) P) : zMemRange p m w P = 0 := by
  ext d
  simp only [zMemRange, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma mvPolynomialMemSupportIff [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : idealMvPowerSeries S fun _ : σ => m + 1} (h : constantCoeff P = 0) : HermiteCondition p m 1 P := by
  classical
  intro d hd
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.1 hd0Impl
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 hvImpl
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • depInProof_2 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hvImpl (valuePos_35 v).ne')

private lemma constantCoeffEqZero {σ S : Type} [CommRing S] {P : idealMvPowerSeries S fun _ : σ => m + 1}
    (h : HermiteCondition p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma renameElimInr_2 {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (elimInr fun _ : σ => m + 1) → elimInr fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : idealMvPowerSeries S fun _ : σ => m + 1} (h : HermiteCondition p m a P) : HermiteCondition p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine sumMembership_6 _ _ fun d hd => ?_
  rw [rename_monomial]
  refine hermiteCondition (finsuppGtDep_2 _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma sumIdentity_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : elimInr fun _ : ι => m + 1) :
    natDegreeNeEval p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : elimInr fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    natDegreeNeEval p m J (C a : idealMvPowerSeries S fun _ : ι => m + 1) = C a := by
  unfold natDegreeNeEval
  rw [aeval_C, algebraMap_eq]

private lemma mulEqElimInr {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : elimInr fun _ : ι => m + 1) :
    natDegreeNeEval p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : elimInr fun _ : κ => m + 1)) := by
  rw [map_mul, coeffEqZero_3, sumIdentity_35, Finset.mul_sum]
  rfl

private lemma mvPolynomialIdentity_63 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : idealMvPowerSeries S fun _ : ι => m + 1) :
    (natDegreeNeEval p m A P).map f = natDegreeNeEval p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [coeffEqZero_3, MvPolynomial.map_C, MvPolynomial.map_C, coeffEqZero_3]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (sumIdentity_35 A v)).trans ?_).trans
      (congrArg (natDegreeNeEval p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [sumIdentity_35, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma sumIdentity_25 [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : idealMvPowerSeries S fun _ : ι => m + 1) :
    natDegreeNeEval p m B (natDegreeNeEval p m A P) = natDegreeNeEval p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, sumIdentity_35, sumIdentity_35, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    mulEqElimInr B _ (⟨(k, v.1.2), v.2⟩ : elimInr fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def elimInr_48 {σ τ : Type} (v : elimInr fun _ : τ => m + 1) : elimInr fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def detNeZero_2 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma ofFiniteElim [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pImpl : PrimeCharPCondition_4) {x : Pt p ι S} {A B : ι → κ → S}
    {y y' : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1)} (hy : CharZeroIntermediateFieldCondition_2 p m x A y) (hy' : CharZeroIntermediateFieldCondition_2 p m 0 B y') :
    CharZeroIntermediateFieldCondition_2 p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : CharZeroIntermediateFieldCondition_2 p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : natDegreeNeEval p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : elimInr fun _ : ι ⊕ ι => m + 1)) =
          natDegreeNeEval p m A (X (⟨(l, j), h⟩ : elimInr fun _ : ι => m + 1)) :=
        (sumIdentity_35 _ _).trans (sumIdentity_35 A ⟨(l, j), h⟩).symm
      change HermiteCondition _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : natDegreeNeEval p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : elimInr fun _ : ι ⊕ ι => m + 1)) =
          natDegreeNeEval p m B (X (⟨(l, j), h⟩ : elimInr fun _ : ι => m + 1)) :=
        (sumIdentity_35 _ _).trans (sumIdentity_35 B ⟨(l, j), h⟩).symm
      change HermiteCondition _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (pImpl p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma addGt_52 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pImpl : PrimeCharPCondition_4) (x : Pt p ι S) :
    CharZeroIntermediateFieldCondition_2 p m x (fun _ _ => (0 : S)) (Pt.map C x : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (pImpl p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [Pt.map]

private lemma elimGt_27 [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (pImpl : PrimeCharPCondition_4) :
    CharZeroIntermediateFieldCondition_2 p m (0 : Pt p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => aevalIdentity p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (pImpl p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def renameElimInr_4 (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (idealMvPowerSeries Ω fun _ : κ => m + 1) →ₐ[K] idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (elimInr_48 (σ := ι) (m := m))).restrictScalars K

private lemma wittVectorGt_2 [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1)}
    (h : CharZeroIntermediateFieldCondition_2 p m x J x') :
    CharZeroIntermediateFieldCondition_2 p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (Pt.map ((renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (idealMvPowerSeries Ω fun _ : κ => m + 1) →+* idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have hMvPolynomialEqMkQ : ∀ w : elimInr fun _ : κ => m + 1, φ (X w) = X (elimInr_48 w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (idealMvPowerSeries Ω fun _ : κ => m + 1) →+* idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (idealMvPowerSeries Ω fun _ : κ => m + 1) →+* idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : natDegreeNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (natDegreeNeEval p m J (X v)) := by
    refine (sumIdentity_35 _ _).trans (Eq.trans ?_ (congrArg φ (sumIdentity_35 J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : elimInr fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (hMvPolynomialEqMkQ _))).symm
  change HermiteCondition p m _ ((WittVector.map (φ : (idealMvPowerSeries Ω fun _ : κ => m + 1) →+* idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    natDegreeNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (h v)

private lemma constantCoeffIdentity_9 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1)}
    (h : CharZeroIntermediateFieldCondition_2 p m x J x') (g : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (idealMvPowerSeries Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (idealMvPowerSeries Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have hPolynomialEqEval : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (subfieldIdentity φ x' g).trans
    (congrArg (fun e : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι →ₐ[K] Ω => e g) (evalIdentity_5 fun l => ?_))
  have hz : ∀ v : elimInr fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := constantCoeffEqZero (hermiteCondition (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [sumIdentity_35, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hPolynomialEqEval _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [Pt.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma aevalIdentityEqRename {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) :
    ev K _ (fun l => aevalIdentity p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : elimInr fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : elimInr fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, depEqCoeff]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : elimInr fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : elimInr fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma depIdentity_5 [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (g : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) :
    ev K _ (Pt.map (C : Ω →+* idealMvPowerSeries Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (subfieldIdentity (IsScalarTower.toAlgHom K Ω (idealMvPowerSeries Ω fun _ : σ => m + 1)) x g).symm

private lemma mvPolynomialEqCoeff_2 [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : ProjectiveVarietiesCondition fun _ : ι => m + 1,
      ev K _ (aevalIdentity p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (aevalIdentityEqRename (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [aevalIdentity_10 _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [depIdentity_5, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [pderivIdentity_2, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma finsuppGtDep {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    HermiteCondition p m (Finsupp.weight (fun v => depInProof_2 p m v.1.2) I)
      (ev K _ (fun l => aevalIdentity p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [aevalIdentityEqRename, MvPolynomial.map_monomial, map_one]
  exact renameElimInr_2 (p := p) (S := Ω)
    (fun v : elimInr fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : elimInr fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (finsuppGtDep_2 (p := p) I (1 : Ω))

private lemma shiftInProof_2 [Fact p.Prime] (pImpl : PrimeCharPCondition_4) (subalgebraInProof_50 : PrimeShiftCondition) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) (x : Pt p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : HermiteCondition p m w (shift p m x Q)) (hS : HermiteConditionCondition p m K x J) :
    natDegreeNeEval p m (detNeZero_2 J) (zMemRange p m w (shift p m x Q)) =
      natDegreeNeEval p m (detNeZero_2 (0 : ι → κ → Ω)) (zMemRange p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', hlinImpl, hslImpl⟩ := hS (w + 1)
  let η : Pt p ι (idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => aevalIdentity p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : Pt p ι (idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1) :=
    Pt.map (φ : (idealMvPowerSeries Ω fun _ : κ => m + 1) →+* idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := elimGt_27 (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) pImpl
  have h1 : CharZeroIntermediateFieldCondition_2 p m x (detNeZero_2 J) (xs + η) := by
    have hJImpl : detNeZero_2 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero_2]
    rw [hJImpl]
    exact ofFiniteElim pImpl (wittVectorGt_2 K hlinImpl) hη
  have h0 : CharZeroIntermediateFieldCondition_2 p m x (detNeZero_2 0) (Pt.map C x + η) := by
    have hJImpl : detNeZero_2 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero_2]
    rw [hJImpl]
    exact ofFiniteElim pImpl (addGt_52 (κ := ι ⊕ κ) pImpl x) hη
  rw [← (subalgebraInProof_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero_2 J) (xs + η) w hA h1).2,
    ← (subalgebraInProof_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero_2 0) (Pt.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : idealMvPowerSeries Ω fun _ : ι ⊕ κ => m + 1,
      zMemRange p m w a - zMemRange p m w b = zMemRange p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine valueEqZero_350 ?_
  rw [aevalIdentity_10 xs η Q (Finset.Subset.refl _), aevalIdentity_10 (Pt.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine sumMembership_6 _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := finsuppGtDep (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) :=
      fun g => (subfieldIdentity φ x' g).symm
  rw [hxs, depIdentity_5]
  by_cases hI : Finsupp.weight (fun v => depInProof_2 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← mvPolynomialEqCoeff_2]
      by_contra hNeInProof
      have := hA I (MvPolynomial.mem_support_iff.2 hNeInProof)
      omega
    rw [hc, map_zero, sub_zero]
    exact hermiteCondition (memAddSupportMul (renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (hslImpl _ hc)) hM)
      (by omega)
  · have h1Impl : HermiteCondition p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine mvPolynomialMemSupportIff ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constantCoeffIdentity_9 hlinImpl, sub_self]
    exact hermiteCondition (memAddSupportMul h1Impl hM) (by omega)

theorem subalgebraCharP : ValuationConditionFilterCondition := by
  intro pImpl subalgebraInProof_50 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := shiftInProof_2 pImpl subalgebraInProof_50 Q x J w hA hS
  set P := zMemRange p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      natDegreeNeEval p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        natDegreeNeEval p m (Sum.elim ν b) ((natDegreeNeEval p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [mvPolynomialIdentity_63, sumIdentity_25]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (detNeZero_2 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero_2, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (detNeZero_2 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero_2, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc natDegreeNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = natDegreeNeEval p m (Sum.elim ν b) ((natDegreeNeEval p m (detNeZero_2 J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = natDegreeNeEval p m (Sum.elim ν b) ((natDegreeNeEval p m (detNeZero_2 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = natDegreeNeEval p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end ExplicitBounds.NumberFieldAbc.GrowthSteps
