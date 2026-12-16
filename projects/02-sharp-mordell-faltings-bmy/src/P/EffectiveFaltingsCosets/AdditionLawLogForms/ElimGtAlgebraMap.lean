module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GConditionCondition
open MvPolynomial TensorProduct

private theorem aevalDFunLikeGt {E B K M n : Type} [Field E] [CommRing B] [Field K] [Field M]
    [Algebra E B] [Algebra E K] [Algebra E M] (i : B →ₐ[E] K) (hi : Function.Injective i) (φ : B →ₐ[E] M)
    (β : n → B) : MvPolynomialAevalCondition_3 E (fun l => i (β l)) (fun l => φ (β l)) := by
  intro q hq
  rw [CharZeroMvPolynomialCondition.aevalIdentity_21] at hq ⊢
  rw [hi (hq.trans (map_zero i).symm), map_zero]

private theorem elimGt_53 {E A K M n n' : Type} [Field E] [CommRing A] [Field K] [Field M]
    [Algebra E A] [Algebra E K] [Algebra E M] (i : A →ₐ[E] K) (hi : Function.Injective i) (φ : A →ₐ[E] M)
    (d : A) (hd : φ d ≠ 0) (w : n → A) (z : n' → A) :
    MvPolynomialAevalCondition_3 E (Sum.elim (fun l => i (w l) / i d) fun l => i (z l))
      (Sum.elim (fun l => φ (w l) / φ d) fun l => φ (z l)) := by
  have hd' : i d ≠ 0 := fun h => hd (by rw [hi (h.trans (map_zero i).symm), map_zero])
  let B := Localization.Away d
  have hu : ∀ y : Submonoid.powers d, IsUnit (i y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd')
  have hu' : ∀ y : Submonoid.powers d, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd)
  let iMemRules : B →ₐ[E] K := IsLocalization.liftAlgHom hu
  let subtypeCodRestrict_2 : B →ₐ[E] M := IsLocalization.liftAlgHom hu'
  have hiB : ∀ a, iMemRules (algebraMap A B a) = i a := fun a => IsLocalization.lift_eq hu a
  have hBBound_14 : ∀ a, subtypeCodRestrict_2 (algebraMap A B a) = φ a := fun a => IsLocalization.lift_eq hu' a
  let ddImpl : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  have hmkImpl : ∀ {F : Type} [Field F] [Algebra E F] (g : B →ₐ[E] F) (a : A), g (algebraMap A B d) ≠ 0 →
      g (IsLocalization.mk' B a ddImpl) = g (algebraMap A B a) / g (algebraMap A B d) := by
    intro F _ _ g a h
    refine eq_div_of_mul_eq h ?_
    rw [← map_mul, IsLocalization.mk'_spec]
  have hInjectiveEqBy_37 : Function.Injective iMemRules := by
    refine (injective_iff_map_eq_zero iMemRules).2 fun c hc => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) c
    have h1 := congrArg iMemRules (IsLocalization.mk'_spec B a y)
    rw [map_mul, hc, zero_mul, hiB] at h1
    rw [hi (h1.symm.trans (map_zero i).symm)]
    exact IsLocalization.mk'_zero y
  have h := aevalDFunLikeGt iMemRules hInjectiveEqBy_37 subtypeCodRestrict_2
    (Sum.elim (fun l => IsLocalization.mk' B (w l) ddImpl) fun l => algebraMap A B (z l))
  convert h using 1
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [hmkImpl iMemRules _ (by rwa [hiB]), hiB, hiB]
    | inr l => simp only [Sum.elim_inr]; rw [hiB]
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [hmkImpl subtypeCodRestrict_2 _ (by rwa [hBBound_14]), hBBound_14, hBBound_14]
    | inr l => simp only [Sum.elim_inr]; rw [hBBound_14]

private theorem injectiveTensorProduct_5 {E C L K₂ n : Type} [Field E] [Field C] [Field L] [Field K₂]
    [Algebra E C] [Algebra E L] [Algebra E K₂] (i : C →ₐ[E] K₂) (i' : L →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) (a : n → C) (a' : n → L) :
    Function.Injective (Algebra.TensorProduct.productMap
      (i.comp (aeval a : MvPolynomial n E →ₐ[E] C).range.val)
      (i'.comp (aeval a' : MvPolynomial n E →ₐ[E] L).range.val)) := by
  set A := (aeval a : MvPolynomial n E →ₐ[E] C).range
  let A' := (aeval a' : MvPolynomial n E →ₐ[E] L).range
  have : Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val) =
      (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  rw [this]
  exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
    Subtype.val_injective Subtype.val_injective)

private theorem aevalMemAdjoin {E K n : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    (y : n → K) (hy : ∀ l, y l ∈ F) (p : MvPolynomial n E) : aeval y p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact F.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

private theorem pEqQ_7 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} {K : Type} [Field K] [Algebra k K] {P : ω.Point K} {x y : Fin (r + 1) → K} (hx : P.SrcCompatAevalIffTgtData x)
    (hy : P.SrcCompatAevalIffTgtData y) {o : Fin (r + 1)} (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.existsAlgebraMapRange hy
  have hu : u = 1 := by simpa [hxo] using hyo
  rw [hu, one_smul]

private theorem trdegLeCardinal_3 {E L m p : Type} [Field E] [Field L] [Algebra E L]
    (v : m → L) (g : p → L) (hvImpl : ∀ j, IsAlgebraic (IntermediateField.adjoin E (Set.range g)) (v j)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Cardinal.mk p := by
  classical
  set F := IntermediateField.adjoin E (Set.range (Sum.elim v g))
  have hFInProof_2 : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inl j, rfl⟩
  have constantHImpl : ∀ j, g j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inr j, rfl⟩
  let v' : m → F := fun j => ⟨v j, hFInProof_2 j⟩
  let g' : p → F := fun j => ⟨g j, constantHImpl j⟩
  set F₀ := IntermediateField.adjoin E (Set.range g')
  have hmapImpl : F₀.map F.val = IntermediateField.adjoin E (Set.range g) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hv' : ∀ j, IsAlgebraic F₀ (v' j) := by
    intro j
    let e : F₀ ≃+* IntermediateField.adjoin E (Set.range g) :=
      ((F₀.equivMap F.val).trans (IntermediateField.equivOfEq hmapImpl)).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (F.val : F →+* L) Subtype.val_injective
      (RingHom.ext fun _ => rfl)).1 (hvImpl j)
  have hg' : ∀ j, IsAlgebraic F₀ (g' j) := fun j =>
    isAlgebraic_algebraMap (⟨g' j, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩ : F₀)
  have htop : IntermediateField.adjoin E (Set.range (Sum.elim v' g')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
    funext j
    cases j <;> rfl
  haveI : Algebra.IsAlgebraic F₀ F := by
    have hle : (⊤ : IntermediateField E F) ≤ (algebraicClosure F₀ F).restrictScalars E := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | j, rfl⟩
      · exact mem_algebraicClosure_iff.2 (hv' j)
      · exact mem_algebraicClosure_iff.2 (hg' j)
    exact ⟨fun a => mem_algebraicClosure_iff.1 (hle IntermediateField.mem_top)⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range g')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have hle : IntermediateField.adjoin E (Set.range v) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hFInProof_2)
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Algebra.trdeg E F :=
        trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    _ ≤ Cardinal.mk (Set.range g') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range g')
    _ ≤ Cardinal.mk p := Cardinal.mk_range_le

private theorem isAlgebraicIntermediateField_26 {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
    (f : L →ₐ[E] L') {s : Set L} {a : L} (h : IsAlgebraic (IntermediateField.adjoin E s) a) {s' : Set L'}
    (hs : f '' s ⊆ s') : IsAlgebraic (IntermediateField.adjoin E s') (f a) := by
  let e : IntermediateField.adjoin E s ≃+* IntermediateField.adjoin E (f '' s) :=
    (((IntermediateField.adjoin E s).equivMap f).trans
      (IntermediateField.equivOfEq (IntermediateField.adjoin_map E s f))).toRingEquiv
  have h1 : IsAlgebraic (IntermediateField.adjoin E (f '' s)) (f a) :=
    (isAlgebraic_ringHom_iff_of_comp_eq e (f : L →+* L') f.toRingHom.injective
      (RingHom.ext fun _ => rfl)).2 h
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin E (f '' s)).toSubalgebra)
    (B := (IntermediateField.adjoin E s').toSubalgebra) (IntermediateField.adjoin.mono E _ _ hs) h1

section MeasureProdCondition

variable (S : UltrafilterTendstoTendstoCharZero) {C L K₂ : Type} [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

private theorem addGt_132 {K M A : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {P Q : S.G.Point K} {p q : S.G.Point M}
    (z z' : Fin (S.r + 1) → A) (hP : P.SrcCompatAevalIffTgtData fun l => i (z l)) (hp : p.SrcCompatAevalIffTgtData fun l => φ (z l))
    (hQ : Q.SrcCompatAevalIffTgtData fun l => i (z' l)) (hq : q.SrcCompatAevalIffTgtData fun l => φ (z' l)) :
    ∃ w : Fin (S.r + 1) → A, (P + Q).SrcCompatAevalIffTgtData (fun l => i (w l)) ∧ (p + q).SrcCompatAevalIffTgtData fun l => φ (w l) := by
  obtain ⟨J, hJImpl, -⟩ := S.realEqCell i hi φ
  exact (hJImpl _ _).1 (J.add_mem ((hJImpl P p).2 ⟨z, hP, hp⟩) ((hJImpl Q q).2 ⟨z', hQ, hq⟩))

private theorem homogeneousEqElim (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.Point C}
    {toSubringInProof : Fin (S.r + 1) → C} (hκ : κ.SrcCompatAevalIffTgtData toSubringInProof) {finiteIndexInProof_14 : Fin (S.r + 1)} (hToSubringEqOne : toSubringInProof finiteIndexInProof_14 = 1) (δ : S.G.Point L)
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {X η : S.G.Point M}
    {x y : Fin (S.r + 1) → M} (hX : X.SrcCompatAevalIffTgtData x) (hxo : x finiteIndexInProof_14 = 1) (hη : η.SrcCompatAevalIffTgtData y) (hyo : y finiteIndexInProof_14 = 1)
    (hκη : κ.Specialises S.E η) (specialisesInProof_16 : δ.Specialises S.E (X - η)) :
    ∃ x₂ : Fin (S.r + 1) → K₂, (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).SrcCompatAevalIffTgtData x₂ ∧ x₂ finiteIndexInProof_14 = 1 ∧
      MvPolynomialAevalCondition_3 S.E (Sum.elim x₂ fun l => i (toSubringInProof l)) (Sum.elim x y) := by
  obtain ⟨b', ξ, hAckEqExpIdentity, hBInProof_11, hDistEqTransLe, -, -, hs⟩ := specialisesInProof_16.exists_etaleChart S.homogeneous
  obtain ⟨hAevalXIdentityToSubring_2, hAevalXIdentityToSubring⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) toSubringInProof y
    ((LogForms.Point.aevalEqZero_5 hκ hη hToSubringEqOne hyo).1 hκη)
  obtain ⟨hAevalXIdentity_2, hMvPolynomialNeRightNeZeroOfMul⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) ξ hAckEqExpIdentity hs
  let A := (aeval toSubringInProof : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have hSMembership_4 : Function.Injective iR := injectiveTensorProduct_5 i i' hi toSubringInProof ξ
  let finiteIndexInProof_29 : A ⊗[S.E] A' →ₐ[S.E] M := Algebra.TensorProduct.productMap hAevalXIdentityToSubring_2 hAevalXIdentity_2
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨toSubringInProof l, MvPolynomial.X l, aeval_X toSubringInProof l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨ξ l, MvPolynomial.X l, aeval_X ξ l⟩ : A')
  have e1 : ∀ l, iR (z l) = i (toSubringInProof l) := fun l => by simp [iR, z]
  have e2 : ∀ l, iR (z' l) = i' (ξ l) := fun l => by simp [iR, z']
  have e3Impl : ∀ l, finiteIndexInProof_29 (z l) = y l := fun l => by simp [finiteIndexInProof_29, z, hAevalXIdentityToSubring]
  have e4 : ∀ l, finiteIndexInProof_29 (z' l) = hAckEqExpIdentity l := fun l => by simp [finiteIndexInProof_29, z', hMvPolynomialNeRightNeZeroOfMul]
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).SrcCompatAevalIffTgtData fun l => iR (z l) := by
    simpa only [e1, AlgHom.coe_restrictScalars'] using S.G.pointGtHIdentityGt S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).SrcCompatAevalIffTgtData fun l => iR (z' l) := by
    simpa only [e2, AlgHom.coe_restrictScalars'] using S.G.pointGtHIdentityGt S.homogeneous (i'.restrictScalars S.k) hBInProof_11
  have hp : η.SrcCompatAevalIffTgtData fun l => finiteIndexInProof_29 (z l) := by simpa only [e3Impl] using hη
  have hq : (X - η).SrcCompatAevalIffTgtData fun l => finiteIndexInProof_29 (z' l) := by simpa only [e4] using hDistEqTransLe
  obtain ⟨w, hw1, hw2Impl⟩ := addGt_132 S iR hSMembership_4 finiteIndexInProof_29 z z' hP hp hQ hq
  rw [add_sub_cancel] at hw2Impl
  obtain ⟨u, -, hxu⟩ := hw2Impl.existsAlgebraMapRange hX
  have hxl : ∀ l, x l = u * finiteIndexInProof_29 (w l) := fun l => by rw [hxu]; rfl
  have hu : u * finiteIndexInProof_29 (w finiteIndexInProof_14) = 1 := (hxl finiteIndexInProof_14).symm.trans hxo
  have hsMem : finiteIndexInProof_29 (w finiteIndexInProof_14) ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hd : iR (w finiteIndexInProof_14) ≠ 0 := fun h => hsMem (by rw [hSMembership_4 (h.trans (map_zero iR).symm), map_zero])
  have hspec := elimGt_53 iR hSMembership_4 finiteIndexInProof_29 (w finiteIndexInProof_14) hsMem w z
  have hx' : ∀ l, finiteIndexInProof_29 (w l) / finiteIndexInProof_29 (w finiteIndexInProof_14) = x l := fun l => by
    rw [hxl, eq_inv_of_mul_eq_one_left hu, div_eq_mul_inv, mul_comm]
  simp only [hx', e1, e3Impl] at hspec
  refine ⟨fun l => iR (w l) / iR (w finiteIndexInProof_14), ?_, div_self hd, hspec⟩
  have := hw1.smul (inv_ne_zero hd)
  convert this using 1
  funext l
  simp [div_eq_mul_inv, mul_comm]

private theorem intermediateFieldMembership_14 (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.Point C}
    {toSubringInProof : Fin (S.r + 1) → C} (hκ : κ.SrcCompatAevalIffTgtData toSubringInProof) {δ : S.G.Point L} {b : Fin (S.r + 1) → L} (hb : δ.SrcCompatAevalIffTgtData b)
    {finiteIndexInProof_14 : Fin (S.r + 1)} {x₂ : Fin (S.r + 1) → K₂} (h : (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).SrcCompatAevalIffTgtData x₂) (hxo : x₂ finiteIndexInProof_14 = 1) (l : Fin (S.r + 1)) :
    x₂ l ∈ IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (toSubringInProof l)) fun l => i' (b l))) := by
  set V := IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (toSubringInProof l)) fun l => i' (b l)))
  let A := (aeval toSubringInProof : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval b : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have hSMembership_4 : Function.Injective iR := injectiveTensorProduct_5 i i' hi toSubringInProof b
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨toSubringInProof l, MvPolynomial.X l, aeval_X toSubringInProof l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨b l, MvPolynomial.X l, aeval_X b l⟩ : A')
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).SrcCompatAevalIffTgtData fun l => iR (z l) := by
    simpa [iR, z] using S.G.pointGtHIdentityGt S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).SrcCompatAevalIffTgtData fun l => iR (z' l) := by
    simpa [iR, z'] using S.G.pointGtHIdentityGt S.homogeneous (i'.restrictScalars S.k) hb
  obtain ⟨w, hw, -⟩ := addGt_132 S iR hSMembership_4 iR z z' hP hP hQ hQ
  have hmem : ∀ c, iR c ∈ V := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem V
    | tmul a a' =>
      obtain ⟨_, p, rfl⟩ := a
      obtain ⟨_, p', rfl⟩ := a'
      simp only [iR, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      show i (aeval toSubringInProof p) * i' (aeval b p') ∈ V
      rw [← CharZeroMvPolynomialCondition.aevalIdentity_21, ← CharZeroMvPolynomialCondition.aevalIdentity_21]
      exact mul_mem (aevalMemAdjoin V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩) p)
        (aevalMemAdjoin V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inr l, rfl⟩) p')
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  obtain ⟨u, -, hxu⟩ := hw.existsAlgebraMapRange h
  have hxl : ∀ l, x₂ l = u * iR (w l) := fun l => by rw [hxu]; rfl
  have hu : u * iR (w finiteIndexInProof_14) = 1 := (hxl finiteIndexInProof_14).symm.trans hxo
  rw [hxl, eq_inv_of_mul_eq_one_left hu]
  exact mul_mem (inv_mem (hmem _)) (hmem _)

end MeasureProdCondition

variable (S : UltrafilterTendstoTendstoCharZero) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem elimGtAlgebraMap (δ : S.G.Point L) (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1)))
    (hb : δ.SrcCompatAevalIffTgtData b) (hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l))
    (normEqCastGt : S.G.Point Ω) (finiteIndexInProof_14 : Fin (S.r + 1)) (pointSubmodule : Fin (S.r + 1) → Ω) (hx : normEqCastGt.SrcCompatAevalIffTgtData pointSubmodule) (hxo : pointSubmodule finiteIndexInProof_14 = 1)
    (T₀ : Finset (Fin (S.r + 1))) (hxi : AlgebraicIndependent S.E fun t : T₀ => pointSubmodule t)
    (κ : S.G.Point C) (toSubringInProof : Fin (S.r + 1) → C) (hκ : κ.SrcCompatAevalIffTgtData toSubringInProof) (hToSubringEqOne : toSubringInProof finiteIndexInProof_14 = 1) (t : Finset (Fin (S.r + 1)))
    (hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (toSubringInProof '' ↑(T₀ \ t))) (toSubringInProof l))
    (hcard : (T₀ \ t).card + T.card ≤ T₀.card)
    (hδ : δ.Specialises S.E (normEqCastGt - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (X : S.G.Point M) (x : Fin (S.r + 1) → M) (hX : X.SrcCompatAevalIffTgtData x) (hOneIdentity_24 : x finiteIndexInProof_14 = 1)
    (η : S.G.Point M) (y : Fin (S.r + 1) → M) (hκη : κ.Specialises S.E η) (specialisesInProof_16 : δ.Specialises S.E (X - η))
    (hη : η.SrcCompatAevalIffTgtData y) (hyo : y finiteIndexInProof_14 = 1) :
    MvPolynomialAevalCondition_3 S.E (Sum.elim pointSubmodule fun l => algebraMap C Ω (toSubringInProof l)) (Sum.elim x y) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E C L
  set ι := IsScalarTower.toAlgHom S.E C Ω
  have hι : ι.restrictScalars S.k = IsScalarTower.toAlgHom S.k C Ω := AlgHom.ext fun _ => rfl
  have hValueNonneg_4 := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hκ
  have algebraMapInProof_174 : κ.Specialises S.E (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) :=
    LogForms.Point.specialisesInProof (AlgHom.id S.E C) (fun _ _ h => h) ι toSubringInProof (by simpa using hκ)
      (by simpa [← hι] using hValueNonneg_4)
  obtain ⟨x₂, hx₂, hProductMap_2, hgen⟩ := homogeneousEqElim S i i' hi hκ hToSubringEqOne δ hx hxo hValueNonneg_4
    (by simp [hToSubringEqOne]) algebraMapInProof_174 hδ
  obtain ⟨x₂', hx₂', hHgen_2, hgen'⟩ := homogeneousEqElim S i i' hi hκ hToSubringEqOne δ hX hOneIdentity_24 hη hyo hκη specialisesInProof_16
  obtain rfl := pEqQ_7 hx₂' hx₂ hHgen_2 hProductMap_2
  set g : (↥(T₀ \ t) ⊕ ↥T) → K₂ := Sum.elim (fun s => i (toSubringInProof s)) fun s => i' (b s)
  set F₀ := IntermediateField.adjoin S.E (Set.range g)
  have hV : IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (toSubringInProof l)) fun l => i' (b l))) ≤
      (algebraicClosure F₀ K₂).restrictScalars S.E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l | l, rfl⟩
    · refine mem_algebraicClosure_iff.2 (isAlgebraicIntermediateField_26 i (hka l) ?_)
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · refine mem_algebraicClosure_iff.2 (isAlgebraicIntermediateField_26 i' (hba l) ?_)
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Sum.inr s, rfl⟩
  have hvImpl : ∀ j, IsAlgebraic F₀ ((Sum.elim x₂' fun l => i (toSubringInProof l)) j) := by
    rintro (l | l)
    · exact mem_algebraicClosure_iff.1 (hV (intermediateFieldMembership_14 S i i' hi hκ hb hx₂' hHgen_2 l))
    · exact mem_algebraicClosure_iff.1 (hV (IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩))
  have hupImpl := trdegLeCardinal_3 _ g hvImpl
  have hlowImpl : ((T₀.card : ℕ) : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E
      (Set.range (Sum.elim pointSubmodule fun l => algebraMap C Ω (toSubringInProof l)))) := by
    set F := IntermediateField.adjoin S.E (Set.range (Sum.elim pointSubmodule fun l => algebraMap C Ω (toSubringInProof l)))
    let f : T₀ → F := fun s => ⟨pointSubmodule s, IntermediateField.subset_adjoin S.E _ ⟨Sum.inl s, rfl⟩⟩
    have hf : AlgebraicIndependent S.E f := AlgebraicIndependent.of_comp F.val hxi
    simpa using hf.cardinalMk_le_trdeg
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range (Sum.elim x₂' fun l => i (toSubringInProof l)))) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E
        (Set.range (Sum.elim pointSubmodule fun l => algebraMap C Ω (toSubringInProof l)))) := by
    refine hupImpl.trans (le_trans ?_ hlowImpl)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
    exact_mod_cast hcard
  intro q hq
  exact hgen' q (CharZeroMvPolynomialCondition.aevalEqZero_20 _ _ hgen ht q hq)

end Corollaries.LogCotangent.GConditionCondition
