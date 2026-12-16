import P.PointedCurveHeights.FamilyHeightBounds.HomExtOfCompEq

noncomputable section
namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry Polynomial IntermediateField NodalFamilyLemmas KaehlerDifferential
namespace ToLinearMapSmulEqZModAddRightData

theorem adjoinEqTop_2 (r : GeneratesIsAffineOpenCondition) (Φ : NodalFamily) (E : Type) [Field E] [CharZero E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) :
    adjoin E {z | ∃ f, Value φ.q f z} = ⊤ := by
  obtain ⟨χ, hχ⟩ := Φ.exists_etaleChart (comapAlgebraMap φ.q)
  obtain ⟨t, ρ, h⟩ := (r Φ E φ χ.tocardCharZero).1 hχ
  rw [eq_top_iff, ← ((r Φ E φ χ.tocardCharZero).2 t ρ h).1.2]
  exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)

variable {F K : Type} [Field F] [Field K] {C : SmoothCurve F} {C' : SmoothCurve K}
  {W : C.X → ValuationSubring C.field} {W' : C'.X → ValuationSubring C'.field} (w : CharZeroDerivationCondition W) {u : C.field}
include w

theorem CharZeroDerivationCondition.mvPolynomialIntegralClosure {c : C.X → C.field} {η : C.field} (h0 : η ≠ 0)
    (hc : ∀ z, (W z).valuation (c z) = (W z).valuation η * max 1 ((W z).valuation u)) :
    IsPresentation c ![η * u, η] ![1] 1 := fun y => by
  have n : (W y).valuation η ≠ 0 := by simpa using h0
  have pos : 0 < max 1 ((W y).valuation u) := lt_max_of_lt_left one_pos
  have c0 : c y ≠ 0 := fun h => mul_ne_zero n pos.ne' (by rw [← hc, h, map_zero])
  have e : ∀ g, (W y).valuation ((c y)⁻¹ * (η * g)) = (W y).valuation g / max 1 ((W y).valuation u) := fun g => by
    rw [inv_mul_eq_div, map_div₀, map_mul, hc, mul_div_mul_left _ _ n]
  have e1 := e 1
  rw [mul_one, map_one] at e1
  have one : IsUnitAt y ((c y)⁻¹ * c y ^ 1 * 1) := by rw [w.mvPolynomialIdentity]; simp [c0]
  refine ⟨(c y)⁻¹, ⟨fun i => ?_, ?_⟩, fun i => by fin_cases i; exact one.2.1, 0, one⟩
  · rw [w.mem, ← ValuationSubring.valuation_le_one_iff]
    fin_cases i
    exacts [(e u).trans_le (div_le_one_of_le₀ (le_max_right _ _) zero_le),
      e1.trans_le (div_le_one_of_le₀ (le_max_left _ _) zero_le)]
  · rcases le_total ((W y).valuation u) 1 with h | h
    · exact ⟨1, (w.mvPolynomialIdentity _ _).2 (e1.trans (by rw [max_eq_left h, div_one]))⟩
    · exact ⟨0, (w.mvPolynomialIdentity _ _).2 ((e u).trans (by rw [div_eq_one_iff_eq pos.ne', max_eq_right h]))⟩

open Classical in
theorem CharZeroDerivationCondition.equations (l : SchemeIsIntegralCondition_3) (s : PrimeSubfieldCondition_3) (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0) (h1 : u - 1 ≠ 0) {Z : Scheme.{0}}
    [IsReduced Z] (z : Z ⟶ C.X) [IsClosedImmersion z]
    (hz : ∀ x, x ∈ Set.range z ↔ ∃ k, (W x).valuation (aevalIdentity_8 u k) < 1) (y) :
    ∃ (U : C.X.affineOpens) (h : genericPoint C.X ∈ U.1) (a : Γ(C.X, U.1)), y ∈ U.1 ∧
      z.ker.ideal U = Ideal.span {a} ∧ ∀ x ∈ U.1, IsUnitAt x ((C.X.presheaf.germ U.1 _ h a : C.X.functionField) /
        if u ∈ W x then u * (u - 1) else u⁻¹) := by
  have k : ∀ f x, ArithmeticGeneratorsCondition u f (W x) → f ∈ localRing x ∧ (x ∈ Set.range z → ¬ IsUnitAt x f) ∧
      ∀ b ∈ localRing x, (x ∈ Set.range z → ¬ IsUnitAt x b) → b / f ∈ localRing x := fun f x h =>
    ⟨(w.mem _ _).2 h.1, fun m => (w.valuationStrictBound_2 ((w.mem _ _).2 h.1)).1 (h.2.1 ((hz x).1 m)), fun b hb H =>
      (w.mem _ _).2 (h.2.2 b ((w.mem _ _).1 hb) fun m => (w.valuationStrictBound_2 hb).2 (H ((hz x).2 m)))⟩
  by_cases h : u ∈ W y
  · obtain ⟨U, g, a, m, le, e, ha⟩ := kerEqIdeal l s z _ (mul_ne_zero h0 h1) ⟨_, ((l C.X).1 u).1⟩ y ((w.mem _ _).2 h)
      fun x hx => k _ x (subMemOneMem hu (w.base x) h0 ((w.mem _ _).1 hx))
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, ite_eq_left ((w.mem _ _).1 (le hx)), w.mvPolynomialIdentity, div_self (mul_ne_zero h0 h1), map_one]
  · obtain ⟨U, g, a, m, le, e, ha⟩ := kerEqIdeal l s z _ (inv_ne_zero h0)
      ⟨_, ((l C.X).1 u⁻¹).1.inter ((l C.X).1 (1 - u⁻¹)).2.1⟩ y
      ⟨(w.mem _ _).2 (algebraMapMemV_2 (valuationLtOne_20 h)), (w.mvPolynomialIdentity _ _).2 ((W y).valuation.map_one_sub_of_lt (valuationLtOne_20 h))⟩
      fun x hx => k _ x (valuationIdentity_87 hu (w.base x) h0 ((w.mem _ _).1 hx.1) ((w.mvPolynomialIdentity _ _).1 hx.2)).1
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, w.mvPolynomialIdentity]
    split_ifs with m'
    · exact (valuationIdentity_87 hu (w.base x) h0 ((w.mem _ _).1 (le hx).1) ((w.mvPolynomialIdentity _ _).1 (le hx).2)).2 m'
    · rw [div_self (inv_ne_zero h0), map_one]

theorem CharZeroDerivationCondition.mvPolynomialEqZero_3 (hu : F⟮u⟯ = ⊤) (n : ¬ ∃ c, algebraMap F _ c = u⁻¹) :
    ∃ x : C.Point, (W x.valuationLtOne_4).valuation u < 1 := by
  have := mt (w.const _).1 n
  push Not at this
  obtain ⟨V, v, hV⟩ := this
  have e := valuationLtOne_20 hV
  rw [inv_inv] at e
  obtain ⟨x, rfl⟩ := w.point V (surjectiveIffValuation hu v e)
  exact ⟨x, e⟩

variable (w' : CharZeroDerivationCondition W') (hF : ∀ (L : Type) [Field L], Subsingleton (F →+* L)) (v : DerivationValuationCondition) (r : SubringMatrixCondition_2)
  (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0)
include w' hF v r hu h0

theorem CharZeroDerivationCondition.isOfFinOrderEqValuationIdentity (σ : F →+* K) (i : C'.X ⟶ C.X)
    (g : adjoin K {z | ∃ f, Value (L := C'.field) (specFunctionField C'.X ≫ i) f z} = ⊤)
    (y : Fin 3 → C'.X) (hy : ∀ k, (W (i (y k))).valuation (aevalIdentity_8 u k) < 1) :
    ∃ a, Value (L := C'.field) (specFunctionField C'.X ≫ i) u a ∧ K⟮a⟯ = ⊤ ∧ a ≠ 0 ∧
      ∀ k, (W' (y k)).valuation (aevalIdentity_8 a k) < 1 := by
  have H : ∀ k, ∃ a, Value (L := C'.field) (specFunctionField C'.X ≫ i) (aevalIdentity_8 u k) a ∧ (W' (y k)).valuation a < 1 := fun k => by
    have m := (w.mem _ _).2 (algebraMapMemV_2 (hy k))
    obtain ⟨a, h1, h2, h3, -⟩ := (r _ _ i).2 (y k) _ m
    exact ⟨a, h1, (w'.valuationStrictBound_2 h2).2 (mt h3.1 ((w.valuationStrictBound_2 m).1 (hy k)))⟩
  obtain ⟨a, ha, ha'⟩ := H 0
  obtain ⟨b, hb, hb'⟩ := H 1
  obtain ⟨c, hc, hc'⟩ := H 2
  have e1 : a = b + 1 := zIdentity_11 ha (by simpa [aevalIdentity_8] using valueIdentity_2 hb valueEqOne)
  have e2 : a * c = 1 := zIdentity_11 (by simpa [aevalIdentity_8, h0] using mulDistinct ha hc) valueEqOne
  refine ⟨a, ha, ?_, left_ne_zero_of_mul_eq_one e2, fun k => ?_⟩
  · rw [eq_top_iff, ← g, adjoin_le_iff]
    rintro z ⟨f, hf⟩
    obtain ⟨p, q, n, -, e⟩ := w.adjoinRootMaximalIdeal hF v hu ha ((algebraMap K _).comp σ) hf
    exact (mem_adjoin_simple_iff K z).2 ⟨p.map σ, q.map σ, by
      rw [aeval_def, aeval_def, eval₂_map, eval₂_map, eq_div_iff n, e]⟩
  · fin_cases k
    exacts [ha', by simpa [aevalIdentity_8, e1] using hb', by simpa [aevalIdentity_8, eq_inv_of_mul_eq_one_right e2] using hc']

theorem CharZeroDerivationCondition.normLePadicAlgCl (s : SchemeOpensCondition) {t t' : Spec (.of K) ⟶ Spec (.of F)} {i i' : C'.X ⟶ C.X}
    (p : IsPullback i C'.hom C.hom t) (p' : IsPullback i' C'.hom C.hom t')
    (g : adjoin K {z | ∃ f, Value (L := C'.field) (specFunctionField C'.X ≫ i) f z} = ⊤)
    (g' : adjoin K {z | ∃ f, Value (L := C'.field) (specFunctionField C'.X ≫ i') f z} = ⊤)
    (y : Fin 3 → C'.Point) (hy : Function.Injective y)
    (σ : Fin 3 → Fin 3) (h : ∀ j, (W (i (y j).valuationLtOne_4)).valuation (aevalIdentity_8 u (σ j)) < 1)
    (h' : ∀ j, (W (i' (y j).valuationLtOne_4)).valuation (aevalIdentity_8 u (σ j)) < 1) : i = i' := by
  have inj : Function.Injective σ := fun j k e => hy (Subtype.ext (p.hom_ext
    (w.ext hF v s (aevalIdentityEqTop hu (σ j)) (w.aevalIff v (p := (y j).1 ≫ i) (h j)) (w.aevalIff v (p := (y k).1 ≫ i) (e ▸ h k)))
    (by rw [(y j).2, (y k).2])))
  obtain ⟨τ, hτ⟩ := (Finite.injective_iff_surjective.1 inj).hasRightInverse
  obtain ⟨a, h1, h2, -, h4⟩ := w.isOfFinOrderEqValuationIdentity w' hF v r hu h0 (Spec.preimage t).hom i g (fun k => (y (τ k)).valuationLtOne_4)
    fun k => by simpa only [hτ k] using h (τ k)
  obtain ⟨b, k1Impl, k2Impl, k3, k4⟩ := w.isOfFinOrderEqValuationIdentity w' hF v r hu h0 (Spec.preimage t).hom i' g' (fun k => (y (τ k)).valuationLtOne_4)
    fun k => by simpa only [hτ k] using h' (τ k)
  obtain ⟨c, hc⟩ := (w'.const _).1 (matrixIdentity_3 h2 k2Impl (w'.base _) (w'.base _) (h4 0) (k4 0) (h4 2) (k4 2))
  rw [eq_div_iff k3] at hc
  have c1 : c = 1 := matrixInProof_15 (u := a) (w'.base (y (τ 1)).valuationLtOne_4) (by
    rw [← hc, ← mul_sub_one, map_mul]
    exact (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 (w'.base _ c))).trans_lt (k4 1))
      (by simpa [aevalIdentity_8] using h4 1)
  obtain rfl : b = a := by simpa [c1] using hc
  have : IsDominant (specFunctionField C'.X) := by
    refine ⟨Dense.mono ?_ (dense_iff_closure_eq.mpr (isGenericPoint_def.1 (genericPoint_spec C'.X)))⟩
    rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  have e : t = t' := by
    rw [← Spec.map_preimage t, ← Spec.map_preimage t', CommRingCat.hom_ext ((hF K).elim (Spec.preimage t).hom _)]
  exact ext_of_isDominant_of_isSeparated C.hom (by rw [p.w, p'.w, e]) _ (w.ext hF v s hu h1 k1Impl)

omit w' in
theorem CharZeroDerivationCondition.logBound_13 [CharZero F] (b : PowersChainRestrictData) (s : SchemeOpensCondition) (g : ∀ [CharZero K] t (i : C'.X ⟶ C.X),
    IsPullback i C'.hom C.hom t → adjoin K {z | ∃ f, Value (L := C'.field) (specFunctionField C'.X ≫ i) f z} = ⊤)
    (x : C'.Point) (y : Fin 3 → C'.Point) (hy : Function.Injective y) (T : Set C.X)
    (hT : ∀ x, x ∈ T ↔ ∃ k, (W x).valuation (aevalIdentity_8 u k) < 1) : {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
      IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, i (y j).valuationLtOne_4 ∈ T}.Finite := by
  refine (Set.finite_iUnion (f := fun σ : Fin 3 → Fin 3 => {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
    IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, (W (i (y j).valuationLtOne_4)).valuation (aevalIdentity_8 u (σ j)) < 1})
    fun σ => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨i, p, rfl, h⟩ _ ⟨i', p', rfl, h'⟩
    let τ : F →+* K := (Spec.preimage ((x.1 ≫ i) ≫ C.hom)).hom
    have : CharZero K := charZero_of_injective_ringHom τ.injective
    obtain ⟨W', w'⟩ := valuationSubringFunctionField b C'
    rw [w.normLePadicAlgCl w' hF v r hu h0 s p p' (g _ i p) (g _ i' p') y hy σ h h']
  · rintro q ⟨i, p, e, h⟩
    choose σ hσ using fun j => (hT _).1 (h j)
    exact Set.mem_iUnion.2 ⟨σ, i, p, e, hσ⟩

omit w' v r hF h0 in
theorem CharZeroDerivationCondition.pointsImpl {x₀ : C.Point} (pole : u ∉ W x₀.valuationLtOne_4) : u ≠ 0 ∧ u - 1 ≠ 0 ∧
    (∀ a, ∃ x : C.Point, (W x.valuationLtOne_4).valuation (u - algebraMap F C.field a) < 1) ∧ ∃ y : Fin 3 → C.Point,
      Function.Injective y ∧ ∀ x, x ∈ Set.range (fun j => (y j).valuationLtOne_4) ↔ ∃ k, (W x).valuation (aevalIdentity_8 u k) < 1 := by
  have h0 : u ≠ 0 := fun h => pole (by rw [h]; exact zero_mem _)
  have pt : ∀ a, ∃ x : C.Point, (W x.valuationLtOne_4).valuation (u - algebraMap F C.field a) < 1 := fun a =>
    w.mvPolynomialEqZero_3 (algebraMapEqTop hu a) fun ⟨c, e⟩ => pole (by
      rw [← sub_add_cancel u (algebraMap F C.field a), ← inv_inv (u - _), ← e, ← map_inv₀, ← map_add]
      exact w.base _ _)
  have : ∀ k, ∃ x : C.Point, (W x.valuationLtOne_4).valuation (aevalIdentity_8 u k) < 1 := fun k => by
    fin_cases k
    exacts [by simpa [aevalIdentity_8] using pt 0, by simpa [aevalIdentity_8] using pt 1, ⟨x₀, valuationLtOne_20 pole⟩]
  choose y hy using this
  exact ⟨h0, fun h => pole (by rw [sub_eq_zero.1 h]; exact one_mem _), pt, y,
    fun j k e => vojtaConjectureEqArithmetic (w.base _) h0 (hy j) (by rw [e]; exact hy k), fun x => exists_congr fun k =>
      ⟨by rintro rfl; exact hy k, fun e => w.inj (isomorphicImpl (aevalIdentityEqTop hu k) (w.base _) (w.base _) (hy k) e)⟩⟩

omit w' v r hF in
open Classical in
theorem CharZeroDerivationCondition.valuationBound_8 {x₀ : C.X} (pole : u ∉ W x₀) (h1 : u - 1 ≠ 0) {t c} (hc : IsHomogeneousEvalCondition C t c) : ∃ η ≠ 0, ∀ x,
    (W x).valuation (c x / if u ∈ W x then u * (u - 1) else u⁻¹) = (W x).valuation η * max 1 ((W x).valuation u) := by
  have ht : D F C.field t ≠ 0 := fun h => pole ((w.mem _ _).1 (by
    have := ((hc.2 x₀).2 (u * c x₀)).1 (by rw [h, smul_zero]; exact zero_mem _)
    rwa [mul_div_cancel_right₀ _ (hc.2 _).1] at this))
  obtain ⟨τ, -, hτ⟩ := ToLinearMapSmulEqZModAddRightData.tendstoBound (W := ⊤) hu (fun _ => trivial) trivial (f := t) trivial
  exact ⟨_, inv_ne_zero (mul_ne_zero (fun h => ht (by rw [hτ, h, zero_smul])) (mul_ne_zero h0 h1)),
    fun x => valuationIdentity_99 hu (w.base x) h0 h1 ht hτ (hc.2 x).1 fun s => by
      rw [← w.mem, ← (hc.2 x).2, show (W x : Set C.field) = localRing x from Set.ext fun f => (w.mem x f).symm]⟩

omit w' v r hu in
theorem CharZeroDerivationCondition.evalEqZero (l : SchemeIsIntegralCondition_3) (idealSpan : SmoothCurveSpecCondition) (A : Algebra F F) (y : Fin 3 → C.Point) (inj : Function.Injective y)
    (hy : ∀ x, x ∈ Set.range (fun j => (y j).valuationLtOne_4) ↔ ∃ k, (W x).valuation (aevalIdentity_8 u k) < 1) {η : C.field} (n : η ≠ 0)
    {a : F} (a0 : a ≠ 0) (a1 : a ≠ 1) (x : C.Point) (hx : (W x.valuationLtOne_4).valuation (u - algebraMap F C.field a) < 1) :
    ∃ (P : Pair F) (σ : P.Split F 3) (t : _) (i : σ.C.X ⟶ C.X), P.C.genus = C.genus ∧ IsPullback i σ.C.hom C.hom t ∧
      i ⁻¹' Set.range (fun j => (y j).valuationLtOne_4) = σ.p ⁻¹' P.Δ ∧ IsImage (σ.x.1 ≫ i) ![η * u, η] ![a, 1] := by
  classical
  have D : ((Finset.univ.image fun j => (y j).valuationLtOne_4 : Finset C.X) : Set C.X) = Set.range fun j => (y j).valuationLtOne_4 := by
    simp
  have e : Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ := by
    rw [(hF F).elim (algebraMap F F) (RingHom.id F), CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨⟨C, x, Finset.univ.image fun j => (y j).valuationLtOne_4, fun p hp => ?_, fun hp => ?_⟩,
    ⟨C, 𝟙 _, x, y, e.symm.subst (motive := IsPullback (𝟙 _) C.hom C.hom) (IsPullback.id_horiz _), rfl, inj, D⟩,
      𝟙 _, 𝟙 _, rfl, IsPullback.id_horiz _, D.symm, by simp, η⁻¹, fun i => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact (isClosedImmersionIsClosed (y j)).2
  · exact ((hy _).1 (D.le hp)).elim (valuationLtOne_92 (w.base _) h0 a0 a1 hx)
  · have m := (w.mem _ _).2 (algebraMapMemV_2 hx)
    have e : Value x.1 u a := ((idealSpan F C).2.2 x u a).2 (not_not.1 (mt (((l C.X).1 _).2.2 _ m).2 ((w.valuationStrictBound_2 m).1 hx)))
    fin_cases i
    · change Value (x.1 ≫ 𝟙 _) (η⁻¹ * (η * u)) a
      rwa [Category.comp_id, inv_mul_cancel_left₀ n]
    · change Value (x.1 ≫ 𝟙 _) (η⁻¹ * η) 1
      rw [inv_mul_cancel₀ n]
      exact valueEqOne

omit w w' v r hu h0 in
theorem rootIff_2 [NumberField F] (b : PowersChainRestrictData) (S : NodalFamilyLemmas.BirationalData) (A : Algebra F F) (β : Spec (.of F) ⟶ Spec (.of ℚ))
    [IsProper β] : ∃ (Φ : PointedFamily) (s : Fin 2 → Φ.X.functionField), IsAmple Φ.π Φ.valuationBound_8 ∧ Φ.SmoothCurvePointCondition 3 ∧
      IsPresentation Φ.valuationBound_8 s ![1] 1 ∧ ∀ a : F, a ≠ 0 → a ≠ 1 → ∃ (P : Pair F) (σ : P.Split F 3) (t : _)
        (i : σ.C.X ⟶ Φ.X), P.C.genus = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
          IsImage (σ.x.1 ≫ i) s ![a, 1] := by
  have l := S.restrictInProof_8 b
  have s := S.restrictInProof_22 b
  have v := S.restrictInProof_11 b l
  have r := S.arithmeticCondition_24 b l v
  have idealSpan := S.restrictInProof_10 b l v
  obtain ⟨P, u, hP⟩ := (b.topFilter F).2 1 monic_one (Polynomial.separable_one (R := F))
  have g0Impl := ((b.topFilter F).1 P).1.2 ⟨u, _, hP⟩
  obtain ⟨W, w⟩ := valuationSubringFunctionField b P.C
  have pole := mt (w.mem _ _).2 hP.2.1
  obtain ⟨h0, h1, pt, y, inj, hy⟩ := w.pointsImpl hP.1 pole
  obtain ⟨Z, z, _, _, _, hz⟩ := w.isClosedImmersionEqRange y inj
  obtain ⟨t, c, hc, ne, ch⟩ := S.restrictInProof_36 b (S.restrictInProof_13 b (S.restrictInProof_17 b)) l F P.C
  obtain ⟨η, n, logLeNatAbs⟩ := w.valuationBound_8 hP.1 h0 pole h1 hc
  have : GeometricallyConnected P.C.hom := ⟨fun _ _ _ _ _ _ h =>
    have := GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ h
    inferInstance⟩
  have hz' := hy
  rw [← hz] at hz'
  let Ψ : NodalFamily := ⟨P.C.X, _, P.C.hom, β, _, ne, c, ch⟩
  let Φ : PointedFamily := ⟨Ψ, Z, z, _, w.equations l b.sections' hP.1 h0 h1 z hz'⟩
  refine ⟨Φ, ![η * u, η], ?_, fun K _ C' x y' hy' _ => ?_, ?_, fun a a0 a1 => ?_⟩
  · exact w.reduceInProof hP.1 n logLeNatAbs
  · exact w.logBound_13 hF v r hP.1 h0 b s (fun t i p => adjoinEqTop_2 (S.restrictInProof_31 b l v s r idealSpan) Ψ K ⟨C', t, i, p⟩) x y' hy' _
      hz'
  · exact w.mvPolynomialIntegralClosure n logLeNatAbs
  · obtain ⟨x, hx⟩ := pt a
    have := w.evalEqZero hF h0 l idealSpan A y inj hy n a0 a1 x hx
    rw [g0Impl, ← hz] at this
    exact this

end ToLinearMapSmulEqZModAddRightData

theorem rootIff_10 (b : PowersChainRestrictData) (S : NodalFamilyLemmas.BirationalData) : FunctionFieldValuationBoundCondition_2 :=
  ToLinearMapSmulEqZModAddRightData.rootIff_2 (fun _ _ => inferInstance) b S _ (𝟙 _)

end Arithmetic.SmoothCurve.FamilyHeightBounds
