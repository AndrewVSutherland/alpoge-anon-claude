import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable.MulFinsumFinsumInductionTheory

open Arithmetic.MilnorWood Arithmetic.MilnorWood.GenusImpl Arithmetic.MilnorWood.MarkedCurves

private theorem supportGtCoeff_2 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset ?_
  intro l hl
  have h : y.coeff (-(l : ℤ)) ≠ 0 := fun h => hl (by simp [h])
  have := HahnSeries.order_le_of_coeff_ne_zero h
  simp only [Set.mem_Iic]
  omega

private theorem valueIdentity_3 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    valueImpl p (c • y) = c * valueImpl p y := by
  unfold valueImpl
  rw [mul_finsum' _ _ (supportGtCoeff_2 p y)]
  congr 1
  ext l
  rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem orderIdentity_17 {R : Type} [CommRing R] {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ)
    {y : R⸨X⸩} (hy : y ≠ 0) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ ^ y.order : Rˣ) * y.leadingCoeff := by
  obtain ⟨hlowImpl, hlead⟩ := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have hNeInProof : (Φ y).coeff y.order ≠ 0 := by
    rw [hlead]
    intro h
    exact hy (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h))
  have hSingleIdentity : Φ y ≠ 0 := fun h => hNeInProof (by rw [h, HahnSeries.coeff_zero])
  have hordImpl : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hNeInProof) ?_
    by_contra h
    exact hSingleIdentity (HahnSeries.coeff_order_eq_zero.1 (hlowImpl _ (lt_of_not_ge h)))
  refine ⟨hordImpl, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hordImpl, hlead]

private theorem numberFieldIff {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

private theorem algebraMapEqPowerSeries {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def toFunAlgebraMap_2 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [algebraMapEqHahnSeries, algebraMapEqPowerSeries]
    by_cases h : n = 0 <;> simp [h]

private theorem injectiveInProof_103 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Function.Injective (toFunAlgebraMap_2 R S) := by
  intro y z hyz
  ext n
  apply h
  have := congrArg (fun s : S⸨X⸩ => s.coeff n) hyz
  exact this

theorem rootIffCore (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData) {F : Type} [Field F]
    [NumberField F] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (hg : 0 < g)
    (hA : IsPointedCurve g A) (C : MvPolynomialPolynomialConstBallData F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 1 Φ)
    (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) (p : Fin n → ℕ → F) (hp : ∀ i, IsPointInProof C (p i))
    (sumSmulIndex : ∀ i (a : A), χ i a = valueImpl (p i) (Φ a)) (w : NumberField.FinitePlace F)
    (hw : MarkedReduction g χ w.1) : GrpOverCondition_2 (⟨C, p⟩ : CellData F g n) w := by
  have rootIff := coreInProof_3.cells.rootIff
  obtain ⟨-, hordImpl, hOrderDistinct⟩ := hA
  obtain ⟨ι, μ, O, B, ⟨hμ, hahnSeries_10, hmonImpl⟩, hO, hB, hspanImpl, hHspan_3, hPtsEqSelfOfNhds⟩ := hw
  have hOeq : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (numberFieldIff w a)
  have : IsDiscreteValuationRing O := hOeq ▸ inferInstance
  have : IsFractionRing O F := hOeq ▸ inferInstance
  have hInjectiveEqIsFractionRing : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (hahnSeries_10 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have hOrderEqBy_2 : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(hahnSeries_10 a).1]
    exact hordImpl a.1 a.2
  have hRangeIdentity_17 : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← hOrderDistinct]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(hahnSeries_10 _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(hahnSeries_10 a).1]
      exact h a.1 a.2
  obtain ⟨C', isAdmissibleInProof_14, -, hRootIffExtensions⟩ := (rootIff.extensionsInProof F g ι.range).1 hOrderEqBy_2 hRangeIdentity_17
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have hIsUnitEqMapNeZeroIff : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMapIdentity_7]
  have hCoeffIdentity_31 : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have hmon' : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, CoeffCondition_2 j y ∧
      LowStepFtopData (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hmonImpl j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact aMembership_4 _ c hy
    refine ⟨f, hRootIffExtensions ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := hspanImpl ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using hCoeffIdentity_31 y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, ha1Impl, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ ha1Impl (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ ha1Impl (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, ha1Impl, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, ha1Impl, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [hIsUnitEqMapNeZeroIff, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ ha1Impl (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [hIsUnitEqMapNeZeroIff, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have evalEqNatDegree : ∀ h < 2 * g, ∃ a ≠ (0 : F), LowStepFtopData (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := hRootIffExtensions ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, hDv, hRMembership, -⟩ := coreInProof_3.cells.model O F g C' hg isAdmissibleInProof_14 hmon' evalEqNatDegree
  have hRootIffIdentity_2 := (rootIff.genusInProof O g D hDv).2.2.2.2.2.1 F (algebraMap O F)
  have hexpImpl := (rootIff.genusInProof F g (D.map (algebraMap O F)) hRootIffIdentity_2.1).1
  let φ₁ : B →ₐ[O] F⸨X⸩ :=
    { (ι : A →+* F⸨X⸩).comp (B.val : B →+* A) with
      commutes' := fun r => by
        change ι (algebraMap O A r) = algebraMap O F⸨X⸩ r
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes, algebraMapEqPowerSeries,
          algebraMapEqPowerSeries]
        rfl }
  let T : Subalgebra O F⸨X⸩ := Algebra.adjoin O (Set.range (D.map (algebraMap O F)).f)
  have hByIdentity_206 : ∀ (c : O) (s : F⸨X⸩), s ∈ T → (c : F) • s ∈ T := by
    intro c s hs
    have he : algebraMap F F⸨X⸩ (c : F) = algebraMap O F⸨X⸩ c := by
      rw [algebraMapEqHahnSeries, algebraMapEqPowerSeries]
      rfl
    rw [algebraMapIdentity_7, he]
    exact T.mul_mem (T.algebraMap_mem c) hs
  have hφ₂ : ((toFunAlgebraMap_2 O F).comp D.ring.val).range = T := by
    rw [AlgHom.range_comp, Subalgebra.range_val, MvPolynomialPolynomialConstBallData.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hφ₁ : φ₁.range = T := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      change ι b.1 ∈ T
      have hz : ι b.1 ∈ (D.map (algebraMap O F)).ring := by
        rw [hRMembership, hRootIffExtensions]
        exact AlgHom.mem_range_self ι b.1
      rw [(hexpImpl _).1 hz]
      refine finsum_induction (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) (fun l => ?_)
      exact hByIdentity_206 ⟨_, (hO _).2 ((hB b.1).1 b.2 _)⟩ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨l, rfl⟩
      have hz : (D.map (algebraMap O F)).f l ∈ ι.range := by
        rw [← hRootIffExtensions, ← hRMembership]
        exact Algebra.subset_adjoin ⟨l, rfl⟩
      obtain ⟨a, ha⟩ := (AlgHom.mem_range ι).1 hz
      have hALeB : a ∈ B := by
        refine (hB a).2 (fun n => ?_)
        rw [ha]
        exact (hO _).1 ((D.f l).coeff n).2
      exact ⟨⟨a, hALeB⟩, ha⟩
  have h₁ : Function.Injective φ₁ := fun x y h => Subtype.ext (hInjectiveEqIsFractionRing h)
  have h₂ : Function.Injective ((toFunAlgebraMap_2 O F).comp D.ring.val) :=
    (injectiveInProof_103 (IsFractionRing.injective O F)).comp Subtype.val_injective
  let e : B ≃ₐ[O] D.ring := (AlgEquiv.ofInjective φ₁ h₁).trans
    ((Subalgebra.equivOfEq _ _ (hφ₁.trans hφ₂.symm)).trans (AlgEquiv.ofInjective _ h₂).symm)
  have he : ∀ b : B, toFunAlgebraMap_2 O F (e b).1 = ι b.1 := by
    intro b
    have h := AlgEquiv.ofInjective_apply _ h₂ (e b)
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hDsm : Algebra.Smooth O D.ring := Algebra.Smooth.of_equiv e
  let κ : C.ring →ₐ[F] A :=
    AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have hκ : ∀ x : C.ring, Φ (κ x : F⸨X⸩) = x := fun x => by simp [κ]
  let μ' : Fˣ := Units.mk0 μ hμ
  obtain ⟨Ψ, hΨ, hGenusHcoverAdm⟩ := (coreInProof_3.cells.genusInProof_3 F g C μ' hC).2.2 (ι.comp κ) (fun f => by
    by_cases ha : (κ f : F⸨X⸩) = 0
    · have hf : (f : F⸨X⸩) = 0 := by rw [← hκ f, ha, map_zero]
      have ha' : κ f = 0 := Subtype.ext ha
      simp [hf, ha']
    · obtain ⟨ho, hl⟩ := orderIdentity_17 hΦ ha
      change (ι (κ f)).order = _ ∧ (ι (κ f)).leadingCoeff = _
      rw [← hκ f, ho, hl, (hahnSeries_10 _).1, (hahnSeries_10 _).2]
      simp [μ'])
  have hCD : C.subsemiringDep (D.map O.subtype) μ' Ψ := by
    refine ⟨hΨ, ?_⟩
    change C.ring.map (Ψ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map (algebraMap O F)).ring
    rw [hRMembership, hRootIffExtensions]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
      exact ⟨κ ⟨x, hx⟩, hGenusHcoverAdm ⟨x, hx⟩⟩
    · intro hz
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hz
      have hxa : Φ a.1 ∈ C.ring := by
        rw [← hCA]
        exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
      refine Subalgebra.mem_map.2 ⟨Φ a.1, hxa, ?_⟩
      have hLtInProof_12 : κ ⟨Φ a.1, hxa⟩ = a := Subtype.ext (by simp [κ])
      rw [AlgEquiv.coe_toAlgHom, ← hGenusHcoverAdm ⟨_, hxa⟩, AlgHom.comp_apply, hLtInProof_12]
  let restrictScalarsInProof_4 : Fin n → B →ₐ[O] O := fun i =>
    { toFun := fun b => ⟨χ i b.1, (hO _).2 ((hPtsEqSelfOfNhds i).1 b.1 b.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (by
        change χ i (algebraMap O A r) = (r : F)
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes]
        rfl) }
  choose q hq hqv using fun i => (freeRingFilterCondition O g D hDv).1 ((restrictScalarsInProof_4 i).comp (e.symm : D.ring →ₐ[O] B))
  have coeffInProof_55 : ∀ i (b : B), ((valueImpl (q i) (e b).1 : O) : F) = χ i b.1 := fun i b => by
    rw [← hqv i (e b)]
    simp [restrictScalarsInProof_4]
  have hvalImpl : ∀ i (a : A), valueImpl (O.subtype ∘ q i) (ι a) = χ i a := by
    intro i a
    obtain ⟨c, hc0, -, hc⟩ := hint a
    have hCBound_2 : c • a ∈ B := (hB _).2 (fun m => by rw [hIsUnitEqMapNeZeroIff]; exact hc m)
    have h1 : valueImpl (O.subtype ∘ q i) ((e ⟨c • a, hCBound_2⟩).1.map O.subtype) =
        O.subtype (valueImpl (q i) (e ⟨c • a, hCBound_2⟩).1) :=
      (((freeRingFilterCondition O g D hDv).2 (q i) (hq i)).2.2.2.2.1 F O.subtype).2 _
    have h2 : (e ⟨c • a, hCBound_2⟩).1.map O.subtype = c • ι a := by
      rw [← hIsUnitEqMapNeZeroIff]
      exact he ⟨c • a, hCBound_2⟩
    rw [h2, valueIdentity_3, Subring.coe_subtype, coeffInProof_55, map_smul, smul_eq_mul] at h1
    exact mul_left_cancel₀ hc0 h1
  refine ⟨O, ⟨D, q⟩, μ', Ψ, hO, ⟨hDv, hq⟩, ?_, hCD, fun i j => ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(coreInProof_3.cells.extensionsInProof_3 g).2 O D hDv hDsm L ρ, fun i j hij => ?_⟩,
      fun _ => ⟨(), by simp⟩⟩
    by_contra hNeInProof
    obtain ⟨f, hfB, hf1⟩ := (hPtsEqSelfOfNhds i).2 j (fun h => hNeInProof h.symm)
    set x := e ⟨f, hfB⟩
    have hu : IsUnit (valueImpl (q i) x.1 - valueImpl (q j) x.1) := by
      have hd : ((valueImpl (q i) x.1 - valueImpl (q j) x.1 : O) : F) = χ i f - χ j f := by
        rw [AddSubgroupClass.coe_sub, coeffInProof_55, coeffInProof_55]
      have hd0Impl : χ i f - χ j f ≠ 0 := fun h => by rw [h, map_zero] at hf1; exact zero_ne_one hf1
      refine isUnit_iff_exists_inv.2 ⟨⟨(χ i f - χ j f)⁻¹, (hO _).2 (by rw [map_inv₀, hf1, inv_one])⟩,
        Subtype.ext ?_⟩
      rw [MulMemClass.coe_mul, hd]
      exact mul_inv_cancel₀ hd0Impl
    have hρ : ∀ k, ρ (valueImpl (q k) x.1) = valueImpl (ρ ∘ q k) (x.1.map ρ) := fun k =>
      ((((freeRingFilterCondition O g D hDv).2 (q k) (hq k)).2.2.2.2.1 L ρ).2 x.1).symm
    have heq : ρ (valueImpl (q i) x.1 - valueImpl (q j) x.1) = 0 := by
      rw [map_sub, hρ, hρ, sub_eq_zero]
      exact congrArg (fun r => valueImpl r (x.1.map ρ)) hij
    exact (hu.map ρ).ne_zero heq
  · have hj : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    change p i j = valueImpl (O.subtype ∘ q i) (Ψ (C.f j))
    rw [← hGenusHcoverAdm ⟨_, hj⟩, AlgHom.comp_apply, hvalImpl, sumSmulIndex, hκ, ((freeRingFilterCondition F g C hC).2 (p i) (hp i)).2.1 j]


end Arithmetic.MilnorWood.MarkedCurves.ProofTable.MulFinsumFinsumInductionTheory
