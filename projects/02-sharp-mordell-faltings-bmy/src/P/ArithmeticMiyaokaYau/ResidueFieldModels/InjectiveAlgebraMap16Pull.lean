import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace injectiveAlgebraMap_16

open Height Finset

theorem infinitePlaceIdentity_21 {K : Type} [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, g w ^ w.mult = ∏ φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => g (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem cardEqFinrank_5 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (ψ : L →+* ℂ) :
    Nat.card {φ : F →+* ℂ // φ.comp (algebraMap L F) = ψ} = finrank L F := by
  let _ : Algebra L ℂ := ψ.toAlgebra
  rw [← AlgHom.card L F ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { toRingHom := φ.1, commutes' := fun a => RingHom.congr_fun φ.2 a }
      invFun := fun f => ⟨f.toRingHom, by ext a; exact f.commutes a⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

theorem infinitePlaceIdentity_25 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (f : InfinitePlace L → ℝ) :
    ∏ w : InfinitePlace F, f (w.comap (algebraMap L F)) ^ w.mult =
      (∏ v : InfinitePlace L, f v ^ v.mult) ^ finrank L F := by
  classical
  rw [infinitePlaceIdentity_21 (fun w => f (w.comap (algebraMap L F))), infinitePlaceIdentity_21 f, ← Finset.prod_pow]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : F →+* ℂ => φ.comp (algebraMap L F))
    (fun φ => f (InfinitePlace.mk (φ.comp (algebraMap L F))))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f (InfinitePlace.mk ψ))
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← cardEqFinrank_5 (F := F) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem mulHeightIdentity_9 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Finite ι] (y : ι → 𝓞 L) (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap L F (y i)) = mulHeight (fun i => (y i : L)) ^ finrank L F := by
  classical
  set y' : ι → 𝓞 F := fun i => algebraMap (𝓞 L) (𝓞 F) (y i) with hy'
  have hc : ∀ i, ((y' i : 𝓞 F) : F) = algebraMap L F (y i) := fun i => rfl
  have hyL : (fun i => (y i : L)) ≠ 0 := by
    intro h; apply hy; funext i; exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have nonnegativeGt : (fun i => algebraMap L F (y i)) ≠ 0 := by
    intro h; apply hyL; funext i; exact (algebraMap L F).injective (by simpa using congrFun h i)
  have hValuationDistinct : y' ≠ 0 := by
    intro h; apply nonnegativeGt; funext i; rw [← hc i, congrFun h i]; simp
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hValuationDistinct
  have hspanImpl : Ideal.span (Set.range y') =
      Ideal.map (algebraMap (𝓞 L) (𝓞 F)) (Ideal.span (Set.range y)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hspanImpl, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 F) F] at h2
  rw [NumberField.mulHeight_eq nonnegativeGt, NumberField.mulHeight_eq hyL]
  have hinf := infinitePlaceIdentity_25 (F := F) (fun v : InfinitePlace L => ⨆ i, v (y i : L))
  simp only [InfinitePlace.comap_apply] at hinf
  rw [hinf]
  set N : ℝ := (Ideal.absNorm (Ideal.span (Set.range y)) : ℝ)
  have hN : N ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have e1 : ∏ᶠ (v : FinitePlace L), ⨆ i, v (y i : L) = N⁻¹ := eq_inv_of_mul_eq_one_right h1
  have e2 : ∏ᶠ (v : FinitePlace F), ⨆ i, v (algebraMap L F (y i)) = (N ^ finrank L F)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    push_cast at h2; simpa [hc, N] using h2
  rw [e1, e2, mul_pow, inv_pow]

theorem mulHeightIdentity_7 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    mulHeight (fun i => algebraMap L F (x i)) = mulHeight x ^ finrank L F := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [mulHeight_zero]
  have hint : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i); exact ⟨n, hn, h⟩
  choose n hn hni using hint
  set M : ℕ := ∏ i, n i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have hLe_76 : ∀ i, IsIntegral ℤ ((M : L) * x i) := fun i => by
    have : (M : L) * x i = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * ((n i : L) * x i) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [this]; exact IsIntegral.mul (isIntegral_natCast _) (hni i)
  let y : ι → 𝓞 L := fun i => ⟨(M : L) * x i, hLe_76 i⟩
  have hy : y ≠ 0 := by
    intro h; apply hx; funext i
    have h3 : (M : L) * x i = 0 := by
      have := congrArg (fun t : 𝓞 L => (t : L)) (congrFun h i)
      exact this.trans (by simp)
    exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast hM)
  have eL : (fun i => (y i : L)) = (M : L) • x := by funext i; rfl
  have iooCarrier : (fun i => algebraMap L F (y i)) = (M : F) • fun i => algebraMap L F (x i) := by
    funext i
    show algebraMap L F ((M : L) * x i) = (M : F) * algebraMap L F (x i)
    rw [map_mul, map_natCast]
  have h := mulHeightIdentity_9 (F := F) y hy
  rw [eL, iooCarrier, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM),
    mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM)] at h
  exact h

theorem logHeightEqFinrank_12 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    logHeight (fun i => algebraMap L F (x i)) = finrank L F * logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeightIdentity_7, Real.log_pow]

theorem logHeightBound_18 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (b : ι → F) : logHeight (fun o : Option ι => o.elim 1 b) ≤ ∑ i, logHeight₁ (b i) := by
  classical
  have h0 : ∀ i, (![b i, 1] : Fin 2 → F) ≠ 0 := fun i h => by simpa using congrFun h 1
  have hprodImpl := logHeight_fun_prod_eq (x := fun i => (![b i, 1] : Fin 2 → F)) h0
  simp only [← logHeight₁_eq_logHeight] at hprodImpl
  rw [← hprodImpl]
  let f : Option ι → ι → Fin 2 := fun o a => o.elim 1 fun i => if a = i then 0 else 1
  have hf : (fun o : Option ι => o.elim 1 b) =
      (fun I : ι → Fin 2 => ∏ a, (![b a, 1] : Fin 2 → F) (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, f, Option.elim_some]
      rw [Finset.prod_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · simp
  rw [hf]
  exact logHeight_comp_le _ _

end injectiveAlgebraMap_16

namespace injectiveAlgebraMap_16

open Height Finset

def pull {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C) (hι : Function.Injective ι)
    (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) : A →+* B where
  toFun a := (h a).choose
  map_one' := hι (by rw [← (h 1).choose_spec, map_one, map_one])
  map_mul' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a * b), map_mul ι, hs a, hs b, map_mul f])
  map_zero' := hι (by rw [← (h 0).choose_spec, map_zero, map_zero])
  map_add' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a + b), map_add ι, hs a, hs b, map_add f])

theorem algebraMapIdentity_172 {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C)
    (hι : Function.Injective ι) (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) (a : A) :
    ι (pull ι hι f h a) = f a := (h a).choose_spec.symm

theorem exceptionalLeLogHeight {F : Type} [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] {ι : Type} [Fintype ι]
    (b : ι → F) :
    (finrank ℚ F : ℝ) * DynamicalSetting.heightImpl (fun o : Option ι => o.elim 1 fun i => algebraMap F AlgebraicClosureCarrier (b i))
      ≤ ∑ i, logHeight₁ (b i) := by
  classical
  set x : Option ι → AlgebraicClosureCarrier := fun o => o.elim 1 fun i => algebraMap F AlgebraicClosureCarrier (b i) with hxdef
  let φ : F →ₐ[ℚ] AlgebraicClosureCarrier := (algebraMap F AlgebraicClosureCarrier).toRatAlgHom
  have hle : DynamicalSetting.intermediateFieldInProof_48 x ≤ φ.fieldRange := by
    rw [DynamicalSetting.intermediateFieldInProof_48, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
    cases o with
    | none => exact ⟨1, map_one φ⟩
    | some i => exact ⟨b i, rfl⟩
  have hpre : ∀ l : DynamicalSetting.intermediateFieldInProof_48 x, ∃ a : F, algebraMap (DynamicalSetting.intermediateFieldInProof_48 x) AlgebraicClosureCarrier l =
      algebraMap F AlgebraicClosureCarrier a := fun l => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp (hle l.2)
    exact ⟨a, ha.symm⟩
  let e : DynamicalSetting.intermediateFieldInProof_48 x →+* F :=
    pull (algebraMap F AlgebraicClosureCarrier) (algebraMap F AlgebraicClosureCarrier).injective (algebraMap (DynamicalSetting.intermediateFieldInProof_48 x) AlgebraicClosureCarrier) hpre
  let _ : Algebra (DynamicalSetting.intermediateFieldInProof_48 x) F := e.toAlgebra
  have : IsScalarTower ℚ (DynamicalSetting.intermediateFieldInProof_48 x) F := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ F)
      ((algebraMap (DynamicalSetting.intermediateFieldInProof_48 x) F).comp (algebraMap ℚ (DynamicalSetting.intermediateFieldInProof_48 x)))) r
  let periodPairWeierstrassP_2 : Option ι → DynamicalSetting.intermediateFieldInProof_48 x := fun o =>
    ⟨x o, IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩⟩
  have hxL : (fun o => algebraMap (DynamicalSetting.intermediateFieldInProof_48 x) F (periodPairWeierstrassP_2 o)) =
      fun o : Option ι => o.elim 1 b := by
    funext o
    apply (algebraMap F AlgebraicClosureCarrier).injective
    rw [show algebraMap (DynamicalSetting.intermediateFieldInProof_48 x) F (periodPairWeierstrassP_2 o) = e (periodPairWeierstrassP_2 o) from rfl, algebraMapIdentity_172]
    cases o with
    | none => simp [periodPairWeierstrassP_2, x]
    | some i => rfl
  have hmapImpl := logHeightEqFinrank_12 (F := F) periodPairWeierstrassP_2
  rw [hxL] at hmapImpl
  have hH : DynamicalSetting.heightImpl x = logHeight periodPairWeierstrassP_2 / (finrank ℚ (DynamicalSetting.intermediateFieldInProof_48 x) : ℝ) := rfl
  have hrank := Module.finrank_mul_finrank ℚ (DynamicalSetting.intermediateFieldInProof_48 x) F
  have hpos : (0 : ℝ) < finrank ℚ (DynamicalSetting.intermediateFieldInProof_48 x) := by exact_mod_cast Module.finrank_pos
  calc (finrank ℚ F : ℝ) * DynamicalSetting.heightImpl x
      = finrank (DynamicalSetting.intermediateFieldInProof_48 x) F * logHeight periodPairWeierstrassP_2 := by
        rw [hH, ← hrank]; push_cast; field_simp
    _ = logHeight (fun o : Option ι => o.elim 1 b) := hmapImpl.symm
    _ ≤ ∑ i, logHeight₁ (b i) := logHeightBound_18 b

theorem adjoinLeSubmodule {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (j : K →+* K) (c : AlgebraicClosureCarrier) :
    ∃ c', j (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K c' := by
  obtain ⟨p, hp0, hpc⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)
  set q : Polynomial AlgebraicClosureCarrier := p.map (Int.castRingHom AlgebraicClosureCarrier)
  have hq0Impl : q ≠ 0 := by
    simpa [q] using (Polynomial.map_ne_zero_iff (Int.castRingHom AlgebraicClosureCarrier).injective_int).mpr hp0
  have oneLeExpExp : (q.map (algebraMap AlgebraicClosureCarrier K)).eval (j (algebraMap AlgebraicClosureCarrier K c)) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have : (algebraMap AlgebraicClosureCarrier K).comp (Int.castRingHom AlgebraicClosureCarrier) = j.comp (Int.castRingHom K) :=
      RingHom.ext_int _ _
    rw [this, ← Polynomial.hom_eval₂]
    have h2 : Polynomial.eval₂ (Int.castRingHom K) (algebraMap AlgebraicClosureCarrier K c) p =
        algebraMap AlgebraicClosureCarrier K (Polynomial.eval₂ (Int.castRingHom AlgebraicClosureCarrier) c p) := by
      rw [Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _
    rw [h2]
    have h3 : Polynomial.eval₂ (Int.castRingHom AlgebraicClosureCarrier) c p = 0 := by
      rw [Polynomial.aeval_def] at hpc
      rwa [show algebraMap ℤ AlgebraicClosureCarrier = Int.castRingHom AlgebraicClosureCarrier from RingHom.ext_int _ _] at hpc
    rw [h3, map_zero, map_zero]
  have hmem : j (algebraMap AlgebraicClosureCarrier K c) ∈ (q.map (algebraMap AlgebraicClosureCarrier K)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hq0Impl)]; exact oneLeExpExp
  rw [(IsAlgClosed.splits q).roots_map (algebraMap AlgebraicClosureCarrier K), Multiset.mem_map] at hmem
  obtain ⟨c', -, hc'⟩ := hmem
  exact ⟨c', hc'.symm⟩

theorem existsInjectiveAlgebraMap_2 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F AlgebraicClosureCarrier]
    [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F AlgebraicClosureCarrier K]
    (ρ : (AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) →* (K ≃+* K))
    (algebraMapInProof_148 : ∀ γ c, ρ γ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c))
    (algebraMapInProof_151 : ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a)
    (hadj : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤)
    (j : K ≃+* K) (hj : ∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) :
    ∃ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∀ y, j y = ρ γ y := by
  have hi : Function.Injective (algebraMap AlgebraicClosureCarrier K) := (algebraMap AlgebraicClosureCarrier K).injective
  let g := pull (algebraMap AlgebraicClosureCarrier K) hi ((j : K →+* K).comp (algebraMap AlgebraicClosureCarrier K))
    (adjoinLeSubmodule (j : K →+* K))
  let g' := pull (algebraMap AlgebraicClosureCarrier K) hi ((j.symm : K →+* K).comp (algebraMap AlgebraicClosureCarrier K))
    (adjoinLeSubmodule (j.symm : K →+* K))
  have hg : ∀ c, algebraMap AlgebraicClosureCarrier K (g c) = j (algebraMap AlgebraicClosureCarrier K c) := fun c =>
    algebraMapIdentity_172 _ hi _ _ c
  have hg' : ∀ c, algebraMap AlgebraicClosureCarrier K (g' c) = j.symm (algebraMap AlgebraicClosureCarrier K c) := fun c =>
    algebraMapIdentity_172 _ hi _ _ c
  have h1 : g.comp g' = RingHom.id AlgebraicClosureCarrier := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.apply_symm_apply]
  have h2 : g'.comp g = RingHom.id AlgebraicClosureCarrier := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.symm_apply_apply]
  let γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom g g' h1 h2) fun a => by
    apply hi
    show algebraMap AlgebraicClosureCarrier K (g _) = _
    rw [hg, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K₀ K, hj]
  refine ⟨γ, fun y => ?_⟩
  have hle : Subfield.closure (Set.range (algebraMap AlgebraicClosureCarrier K) ∪ Set.range (algebraMap K₀ K)) ≤
      RingHom.eqLocusField (j : K →+* K) ((ρ γ : K ≃+* K) : K →+* K) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · show j (algebraMap AlgebraicClosureCarrier K c) = ρ γ (algebraMap AlgebraicClosureCarrier K c)
      rw [algebraMapInProof_148, ← hg]; rfl
    · show j (algebraMap K₀ K a) = ρ γ (algebraMap K₀ K a)
      rw [hj, algebraMapInProof_151]
  rw [← IntermediateField.adjoin_toSubfield, hadj, IntermediateField.top_toSubfield] at hle
  exact hle (Subfield.mem_top y)

end injectiveAlgebraMap_16

theorem injectiveAlgebraMap_16 : TowerConstantsCondition_7 := by
  intro schemeInProof_20 F K₀ _ _ _ _ logHeightInProof_9 K _ _ _ _ _ _ _ _ X d hadj hx hD n z G hP
  obtain ⟨⟨ρ, algebraMapInProof_148, algebraMapInProof_151⟩, hfix, -⟩ := schemeInProof_20 F K₀ logHeightInProof_9 K X d hadj hx hD
  obtain ⟨hInfinitePlace_29, hG0Impl, mvPolynomialEval_42, hdegImpl⟩ := hP
  have hinj : Function.Injective (algebraMap F AlgebraicClosureCarrier) := (algebraMap F AlgebraicClosureCarrier).injective
  have hsupp : (G.map (algebraMap F AlgebraicClosureCarrier)).support = G.support :=
    MvPolynomial.support_map_of_injective G hinj
  have onePoint_33 : SmoothCurve.CoeffConditionCondition n (fun i => algebraMap K₀ K (z i))
      (G.map (algebraMap F AlgebraicClosureCarrier)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ IntermediateField.adjoin F (Set.range z) := hInfinitePlace_29 ▸ IntermediateField.mem_top
      let φ := IsScalarTower.toAlgHom F K₀ K
      have h1 : φ a ∈ (IntermediateField.adjoin F (Set.range z)).map φ := ⟨a, ha, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      have hle : IntermediateField.adjoin F (Set.range (φ ∘ z)) ≤
          (IntermediateField.adjoin AlgebraicClosureCarrier
            (Set.range fun i => algebraMap K₀ K (z i))).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin AlgebraicClosureCarrier _ hy
      exact hle h1
    · intro h
      exact hG0Impl (MvPolynomial.map_injective _ hinj (by rw [h, map_zero]))
    · rw [MvPolynomial.aeval_map_algebraMap]
      show MvPolynomial.aeval (algebraMap K₀ K ∘ z) G = 0
      rw [MvPolynomial.aeval_algebraMap_apply, mvPolynomialEval_42, map_zero]
    · unfold MvPolynomial.totalDegree
      rw [hsupp]
      exact hdegImpl
  let C : ComputableIrreducibleCondition F K n :=
    { ρ := ρ
      z := fun i => algebraMap K₀ K (z i)
      G := G.map (algebraMap F AlgebraicClosureCarrier)
      heightConjectureIffRoot := algebraMapInProof_148
      fix := fun γ i => algebraMapInProof_151 γ (z i)
      finsuppEqAdd := onePoint_33
      rat := fun m => ⟨G.coeff m, (MvPolynomial.coeff_map _ _ _).symm⟩ }
  have hH : C.H = DynamicalSetting.heightImpl (fun o : Option (G.map (algebraMap F AlgebraicClosureCarrier)).support =>
      o.elim 1 fun m => algebraMap F AlgebraicClosureCarrier (G.coeff m)) := by
    show ht _ = _
    unfold ht
    congr 1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    refine (injectiveAlgebraMap_16.exceptionalLeLogHeight (fun m : (G.map (algebraMap F AlgebraicClosureCarrier)).support => G.coeff m)).trans
      (le_of_eq ?_)
    rw [Finset.sum_coe_sort (G.map (algebraMap F AlgebraicClosureCarrier)).support
      (fun m => Height.logHeight₁ (G.coeff m)),
      hsupp]
    rfl
  · rw [hH]
    unfold DynamicalSetting.heightImpl
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  · intro y
    constructor
    · intro hy
      refine hfix y fun j hj => ?_
      obtain ⟨γ, hγ⟩ := injectiveAlgebraMap_16.existsInjectiveAlgebraMap_2 ρ algebraMapInProof_148 algebraMapInProof_151 hadj j hj
      rw [hγ]
      exact hy γ fun a => γ.commutes a
    · rintro ⟨a, rfl⟩ γ _
      exact algebraMapInProof_151 γ a
  · intro E _ _ y hy γ hγ
    have hle : Subfield.closure (Set.range (algebraMap K₀ K) ∪
        Set.range fun a : E => algebraMap AlgebraicClosureCarrier K (up a)) ≤
        RingHom.eqLocusField ((ρ γ : K ≃+* K) : K →+* K) (RingHom.id K) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact algebraMapInProof_151 γ a
      · show ρ γ (algebraMap AlgebraicClosureCarrier K (up a)) = algebraMap AlgebraicClosureCarrier K (up a)
        rw [algebraMapInProof_148, hγ]
    exact hle hy

end Arithmetic.Parshin.Scheme
