import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace NumberFieldFinrankCondition_235

theorem laurentSeriesEqOne {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, algebraMapEqHahnSeries]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def derivationInProof_4 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (D0Impl : Derivation F L M) : Derivation ℤ L M where
  toFun := D0Impl
  map_add' := D0Impl.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (D0Impl x)
    exact (map_zsmul D0Impl n x).trans h1.symm
  map_one_eq_zero' := D0Impl.map_one_eq_zero
  leibniz' := D0Impl.leibniz

theorem derivationIdentity_49 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (D0Impl : Derivation F L M) (f : L) :
    derivationInProof_4 D0Impl f = D0Impl f := rfl

theorem orderEqCoeff {F : Type} [Field F] {Y W : F⸨X⸩} {b c : F} (hY : Y.order = 0)
    (hb : Y.coeff 0 = b) (hb0Impl : b ≠ 0) (hW : W.order = 0) (hc : W.coeff 0 = c) (hc0 : c ≠ 0) :
    (Y * W).order = 0 ∧ (Y * W).coeff 0 = b * c := by
  have hY0Impl : Y ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hb; exact hb0Impl hb.symm
  have hPolynomialGtAlgebraMap : W ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hc; exact hc0 hc.symm
  refine ⟨by rw [HahnSeries.order_mul hY0Impl hPolynomialGtAlgebraMap, hY, hW, add_zero], ?_⟩
  have := HahnSeries.coeff_mul_order_add_order Y W
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hY, hW, add_zero] at this
  rw [this, hb, hc]

theorem algebraMapIdentity_572 {F : Type} [Field F] (c : F) {Z : F⸨X⸩} {z : F} (hZImpl : Z.order = 0)
    (hz : Z.coeff 0 = z) (hz0Impl : z ≠ 0) : (algebraMap F F⸨X⸩ c / Z).coeff 0 = c / z := by
  have hZ0 : Z ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hz; exact hz0Impl hz.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hC : algebraMap F F⸨X⸩ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hAlgebraMapIdentity_19 : algebraMap F F⸨X⸩ c / Z * Z = algebraMap F F⸨X⸩ c := div_mul_cancel₀ _ hZ0
  have hq0Impl : algebraMap F F⸨X⸩ c / Z ≠ 0 := div_ne_zero hC hZ0
  have hordImpl : (algebraMap F F⸨X⸩ c / Z).order = 0 := by
    have h1 := HahnSeries.order_mul hq0Impl hZ0
    rw [hAlgebraMapIdentity_19, hZImpl, add_zero, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h1
    rw [LaurentSeries.algebraMap_apply]
    exact h1.symm
  have h2 := HahnSeries.coeff_mul_order_add_order (algebraMap F F⸨X⸩ c / Z) Z
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hordImpl, hZImpl, hz, add_zero, hAlgebraMapIdentity_19] at h2
  have h3 : (algebraMap F F⸨X⸩ c).coeff 0 = c := by simp [LaurentSeries.algebraMap_apply]
  rw [h3] at h2
  rw [eq_div_iff hz0Impl, ← h2]

theorem algebraMapInProof_99 {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {θ : F⸨X⸩} (c : F)
    (h : IsPluriform 1 A θ) : IsPluriform 1 A (algebraMap F F⸨X⸩ c * θ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      h.1 n hn, smul_zero]
  · have := Submodule.smul_mem _ (algebraMap F A c) h.2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem algebraMapLeOne_3 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (z : ℤ) :
    v (z : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have := FinitePlace.norm_le_one F v.maximalIdeal (z : 𝓞 F)
  simpa using this

theorem genEqAlgebraMap {m1 prodEqMul : ℝ≥0∞} (h1 : m1 < ⊤) (h2 : prodEqMul < ⊤) :
    ∃ s : ℕ, 0 < s ∧ 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m1) ≤ 1 ∧
      16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * prodEqMul) ≤ 1 := by
  have t : ∀ m : ℝ≥0∞, m < ⊤ → ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m) ≤ 1 := by
    intro m hm
    have h0 : Tendsto (fun s : ℕ => ((s ^ 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h3 : Tendsto (fun s : ℕ => 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m)) atTop (nhds 0) := by
      have := ENNReal.Tendsto.const_mul (a := 16) (ENNReal.Tendsto.mul_const h0 (Or.inr hm.ne))
        (Or.inr ENNReal.ofNat_ne_top)
      simp only [zero_mul, mul_zero] at this
      refine this.congr fun s => ?_
      simp [Nat.cast_pow, ENNReal.inv_pow]
    exact (h3.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨s, ⟨hs1, hs2Impl⟩, hs0⟩ := (((t m1 h1).and (t prodEqMul h2)).and (eventually_gt_atTop 0)).exists
  exact ⟨s, hs0, hs1, hs2Impl⟩

theorem subalgebraInProof_210 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (loc : WittVectorCardCondition) (g : ℕ) (j : K →ₐ[F] F⸨X⸩) (hgen : AlgebraMapRangeCondition F K g)
    (ht : ∃ t, (j t).order = 1) (D0Impl : Derivation F F⸨X⸩ F⸨X⸩)
    (hD0 : ∀ f, D0Impl f = LaurentSeries.derivative F f) (s : Set K) (f x : K) (hx : D0Impl (j x) = 1)
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M] (D : Derivation ℤ K M)
      (O : ValuationSubring K), IndexMatrixCondition O D s (f • D x)) :
    IsPluriform 1 (regularOff j) (j f) := by
  let _ : Algebra K F⸨X⸩ := (j : K →+* F⸨X⸩).toAlgebra
  let D : Derivation ℤ K F⸨X⸩ :=
    { toFun := fun u => D0Impl (j u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun n u => by
        simp only [RingHom.id_apply]
        rw [map_zsmul j n u, map_zsmul D0Impl n (j u)]
      map_one_eq_zero' := by
        show D0Impl (j 1) = 0
        rw [map_one]
        exact D0Impl.map_one_eq_zero
      leibniz' := fun a b => by
        show D0Impl (j (a * b)) = a • D0Impl (j b) + b • D0Impl (j a)
        rw [map_mul, D0Impl.leibniz]
        rfl }
  have hD : ∀ u, D u = D0Impl (j u) := fun u => rfl
  refine loc F K g j hgen ht (j f) fun O _ => ?_
  have hm := h F⸨X⸩ D O
  have e : f • D x = j f := by
    rw [hD, hx, Algebra.smul_def, mul_one]
    rfl
  rw [IndexMatrixCondition, e] at hm
  refine AddSubgroup.closure_mono ?_ hm
  rintro m ⟨a, ha, u, hu, -, rfl⟩
  refine ⟨a, ha, u, hu, ?_⟩
  rw [Algebra.smul_def, hD, hD0]
  rfl

theorem polynomialIdentity_70 {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x : A) (p : ℤ[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

end NumberFieldFinrankCondition_235

theorem locLaw : ArithmeticConditionCondition_100 := by
  intro orderTopInProof loc starIffHyperfilter locLaw_3 law two pts_3 orderTopLoc orderInProof_34 n r α β B hn hFH
  obtain ⟨N, hN, hdfImpl⟩ := orderInProof_34 n hn
  obtain ⟨R, hR, hspImpl⟩ := orderTopLoc n hn
  obtain ⟨N', hN', hsep⟩ := pts_3 n hn
  have hHNIdentity := (hsep ℂ (by exact_mod_cast hN')).2
  rw [Polynomial.map_mul] at hHNIdentity
  have hOfMulLeftIdentity := hHNIdentity.of_mul_left
  have hMinpolyIdentity_2 : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 3 := by
    have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 3 - C 2 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [← map_ofNat C 2]
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hm1 := law.2 _ hOfMulLeftIdentity hMinpolyIdentity_2.ge
  have hm2Impl := law.2 _ hHNIdentity (by
    rw [Polynomial.natDegree_mul hOfMulLeftIdentity.ne_zero hHNIdentity.of_mul_right.ne_zero]
    omega)
  obtain ⟨s, hs0, hs1, hs2Impl⟩ := NumberFieldFinrankCondition_235.genEqAlgebraMap hm1 hm2Impl
  set M : ℤ := N * (small (n + 1) : ℤ) with hMdefImpl
  have hM : M ≠ 0 := mul_ne_zero hN (by exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨|α| * r * Real.log |(M : ℝ)| + B + r * Real.log R + r * Real.log s, ?_⟩
  intro F _ _ a b c hr hb hc hab hac
  obtain ⟨K, _, _, x, y, w, j, hy2, hw2Impl, hjy, hValuationLeOne_2, hHahnSeries_47, hgen, hred⟩ :=
    hdfImpl F a b c hb hc hab hac
  obtain ⟨S, hS, hS0, hS1⟩ := orderTopInProof.heightOneSpectrum_13 F M hM
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hjy.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, hbrImpl⟩ := orderTopInProof.placeDistinct F K (n + 1) j (Nat.succ_pos n) hgen ht
  have hZModDistinct_3 : ∀ v ∉ S, GoodReduction (n + 1) (regularOff j) v.1 := by
    intro v hvImpl
    have h1 := hS v hvImpl
    have hN1 := NumberFieldFinrankCondition_235.algebraMapLeOne_3 v N
    have hs1 := NumberFieldFinrankCondition_235.algebraMapLeOne_3 v (small (n + 1) : ℤ)
    rw [hMdefImpl, Int.cast_mul, map_mul] at h1
    have inlInr : 0 ≤ v N := apply_nonneg _ _
    have hs0 : 0 ≤ v ((small (n + 1) : ℤ) : F) := apply_nonneg _ _
    have e1 : v (N : F) = 1 := by nlinarith
    have e2 : v ((small (n + 1) : ℤ) : F) = 1 := by nlinarith
    exact hbrImpl v (by exact_mod_cast e2) (hred v e1)
  have hle := hFH F F hr (regularOff j) S hpc hZModDistinct_3 1 one_pos
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at hle
  obtain ⟨D0Impl, hD0⟩ := orderTopInProof.leibniz F
  have hDx : D0Impl (j x) = 1 := by rw [hD0, hjy.1, NumberFieldFinrankCondition_235.laurentSeriesEqOne]
  have hyw := NumberFieldFinrankCondition_235.orderEqCoeff hjy.2.1 hjy.2.2.1 hjy.2.2.2 hValuationLeOne_2.2.1 hValuationLeOne_2.2.2.1 hValuationLeOne_2.2.2.2
  have hY0Impl : j y ≠ 0 := by
    intro h0
    have := hjy.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have hPolynomialGtAlgebraMap : j w ≠ 0 := by
    intro h0
    have := hValuationLeOne_2.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hc this.symm
  have hy2Impl : j y ^ 2 = j x ^ 3 - 2 := by rw [← map_pow, hy2, map_sub, map_pow, map_ofNat]
  have hMulDistinct_4 : y * w ≠ 0 := by
    intro h0
    apply mul_ne_zero hY0Impl hPolynomialGtAlgebraMap
    rw [← map_mul, h0, map_zero]
  have hinImpl : ∀ f : K, j f ∈ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    intro f
    obtain ⟨e, he0, he, hef⟩ := (orderTopInProof.cardLeDistBound F K (n + 1) j hgen ht).2.2 f
    have h1 : j e ∈ regularOff j := Algebra.subset_adjoin ⟨e, he, rfl⟩
    have h2 : j (e * f) ∈ regularOff j := Algebra.subset_adjoin ⟨e * f, hef, rfl⟩
    have hje : j e ≠ 0 := (_root_.map_ne_zero j).mpr he0
    have : j f = j (e * f) / j e := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have hclImpl : Subfield.closure {j x, j y, j w} ≤ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hinImpl x, hinImpl y, hinImpl w]
  set θ := j ((R : K) / (y * w)) with hθ
  set θ' := j ((R : K) / y) with hIcoMembership
  have hNormEqFactor : θ = (R : F⸨X⸩) / (j y * j w) := by rw [hθ, map_div₀, map_natCast, map_mul]
  have hMapDivIdentity_5 : θ' = (R : F⸨X⸩) / j y := by rw [hIcoMembership, map_div₀, map_natCast]
  have hValuePos_26 : θ.coeff 0 = R / (b * c) := by
    rw [hNormEqFactor, ← map_natCast (algebraMap F F⸨X⸩) R]
    exact NumberFieldFinrankCondition_235.algebraMapIdentity_572 _ hyw.1 hyw.2 (mul_ne_zero hb hc)
  have hMaxEqLtMaxOfLtRight : θ'.coeff 0 = R * c / (b * c) := by
    rw [hMapDivIdentity_5, ← map_natCast (algebraMap F F⸨X⸩) R,
      NumberFieldFinrankCondition_235.algebraMapIdentity_572 _ hjy.2.1 hjy.2.2.1 hjy.2.2.2]
    field_simp
  have hSubalgebraIdentity_70 : IsPluriform 1 (regularOff j) θ :=
    NumberFieldFinrankCondition_235.subalgebraInProof_210 loc (n + 1) j hgen ht D0Impl hD0 {x, y, w} _ x hDx
      fun M _ _ D O => (hspImpl K M D O x y w hMulDistinct_4 hy2 hw2Impl).2
  have hSubalgebraIdentity_41 : IsPluriform 1 (regularOff j) θ' :=
    NumberFieldFinrankCondition_235.subalgebraInProof_210 loc (n + 1) j hgen ht D0Impl hD0 {x, y, w} _ x hDx
      fun M _ _ D O => (hspImpl K M D O x y w hMulDistinct_4 hy2 hw2Impl).1
  have hint : ∀ v : FinitePlace F, IsIntegralForm 1 (regularOff j) θ v.1 ∧
      IsIntegralForm 1 (regularOff j) θ' v.1 := by
    intro v
    have hs' := fun O => hspImpl F⸨X⸩ F⸨X⸩ (NumberFieldFinrankCondition_235.derivationInProof_4 D0Impl) O (j x) (j y) (j w)
      (mul_ne_zero hY0Impl hPolynomialGtAlgebraMap) hy2Impl (by
        rw [← map_pow, hw2Impl]
        exact NumberFieldFinrankCondition_235.polynomialIdentity_70 (j : K →+* F⸨X⸩) x (existsDifferentiableOnEval n))
    refine ⟨fun O _ => ?_, fun O _ => ?_⟩
    · obtain ⟨u, hu, hvalImpl⟩ := starIffHyperfilter F⸨X⸩ (NumberFieldFinrankCondition_235.derivationInProof_4 D0Impl) O _ _ (hs' O).2
      refine ⟨u, hclImpl hu, ?_⟩
      rw [NumberFieldFinrankCondition_235.derivationIdentity_49, NumberFieldFinrankCondition_235.derivationIdentity_49, hDx, smul_eq_mul, mul_one,
        hD0] at hvalImpl
      rw [pow_one, hNormEqFactor]
      exact hvalImpl
    · obtain ⟨u, hu, hvalImpl⟩ := starIffHyperfilter F⸨X⸩ (NumberFieldFinrankCondition_235.derivationInProof_4 D0Impl) O _ _ (hs' O).1
      refine ⟨u, hclImpl hu, ?_⟩
      rw [NumberFieldFinrankCondition_235.derivationIdentity_49, NumberFieldFinrankCondition_235.derivationIdentity_49, hDx, smul_eq_mul, mul_one,
        hD0] at hvalImpl
      rw [pow_one, hMapDivIdentity_5]
      exact hvalImpl
  set k : F := (s : F)⁻¹ with hk
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0.ne'
  have injectiveAlgebraMap_26 : (R : F) ≠ 0 := by exact_mod_cast hR
  have commuteInProof_57 : (R : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (_root_.map_ne_zero _).2 injectiveAlgebraMap_26
  have hG1Impl : y ^ 2 = aeval x ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F)) := by
    rw [hy2, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
  have hG2Impl : (y * w) ^ 2 = aeval x (((X ^ 3 - 2) * existsDifferentiableOnEval n : ℤ[X]).map (Int.castRingHom F)) := by
    rw [mul_pow, hy2, hw2Impl, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, map_sub,
      map_pow, Polynomial.aeval_X, map_ofNat]
  have hPowIdentity_148 : AlgebraMapHahnSeriesCondition j x (y * w) a (b * c) :=
    ⟨hjy.1, by rw [map_mul]; exact hyw.1, by rw [map_mul]; exact hyw.2, mul_ne_zero hb hc⟩
  have hj1 : j (aeval x (C k) / y) = algebraMap F F⸨X⸩ (k / R) * θ' := by
    rw [hMapDivIdentity_5, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast]
    field_simp
  have hj2 : j (aeval x (C k) / (y * w)) = algebraMap F F⸨X⸩ (k / R) * θ := by
    rw [hNormEqFactor, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast, map_mul]
    field_simp
  have hOneBound_22 : (j (aeval x (C k) / y)).coeff 0 = k / b := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes]
    exact NumberFieldFinrankCondition_235.algebraMapIdentity_572 k hjy.2.1 hjy.2.2.1 hb
  have hLe_52 : (j (aeval x (C k) / (y * w))).coeff 0 = k / (b * c) := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_mul]
    exact NumberFieldFinrankCondition_235.algebraMapIdentity_572 k hyw.1 hyw.2 (mul_ne_zero hb hc)
  let η : InfinitePlace F → F⸨X⸩ := fun v =>
    if 1 ≤ v c then j (aeval x (C k) / y) else j (aeval x (C k) / (y * w))
  have hη : ∀ v, IsPluriform 1 (regularOff j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass 1 (regularOff j) (η v) σ := by
    intro v
    by_cases hvImpl : 1 ≤ v c
    · simp only [η, hvImpl, ↓reduceIte]
      refine ⟨by rw [hj1]; exact NumberFieldFinrankCondition_235.algebraMapInProof_99 _ hSubalgebraIdentity_41,
        by rw [hOneBound_22]; exact div_ne_zero (inv_ne_zero hsF) hb, fun σ _ => ?_⟩
      refine locLaw_3 F K (n + 1) _ (C k) x y a b j σ hgen hjy hG1Impl ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have residueEqZero_2 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [hHahnSeries_47, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', residueEqZero_2]
      convert hs1 using 2
      norm_num
    · simp only [η, hvImpl, ↓reduceIte]
      refine ⟨by rw [hj2]; exact NumberFieldFinrankCondition_235.algebraMapInProof_99 _ hSubalgebraIdentity_70,
        by rw [hLe_52]; exact div_ne_zero (inv_ne_zero hsF) (mul_ne_zero hb hc), fun σ _ => ?_⟩
      refine locLaw_3 F K (n + 1) _ (C k) x (y * w) a (b * c) j σ hgen hPowIdentity_148 hG2Impl ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have residueEqZero_2 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [hHahnSeries_47, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', residueEqZero_2, Polynomial.map_mul]
      convert hs2Impl using 2
      norm_num
  have key := two F (regularOff j) η θ θ' (b * c) c R _ (mul_ne_zero hb hc) hR hη hSubalgebraIdentity_70 hSubalgebraIdentity_41
    hValuePos_26 hMaxEqLtMaxOfLtRight (fun v => ⟨fun _ => (hint v).1, (hint v).2⟩) hle
  have hSMemR : (0 : ℝ) < s := by exact_mod_cast hs0
  have htermImpl : ∀ v : InfinitePlace F,
      Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c) = -Real.log s := by
    intro v
    have hvs : v (s : F) = s := InfinitePlace.map_natCast v s
    have hvc : 0 < v c := InfinitePlace.pos_iff.2 hc
    by_cases hvImpl : 1 ≤ v c
    · simp only [η, hvImpl, ↓reduceIte]
      rw [hOneBound_22, Real.posLog_eq_log (by rw [abs_of_pos hvc]; exact hvImpl)]
      have : k / b * (b * c) = k * c := by field_simp
      rw [this, map_mul, hk, map_inv₀, hvs, Real.log_mul (inv_ne_zero hSMemR.ne') hvc.ne',
        Real.log_inv]
      ring
    · simp only [η, hvImpl, ↓reduceIte]
      rw [hLe_52, (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos hvc]; exact (not_le.1 hvImpl).le)]
      have : k / (b * c) * (b * c) = k := by field_simp
      rw [this, hk, map_inv₀, hvs, Real.log_inv]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) *
      (Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c)) = -(finrank ℚ F * Real.log s) := by
    simp_rw [htermImpl]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  rw [hsum] at key
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have logInProof_159 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hls : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have hMDivisibility_2 : 0 ≤ Real.log |(M : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have h1 : α * primeSum (S : Set (FinitePlace F)) ≤ |α| * r * Real.log |(M : ℝ)| := by
    calc α * primeSum (S : Set (FinitePlace F))
        ≤ |α| * primeSum (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ |α| * (r * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hMDivisibility_2) (abs_nonneg α)
      _ = |α| * r * Real.log |(M : ℝ)| := by ring
  have h2 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd logInProof_159
  have h3 : (finrank ℚ F : ℝ) * Real.log s ≤ r * Real.log s := mul_le_mul_of_nonneg_right hd hls
  linarith

end Arithmetic.MilnorWood.SharpnessExamples
