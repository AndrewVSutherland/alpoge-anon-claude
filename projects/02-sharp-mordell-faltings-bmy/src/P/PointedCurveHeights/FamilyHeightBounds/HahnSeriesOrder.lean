import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



namespace hahnSeries

open MilnorWood IntermediateField
open scoped LaurentSeries

theorem coeffNeZero_6 {R : Type} [Zero R] {x : HahnSeries ℤ R} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hx

theorem orderIffCoeff_3 {R : Type} [Zero R] (x : HahnSeries ℤ R) :
    0 ≤ x.order ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hlt
    exact coeffNeZero_6 hx (h _ hlt)

theorem orderIdentity_9 {F : Type} [Field F] {x : F⸨X⸩} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

section
variable (k k' : Type) [Field k] [Field k'] [Algebra k k']

def toFunAlgebraMap_3 : k⸨X⸩ →ₐ[k] k'⸨X⸩ where
  toFun x := x.map (algebraMap k k')
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    have := congrArg (fun s : k'⸨X⸩ => s.coeff n)
      (HahnSeries.map_mul (Γ := ℤ) ((algebraMap k k' : k →+* k') : k →ₙ+* k')
        (x := x) (y := y))
    exact this
  map_zero' := by
    ext
    simp
  map_add' x y := by
    ext
    simp
  commutes' a := by
    ext n
    have h1 : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
      rw [HahnSeries.algebraMap_apply']
      simp
    have h2 : (algebraMap k k'⸨X⸩ a) = HahnSeries.C (algebraMap k k' a) := by
      rw [HahnSeries.algebraMap_apply']
      simp [PowerSeries.algebraMap_apply]
    rw [h1, h2, HahnSeries.map_coeff, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp

theorem algebraMapEqHahnSeries_8 (a : k) :
    algebraMap k k'⸨X⸩ a = HahnSeries.C (algebraMap k k' a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply]

theorem coeffEqAlgebraMap_5 (x : k⸨X⸩) (n : ℤ) :
    (toFunAlgebraMap_3 k k' x).coeff n = algebraMap k k' (x.coeff n) := rfl

theorem orderIdentity_16 (x : k⸨X⸩) : (toFunAlgebraMap_3 k k' x).order = x.order := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : toFunAlgebraMap_3 k k' x ≠ 0 := by
    intro h
    apply coeffNeZero_6 hx
    have := congrArg (fun s : k'⸨X⸩ => s.coeff x.order) h
    simpa [coeffEqAlgebraMap_5] using this
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeffEqAlgebraMap_5]
    simpa using coeffNeZero_6 hx
  · by_contra hlt
    push Not at hlt
    have := coeffNeZero_6 hx'
    rw [coeffEqAlgebraMap_5, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero] at this
    exact this rfl

def valuationSubringInProof_18 : k' →ₐ[k] k'⸨X⸩ where
  toRingHom := algebraMap k' k'⸨X⸩
  commutes' a := by
    change algebraMap k' k'⸨X⸩ (algebraMap k k' a) = algebraMap k k'⸨X⸩ a
    rw [algebraMapEqHahnSeries_8 k' k', algebraMapEqHahnSeries_8 k k']
    simp

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K'] [Algebra.IsPushout k K k' K']

def lift (j : K →ₐ[k] k⸨X⸩) : K' →ₐ[k'] k'⸨X⸩ :=
  { (Algebra.pushoutDesc K' ((toFunAlgebraMap_3 k k').comp j) (valuationSubringInProof_18 k k')
      (fun _ _ => mul_comm _ _)).toRingHom with
    commutes' := fun a => by
      have := Algebra.pushoutDesc_right K' ((toFunAlgebraMap_3 k k').comp j) (valuationSubringInProof_18 k k')
        (fun _ _ => mul_comm _ _) a
      convert this using 1
      rfl }

theorem liftEqAlgebraMap_2 (j : K →ₐ[k] k⸨X⸩) (f : K) :
    lift (K' := K') j (algebraMap K K' f) = toFunAlgebraMap_3 k k' (j f) :=
  Algebra.pushoutDesc_left K' ((toFunAlgebraMap_3 k k').comp j) (valuationSubringInProof_18 k k') _ f

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

omit [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'] in
theorem orderNonneg_5 (j : K →ₐ[k] k⸨X⸩) (J : K' →ₐ[k'] k'⸨X⸩)
    (hJImpl : ∀ f, J (algebraMap K K' f) = toFunAlgebraMap_3 k k' (j f)) {ι : Type}
    (b : Module.Basis ι k k') (s : Finset ι) (c : ι → K)
    (h : 0 ≤ (J (∑ i ∈ s, algebraMap K K' (c i) * algebraMap k' K' (b i))).order) :
    ∀ i ∈ s, 0 ≤ (j (c i)).order := by
  rw [orderIffCoeff_3] at h
  have key : ∀ n < 0, ∀ i ∈ s, (j (c i)).coeff n = 0 := by
    intro n hn
    have h1 := h n hn
    have h2 : ∑ i ∈ s, (j (c i)).coeff n • b i = 0 := by
      rw [← h1, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hJImpl, AlgHom.commutes, algebraMapEqHahnSeries_8 k' k', HahnSeries.C_apply,
        HahnSeries.coeff_mul_single_zero, coeffEqAlgebraMap_5, Algebra.smul_def]
      simp
    exact linearIndependent_iff'.mp b.linearIndependent s _ h2
  intro i hi
  rw [orderIffCoeff_3]
  exact fun n hn => key n hn i hi

theorem ringHomIffBind [Algebra.IsPushout k K k' K'] [Algebra.IsAlgebraic k k'] (j : K →ₐ[k] k⸨X⸩)
    (J : K' →ₐ[k'] k'⸨X⸩) (hJImpl : ∀ f, J (algebraMap K K' f) = toFunAlgebraMap_3 k k' (j f)) (z : K)
    (hz : (j z).order = 1) (W : ValuationSubring K')
    (hW : ∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) (f : K') :
    f ∈ W ↔ 0 ≤ (J f).order := by
  have hk : ∀ a : k, algebraMap k K' a ∈ W := by
    intro a
    rw [IsScalarTower.algebraMap_apply k K K', hW, AlgHom.commutes]
    rw [algebraMapEqHahnSeries_8 k k, HahnSeries.order_C]
  have hk' : ∀ a : k', algebraMap k' K' a ∈ W := by
    intro a
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := k) a
    let φ : k →+* W :=
      { toFun := fun c => ⟨algebraMap k K' c, hk c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x y) }
    have hcomp : (algebraMap W K').comp φ = algebraMap k K' := by
      ext c
      rfl
    have hint : IsIntegral W (algebraMap k' K' a) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
        Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hpa, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  have hle : ∀ f, 0 ≤ (J f).order → f ∈ W := by
    intro f hf
    let b := Module.Basis.ofVectorSpace k k'
    let B := (Algebra.IsPushout.out (R := k) (S := K) (R' := k') (S' := K')).basis b
    have hB : ∀ i, B i = algebraMap k' K' (b i) := fun i => by
      rw [IsBaseChange.basis_apply]
      rfl
    have hf' : f = ∑ i ∈ (B.repr f).support,
        algebraMap K K' (B.repr f i) * algebraMap k' K' (b i) := by
      conv_lhs => rw [← B.linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Algebra.smul_def, hB]
    rw [hf'] at hf ⊢
    have hc := orderNonneg_5 j J hJImpl b _ _ hf
    exact sum_mem fun i hi => mul_mem ((hW _).2 (hc i hi)) (hk' _)
  refine ⟨fun hfW => ?_, hle f⟩
  by_contra hneg
  push Not at hneg
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hneg
  have hJz : (J (algebraMap K K' z)).order = 1 := by
    rw [hJImpl, orderIdentity_16, hz]
  have hz0Impl : J (algebraMap K K' z) ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hJz
    exact absurd hJz (by norm_num)
  have hPNat_2 : j z ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hz
    exact absurd hz (by norm_num)
  have hJInvIdentity : J f ≠ 0 := (map_ne_zero J).2 rEqZero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (J f).order = -(n : ℤ) := ⟨(-(J f).order).toNat, by omega⟩
  have hg0 : J (f * algebraMap K K' z ^ n) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero hJInvIdentity (pow_ne_zero _ hz0Impl)
  have hg : (J (f * algebraMap K K' z ^ n)).order = 0 := by
    rw [map_mul, map_pow, HahnSeries.order_mul hJInvIdentity (pow_ne_zero _ hz0Impl), HahnSeries.order_pow,
      hJz, hn]
    simp
  have hgi : (f * algebraMap K K' z ^ n)⁻¹ ∈ W :=
    hle _ (by rw [map_inv₀, orderIdentity_9 hg0, hg, neg_zero])
  have hmem : algebraMap K K' (z ^ n)⁻¹ ∈ W := by
    have : algebraMap K K' (z ^ n)⁻¹ = f * (f * algebraMap K K' z ^ n)⁻¹ := by
      rw [map_inv₀, map_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ rEqZero, one_mul]
    rw [this]
    exact mul_mem hfW hgi
  rw [hW, map_inv₀, map_pow, orderIdentity_9 (pow_ne_zero _ hPNat_2), HahnSeries.order_pow, hz] at hmem
  simp at hmem
  omega

end

theorem rangeIff_13 (hG : DomIntegralIdentityFinFaceData) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (hK : IsFunctionFieldImpl k K) (j : K →ₐ[k] k⸨X⸩) {φ : K} (hφ : Field.ValuationSubringAlgebraMapCondition j φ)
    (hahnSeries_11 : (j φ).order < 0) (hφt : Transcendental k φ) (f : K) :
    Field.ValuationSubringAlgebraMapCondition j f ↔ f ∈ existsCharZeroIsAlgClosed_2 k φ := by
  have hfin : FiniteDimensional k⟮φ⟯ K := (hG.dimensionInProof k K hK.1).1 φ hφt
  obtain ⟨-, hopenInProof, hValuationIdentity, -, -⟩ := hG.closure k K φ hφt hfin
  have hstdImpl := (hG.dimensionInProof_4 k K hK.1 φ hφt).2.1
  have hφc : φ ∈ existsCharZeroIsAlgClosed_2 k φ := by
    show IsIntegral _ φ
    exact isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ}))
  constructor
  · intro hf
    let A : Subring K := (existsCharZeroIsAlgClosed_2 k φ).toSubring
    have : IsDedekindDomain A := hopenInProof
    have : IsFractionRing A K := by
      refine IsFractionRing.of_field A K fun x => ?_
      obtain ⟨c, hc, hc0, hcx⟩ := hValuationIdentity x
      have hCNotMemAdjoin : c ∈ existsCharZeroIsAlgClosed_2 k φ := by
        show IsIntegral _ c
        exact isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {φ}))
      refine ⟨⟨c * x, hcx⟩, ⟨c, hCNotMemAdjoin⟩, ?_⟩
      exact (mul_div_cancel_left₀ x hc0).symm
    refine (hG.dimensionInProof_5 K A ‹_› ‹_›).1 A le_rfl f fun W hW => ?_
    exact hf W (fun a => hW (Subalgebra.algebraMap_mem (existsCharZeroIsAlgClosed_2 k φ) a)) ⟨φ, hW hφc, hahnSeries_11⟩
  · intro hf P hP hy
    exact (hstdImpl P hP).2 (hφ P hP hy) hf

theorem rangeEqIdeal : ArithmeticSmoothCurveCondition_14 := by
  intro hG hECImpl k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hgen j hz
  obtain ⟨hpushImpl, hK', fIdentity⟩ := hG.dimensionInProof_13 k K k' K' hK halg hgen
  have := hpushImpl
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  obtain ⟨z, hz⟩ := hz
  let J : K' →ₐ[k'] k'⸨X⸩ := lift j
  have hJImpl : ∀ f, J (algebraMap K K' f) = toFunAlgebraMap_3 k k' (j f) := liftEqAlgebraMap_2 j
  have hW : ∀ W : ValuationSubring K', (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) →
      ∀ f, f ∈ W ↔ 0 ≤ (J f).order := fun W hW f => ringHomIffBind j J hJImpl z hz W hW f
  have hToNatIdentity : AlgebraMapRangeCondition k K _ := ((hG.dimensionInProof_7 k K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨φ, hφ, hahnSeries_11⟩ := hG.dimensionInProof_3 k K _ j hToNatIdentity ⟨z, hz⟩
  have hPL := (hG.haveIPrime k K _ j hToNatIdentity ⟨z, hz⟩).2
  have hφt : Transcendental k φ := by
    intro hahnSeries_12
    obtain ⟨c, hc⟩ := hK.2 φ hahnSeries_12
    rw [← hc, AlgHom.commutes, algebraMapEqHahnSeries_8 k k, HahnSeries.order_C] at hahnSeries_11
    exact lt_irrefl _ hahnSeries_11
  have hφ' : Field.ValuationSubringAlgebraMapCondition J (algebraMap K K' φ) := by
    intro P hP hy
    obtain ⟨y, hyP, hy⟩ := hy
    have hQ : ∀ a : k, algebraMap k K a ∈ P.comap (algebraMap K K') := fun a => by
      show algebraMap K K' (algebraMap k K a) ∈ P
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
      exact hP _
    by_cases hex : ∃ y ∈ P.comap (algebraMap K K'), (j y).order < 0
    · exact hφ _ hQ hex
    · push Not at hex
      have hQW : ∀ f, algebraMap K K' f ∈ P ↔ 0 ≤ (j f).order := fun f =>
        ⟨fun h => hex f h, fun h => hPL _ hQ hex f h⟩
      exact absurd ((hW P hQW y).1 hyP) (not_le.2 hy)
  have hAlgebraMapEqBy_55 : (J (algebraMap K K' φ)).order < 0 := by
    rw [hJImpl, orderIdentity_16]
    exact hahnSeries_11
  have hRangeIdentity_13 : {f | Field.ValuationSubringAlgebraMapCondition J f} = (existsCharZeroIsAlgClosed_2 k' (algebraMap K K' φ) : Set K') :=
    Set.ext fun f => rangeIff_13 hG hK' J hφ' hAlgebraMapEqBy_55 (fIdentity φ hφt).1 f
  have hsetImpl : {f | Field.ValuationSubringAlgebraMapCondition j f} = (existsCharZeroIsAlgClosed_2 k φ : Set K) :=
    Set.ext fun f => rangeIff_13 hG hK j hφ hahnSeries_11 hφt f
  have hclImpl := hECImpl k K k' K' hK halg hgen φ hφt
  refine ⟨J, fun f => hJImpl f, ?_, hW⟩
  show Algebra.adjoin k' (J '' {f | Field.ValuationSubringAlgebraMapCondition J f}) = Algebra.adjoin k'
    ((fun y : k⸨X⸩ => y.map (algebraMap k k')) ''
      (Algebra.adjoin k (j '' {f | Field.ValuationSubringAlgebraMapCondition j f})))
  rw [hRangeIdentity_13, hsetImpl, hclImpl]
  have e1 : Algebra.adjoin k (j '' (existsCharZeroIsAlgClosed_2 k φ : Set K)) = (existsCharZeroIsAlgClosed_2 k φ).map j := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq]
  have e2 : ∀ T : Set K', Algebra.adjoin k' (J '' (Algebra.adjoin k' T : Set K')) =
      Algebra.adjoin k' (J '' T) := fun T => by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq, AlgHom.map_adjoin]
  rw [e1, e2, Subalgebra.coe_map, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ => hJImpl x

end hahnSeries

theorem hahnSeries : ArithmeticSmoothCurveCondition_14 := by
  exact hahnSeries.rangeEqIdeal

end Arithmetic.SmoothCurve
