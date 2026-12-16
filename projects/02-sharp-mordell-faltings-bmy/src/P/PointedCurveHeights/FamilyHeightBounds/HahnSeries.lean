import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



namespace hahnSeries_2
open MilnorWood CategoryTheory AlgebraicGeometry NumberField
open LaurentSeries (derivative)
open scoped LaurentSeries

section Series
variable {F : Type} [Field F]

theorem laurentSeriesEqCoeff (f : F⸨X⸩) (n : ℤ) :
    (derivative F f).coeff n = ((n + 1 : ℤ) : F) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul]
  simp

theorem coeffNeZero_6 {w : F⸨X⸩} (hw : w ≠ 0) : w.coeff w.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact mt HahnSeries.leadingCoeff_eq_zero.1 hw

theorem orderEqZero_3 {w : F⸨X⸩} (hneg : ∀ n < 0, w.coeff n = 0) (h0 : w.coeff 0 ≠ 0) :
    w.order = 0 := by
  have hw : w ≠ 0 := fun h => h0 (by simp [h])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  exact coeffNeZero_6 hw (hneg _ (not_le.1 hlt))

theorem coeffIdentity_54 {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0) (hg : 0 ≤ g.order) :
    (∀ n < 0, (g * w).coeff n = 0) ∧ (g * w).coeff 0 = g.coeff 0 * w.coeff 0 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  have hordImpl : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hordImpl]; omega), ?_⟩
  rcases hg.lt_or_eq with hlt | heq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := g) hlt,
      HahnSeries.coeff_eq_zero_of_lt_order (x := g * w) (by rw [hordImpl]; exact hlt), zero_mul]
  · have := HahnSeries.coeff_mul_order_add_order g w
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq, hw0, add_zero] at this
    exact this

theorem orderNonneg {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0)
    (hneg : ∀ n < 0, (g * w).coeff n = 0) (h0 : (g * w).coeff 0 ≠ 0) : 0 ≤ g.order := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at h0
  have hordImpl : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  by_contra hlt
  exact coeffNeZero_6 (mul_ne_zero hg0 hw) (by rw [hordImpl]; exact hneg _ (not_le.1 hlt))

theorem derivativeIdentity_14 {f : F⸨X⸩} (hf : f.order = 1) (m : ℕ) :
    (derivative F f ^ m).order = 0 ∧ derivative F f ^ m ≠ 0 ∧
      (derivative F f ^ m).coeff 0 = f.coeff 1 ^ m ∧ f.coeff 1 ≠ 0 := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : f.coeff 1 ≠ 0 := by
    have := coeffNeZero_6 rEqZero
    rwa [hf] at this
  have hneg : ∀ n < 0, (derivative F f).coeff n = 0 := fun n hn => by
    rw [laurentSeriesEqCoeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf]; omega), mul_zero]
  have hd0Impl : (derivative F f).coeff 0 = f.coeff 1 := by
    rw [laurentSeriesEqCoeff]
    simp
  have hu0 : (derivative F f).order = 0 := orderEqZero_3 hneg (by rw [hd0Impl]; exact hc)
  have hu : derivative F f ≠ 0 := fun h => hc (by rw [← hd0Impl, h]; simp)
  refine ⟨by rw [HahnSeries.order_pow, hu0, smul_zero], pow_ne_zero _ hu, ?_, hc⟩
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (derivative F f ^ k).order := by rw [HahnSeries.order_pow, hu0, smul_zero]
    rw [pow_succ, (coeffIdentity_54 hu0 hu hk).2, ih, hd0Impl, pow_succ]

end Series

section primeAlgebraicNumbers
variable {F : Type} [Field F]

theorem logIdentity_241 (v : InfinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (InfinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (InfinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

variable [NumberField F]

theorem logIdentity_233 (v : FinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (FinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (FinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

theorem infinitePlaceEqZero_15 {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) +
      ∑ᶠ v : FinitePlace F, Real.log (v c) = 0 := by
  have h := NumberField.prod_abs_eq_one hc
  have h1 : ∀ w : InfinitePlace F, 0 < w c ^ w.mult :=
    fun w => pow_pos (InfinitePlace.pos_iff.2 hc) _
  have h2 : ∀ w : FinitePlace F, 0 < w c := fun w => FinitePlace.pos_iff.2 hc
  have hA : ∏ w : InfinitePlace F, w c ^ w.mult ≠ 0 := (Finset.prod_pos fun w _ => h1 w).ne'
  have hB : ∏ᶠ w : FinitePlace F, w c ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have := congrArg Real.log h
  rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun w _ => (h1 w).ne'),
    Real.log_finprod h2] at this
  simpa [Real.log_pow] using this

theorem finitePlaceIff_2 {c : F} (hc : c ≠ 0) (m : ℕ) (a' : FinitePlace F → F) :
    {v : FinitePlace F | v (a' v * c ^ m) ≠ 1}.Finite ↔
      {v : FinitePlace F | v (a' v) ≠ 1}.Finite := by
  have hC : (Function.mulSupport fun v : FinitePlace F => v c).Finite :=
    FinitePlace.hasFiniteMulSupport hc
  constructor
  · intro hf
    refine (hf.union hC).subset fun v hvImpl => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn hvImpl
    apply hvImpl
    rw [← hn.1, map_mul, map_pow, hn.2, one_pow, mul_one]
  · intro hf
    refine (hf.union hC).subset fun v hvImpl => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn hvImpl
    apply hvImpl
    rw [map_mul, map_pow, hn.1, hn.2, one_pow, mul_one]

theorem infinitePlaceIdentity {c : F} (hc : c ≠ 0) (m : ℕ) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hfin : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v * c ^ m)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v * c ^ m)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) := by
  have hP := infinitePlaceEqZero_15 hc
  simp only [logIdentity_241 _ (ha _) hc, logIdentity_233 _ (ha' _) hc]
  have hs1 : Function.HasFiniteSupport fun v : FinitePlace F => Real.log (v (a' v)) := by
    refine hfin.subset fun v hvImpl => ?_
    simp only [Function.mem_support] at hvImpl
    simp only [Set.mem_ofPred_eq]
    intro h1
    rw [h1, Real.log_one] at hvImpl
    exact hvImpl rfl
  have hs2Impl : Function.HasFiniteSupport fun v : FinitePlace F => (m : ℝ) * Real.log (v c) := by
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun v hvImpl => ?_
    simp only [Function.mem_support] at hvImpl
    simp only [Function.mem_mulSupport]
    intro h1
    rw [h1, Real.log_one, mul_zero] at hvImpl
    exact hvImpl rfl
  rw [finsum_add_distrib hs1 hs2Impl, ← mul_finsum]
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (a v)) + m * Real.log (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hI]
  linear_combination (m : ℝ) * hP

end primeAlgebraicNumbers

section MvPolynomialPolynomialConstBallData
variable {F : Type} [Field F] {C : SmoothCurve F}

theorem submoduleMembership_88 (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = localRing x) {n : ℕ} (y : Fin n → C.X) (m : ℕ) :
    ∀ ω, ω ∈ C.submoduleField_3 (Set.range y) m ↔
      ∀ W ∉ Set.range fun i => (e (y i)).1, Over F W → ω ∈ pluriformsOn F m (W : Set C.field) := by
  intro ω
  have hsetImpl : ∀ x, (((e x).1 : ValuationSubring C.field) : Set C.field) =
      ((localRing x : Subring C.field) : Set C.field) := fun x => by
    rw [← he x]
    rfl
  simp only [submoduleField_3, Submodule.mem_iInf]
  constructor
  · intro h W hW hO
    have hx : e.symm ⟨W, hO⟩ ∉ Set.range y := by
      rintro ⟨i, hi⟩
      exact hW ⟨i, by simp only [hi, Equiv.apply_symm_apply]⟩
    have := h _ hx
    rwa [← hsetImpl, Equiv.apply_symm_apply] at this
  · intro h x hx
    have hW : (e x).1 ∉ Set.range fun i => (e (y i)).1 := by
      rintro ⟨i, hi⟩
      exact hx ⟨i, e.injective (Subtype.ext hi)⟩
    have := h _ hW (e x).2
    rwa [hsetImpl] at this

theorem valuationLtOne_32 (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = localRing x) (x : C.X) {g : C.field}
    (h : VanishesAt x g) : (e x).1.valuation g < 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  have hmem : ∀ z : C.field, z ∈ (e x).1 ↔ ∃ b, algebraMap _ C.field b = z := fun z => by
    change z ∈ (e x).1.toSubring ↔ _
    rw [he x]
    rfl
  have mem : algebraMap _ C.field a ∈ (e x).1 := (hmem _).2 ⟨a, rfl⟩
  refine ((e x).1.valuation_lt_one_iff ⟨_, mem⟩).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := (hmem _).1 ((u⁻¹ : ((e x).1)ˣ) : (e x).1).2
  have ha' := (IsLocalRing.mem_maximalIdeal a).1 ha
  apply ha'
  have hab : a * b = 1 := IsFractionRing.injective _ C.field ?_
  · exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have h1 : (((⟨_, mem⟩ : (e x).1) * ((u⁻¹ : ((e x).1)ˣ) : (e x).1) : (e x).1) : C.field) = 1 := by
    rw [← hu, u.mul_inv]
    rfl
  rw [map_mul, map_one, hb]
  exact h1

end MvPolynomialPolynomialConstBallData

theorem rangeEqIdeal (G : DomIntegralIdentityFinFaceData) (hMLeP : NumberFieldSmoothCurveCondition_9) (naturalInProof_41 : SubalgebraDerivativeCondition) (hBallMembership : AbsoluteValueSubalgebraCondition)
    (errInProof_14 : SubalgebraValuationSubringCondition_3) (hconvInProof : SmoothCurvePointCondition_2) : NumberFieldSmoothCurveCondition_23 := by
  intro F _ _ C x j n m y χ h hx hm hχ
  have : PerfectField F := PerfectField.ofCharZero
  have logHeightInProof_9 : IsFunctionFieldImpl F C.field := (G.words' F C).1
  obtain ⟨-, e, heImpl⟩ := G.dimensionInProof_2 F C
  have he : ∀ x, (e x).1.toSubring = localRing x := fun x => (heImpl x).1
  have hPx := hconvInProof F C x j hx
  have htrImpl : ∀ t : C.field, (j t).order = 1 → Transcendental F t := by
    intro t ht halg
    obtain ⟨c, rfl⟩ := logHeightInProof_9.2 t halg
    rw [AlgHom.commutes] at ht
    apply (derivativeIdentity_14 ht 0).2.2.2
    rw [HahnSeries.algebraMap_apply']
    simp
  let P : Fin n → ValuationSubring C.field := fun i => (e (y i).valuationLtOne_4).1
  have hPc : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff j), j f = c.1 →
      (P i).valuation (f - algebraMap F C.field (χ i c)) < 1 := fun i =>
    ⟨(e (y i).valuationLtOne_4).2, fun f c hf => valuationLtOne_32 e he _ (hχ i f c hf)⟩
  have hplImpl := submoduleMembership_88 e he (fun i => (y i).valuationLtOne_4) m
  constructor
  · intro hC η θ hη hθ hfin
    obtain ⟨t, ht⟩ := hx.1
    obtain ⟨hw0, hw, hwc, hc⟩ := derivativeIdentity_14 (F := F) ht m
    have httImpl := htrImpl t ht
    have hFieldIdentity_4 := errInProof_14 F C.field logHeightInProof_9 j t m ⟨t, ht⟩ httImpl hm n χ P hPc
    have hFieldIdentity_11 := naturalInProof_41 F C.field logHeightInProof_9 j t m ⟨t, ht⟩ httImpl hm
    have hFieldIdentity_8 := hBallMembership F C.field logHeightInProof_9 j t m ⟨t, ht⟩ httImpl hm
    choose s hs1 hs2Impl using fun v => (hFieldIdentity_4 (η v)).1 (hη v).1
    choose s' hs1' hs2' using fun v => (hFieldIdentity_4 (θ v)).1 (hθ v).1
    have key : ∀ (g : C.field) (ζ : F⸨X⸩), ζ = j g * derivative F (j t) ^ m →
        (∀ k < 0, ζ.coeff k = 0) → ζ.coeff 0 ≠ 0 →
          0 ≤ (j g).order ∧ ζ.coeff 0 = (j g).coeff 0 * (j t).coeff 1 ^ m ∧ (j g).coeff 0 ≠ 0 := by
      intro g ζ hζ h1 h2
      subst hζ
      have hg := orderNonneg hw0 hw h1 h2
      have h3 := (coeffIdentity_54 hw0 hw hg).2
      rw [hwc] at h3
      refine ⟨hg, h3, fun h0 => h2 (by rw [h3, h0, zero_mul])⟩
    have existsCongr := fun v => key (s v) (η v) (hs1 v) (hη v).1.1 (hη v).2.1
    have hIcoMembership := fun v => key (s' v) (θ v) (hs1' v) (hθ v).1.1 (hθ v).2.1
    have hfin' : {v : FinitePlace F | v ((j (s' v)).coeff 0) ≠ 1}.Finite := by
      refine (finitePlaceIff_2 hc m _).1 ?_
      simpa only [(hIcoMembership _).2.1] using hfin
    have hle := hC t s (fun v => (j (s v)).coeff 0) s' (fun v => (j (s' v)).coeff 0)
      ((hPx.1 t).2 ht)
      (fun v => ⟨⟨(hplImpl _).2 (hs2Impl v), (hPx.2 _ _).2 ⟨(existsCongr v).1, rfl⟩, (existsCongr v).2.2⟩,
        fun σ hσ => by
          rw [hMLeP]
          exact (hFieldIdentity_11 σ (s v)).1 (by rw [← hs1 v]; exact (hη v).2.2 σ hσ)⟩)
      (fun v => ⟨⟨(hplImpl _).2 (hs2' v), (hPx.2 _ _).2 ⟨(hIcoMembership v).1, rfl⟩, (hIcoMembership v).2.2⟩,
        (hFieldIdentity_8 v.1 (s' v)).1 (by rw [← hs1' v]; exact (hθ v).2.2)⟩) hfin'
    simp only [(existsCongr _).2.1, (hIcoMembership _).2.1]
    rw [infinitePlaceIdentity hc m _ _ (fun v => (existsCongr v).2.2) (fun v => (hIcoMembership v).2.2) hfin']
    exact hle
  · intro hP t s a s' a' ht hs hs' hfin
    have ht1Impl := (hPx.1 t).1 ht
    obtain ⟨hw0, hw, hwc, hc⟩ := derivativeIdentity_14 (F := F) ht1Impl m
    have httImpl := htrImpl t ht1Impl
    have hFieldIdentity_4 := errInProof_14 F C.field logHeightInProof_9 j t m ⟨t, ht1Impl⟩ httImpl hm n χ P hPc
    have hFieldIdentity_11 := naturalInProof_41 F C.field logHeightInProof_9 j t m ⟨t, ht1Impl⟩ httImpl hm
    have hFieldIdentity_8 := hBallMembership F C.field logHeightInProof_9 j t m ⟨t, ht1Impl⟩ httImpl hm
    have key : ∀ (g : C.field) (b : F), VanishesAt x.valuationLtOne_4 (g - algebraMap F _ b) →
        (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
      intro g b hvImpl
      obtain ⟨h1, h2⟩ := (hPx.2 g b).1 hvImpl
      rw [(coeffIdentity_54 hw0 hw h1).2, hwc, h2]
    have hfin' : {v : FinitePlace F |
        v ((j (s' v) * derivative F (j t) ^ m).coeff 0) ≠ 1}.Finite := by
      simp only [key _ _ (hs' _).1.2.1]
      exact (finitePlaceIff_2 hc m a').2 hfin
    have hle := hP (fun v => j (s v) * derivative F (j t) ^ m)
      (fun v => j (s' v) * derivative F (j t) ^ m)
      (fun v => ⟨(hFieldIdentity_4 _).2 ⟨s v, rfl, (hplImpl _).1 (hs v).1.1⟩,
        by rw [key _ _ (hs v).1.2.1]; exact mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc),
        fun σ hσ => (hFieldIdentity_11 σ (s v)).2 (by rw [← hMLeP]; exact (hs v).2 σ hσ)⟩)
      (fun v => ⟨(hFieldIdentity_4 _).2 ⟨s' v, rfl, (hplImpl _).1 (hs' v).1.1⟩,
        by rw [key _ _ (hs' v).1.2.1]; exact mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc),
        (hFieldIdentity_8 v.1 (s' v)).2 (hs' v).2⟩) hfin'
    simp only [key _ _ (hs _).1.2.1, key _ _ (hs' _).1.2.1] at hle
    rwa [infinitePlaceIdentity hc m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle

end hahnSeries_2

theorem hahnSeries_2 : ArithmeticSmoothCurveCondition_29 := by
  intro G hMLeP _ naturalInProof_41 hBallMembership errInProof_14 hconvInProof
  exact hahnSeries_2.rangeEqIdeal G hMLeP naturalInProof_41 hBallMembership errInProof_14 hconvInProof

end Arithmetic.SmoothCurve
