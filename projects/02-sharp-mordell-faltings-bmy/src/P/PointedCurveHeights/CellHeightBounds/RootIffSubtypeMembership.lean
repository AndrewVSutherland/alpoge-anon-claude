import P.PointedCurveHeights.CellHeightBounds.MaximalCells

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds

open NormalForms

section Series

variable {R S : Type} [CommRing R] [CommRing S]

private def toFunMapOne (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) (HahnSeries.map_mul (f : R →ₙ+* S) (x := x) (y := y))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma arithmeticGenusEq_5 (f : R →+* S) (x : R⸨X⸩) : toFunMapOne f x = x.map f := rfl

private lemma hahnSeriesCoeffSmulEq (f : R →+* S) (c : R) (x : R⸨X⸩) : (c • x).map f = f c • x.map f := by
  ext n
  simp [HahnSeries.coeff_smul]

private lemma injectiveGt_30 (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (fun x : R⸨X⸩ => x.map f) := by
  intro x y h
  ext n
  apply hf
  simpa using congrArg (fun z : S⸨X⸩ => z.coeff n) h

private lemma algebraMapEqHahnSeries_3 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma algebraMapIdentity_419 (f : R →+* S) (c : R) :
    (algebraMap R R⸨X⸩ c).map f = algebraMap S S⸨X⸩ (f c) := by
  rw [algebraMapEqHahnSeries_3, algebraMapEqHahnSeries_3, HahnSeries.map_C]

private lemma coeffEqRange_11 (hS : NormedAddCommGroupInnerProduct_4) {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) {y : R⸨X⸩}
    (hy : y ∈ C.ring) : ∃ N : ℕ, (∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) ∧
      y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  have hN : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 := by
    refine ⟨(-y.order).toNat + 1, fun l hl => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
    omega
  obtain ⟨N, hN⟩ := hN
  refine ⟨N, hN, ?_⟩
  conv_lhs => rw [((hS.genusInProof R g C hC).1 y).1 hy]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff _ • C.f l = 0; rw [hN l (not_lt.mp h), zero_smul])

end Series

variable {L : Type} [Field L] {O : ValuationSubring L} {g : ℕ}

private lemma mvPolynomialDistinct_5 (hS : NormedAddCommGroupInnerProduct_4) (D : MvPolynomialPolynomialConstBallData O g) (hD : D.IsAdmissibleImpl) {y : L⸨X⸩}
    (hy : y ∈ (D.map O.subtype).ring) (hy0 : y ≠ 0) :
    ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y = a • y₀.map O.subtype ∧
      ∃ n, y.coeff n = a := by
  have hV := ((hS.genusInProof O g D hD).2.2.2.2.2.1 L O.subtype).1
  obtain ⟨N, hN, hsum⟩ := coeffEqRange_11 hS (D.map O.subtype) hV hy
  have hNeInProof : (Finset.range N).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact hy0 hsum
  obtain ⟨l₀, -, hmax⟩ :=
    Finset.exists_max_image (Finset.range N) (fun l => O.valuation (y.coeff (-(l : ℤ)))) hNeInProof
  have hle : ∀ l : ℕ, O.valuation (y.coeff (-(l : ℤ))) ≤ O.valuation (y.coeff (-(l₀ : ℤ))) := by
    intro l
    by_cases hl : l ∈ Finset.range N
    · exact hmax l hl
    · rw [hN l (by simpa using hl), map_zero]
      exact zero_le
  have ha0 : y.coeff (-(l₀ : ℤ)) ≠ 0 := by
    intro ha
    apply hy0
    rw [hsum]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := hle l
    rw [ha, map_zero, le_zero_iff, Valuation.zero_iff] at h
    rw [h, zero_smul]
  have hb : ∀ l : ℕ, y.coeff (-(l : ℤ)) / y.coeff (-(l₀ : ℤ)) ∈ O := by
    intro l
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hle l) zero_le
  set a := y.coeff (-(l₀ : ℤ)) with ha
  set Y : O⸨X⸩ := ∑ l ∈ Finset.range N, (⟨y.coeff (-(l : ℤ)) / a, hb l⟩ : O) • D.f l with hY
  have hmapeq : Y.map O.subtype = a⁻¹ • y := by
    rw [← arithmeticGenusEq_5, hY, map_sum]
    conv_rhs => arg 2; rw [hsum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [arithmeticGenusEq_5, hahnSeriesCoeffSmulEq, smul_smul]
    show ((y.coeff (-(l : ℤ)) / a) • (D.f l).map O.subtype) = _
    rw [div_eq_inv_mul]
    rfl
  refine ⟨a, Y, ?_, ?_, ?_, ⟨_, rfl⟩⟩
  · refine Subalgebra.sum_mem _ fun l _ => ?_
    have hf : D.f l ∈ D.ring := Algebra.subset_adjoin (Set.mem_range_self l)
    rw [← HahnSeries.C_mul_eq_smul]
    convert D.ring.mul_mem (D.ring.algebraMap_mem (⟨y.coeff (-(l : ℤ)) / a, hb l⟩ : O)) hf using 2
    simp [HahnSeries.algebraMap_apply']
  · intro h0
    have h1 := congrArg (fun z : L⸨X⸩ => z.coeff (-(l₀ : ℤ))) hmapeq
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul, smul_eq_mul] at h1
    rw [← ha, inv_mul_cancel₀ ha0] at h1
    have h3 : Y.coeff (-(l₀ : ℤ)) = 1 := Subtype.ext h1
    have h2 := congrArg (fun z : (ResidueField O)⸨X⸩ => z.coeff (-(l₀ : ℤ))) h0
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_zero, h3, map_one] at h2
    exact one_ne_zero h2
  · rw [hmapeq, smul_smul, mul_inv_cancel₀ ha0, one_smul]

private lemma subtypeMembership_2 (hS : NormedAddCommGroupInnerProduct_4) (D : MvPolynomialPolynomialConstBallData O g) (hD : D.IsAdmissibleImpl) :
    ∀ y ∈ D.ring, y.map O.subtype ∈ (D.map O.subtype).ring :=
  ((hS.genusInProof O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1


section Valuation

variable (D : MvPolynomialPolynomialConstBallData O g) (K : Type) [Field K] [Algebra (D.map O.subtype).ring K]
  (hmapImpl : ∀ y ∈ D.ring, y.map O.subtype ∈ (D.map O.subtype).ring)

private def mvPolynomialFractionRing_3 : D.ring →+* K :=
  (algebraMap (D.map O.subtype).ring K).comp
    (((toFunMapOne O.subtype).comp (D.ring.val : D.ring →+* O⸨X⸩)).codRestrict (D.map O.subtype).ring
      fun y => hmapImpl y.1 y.2)

private def reduce : D.ring →+* (ResidueField O)⸨X⸩ :=
  (toFunMapOne (residue O)).comp (D.ring.val : D.ring →+* O⸨X⸩)

private def algebraMapSubtype_3 : L →+* K :=
  (algebraMap (D.map O.subtype).ring K).comp (algebraMap L (D.map O.subtype).ring)

private lemma reduceEqHahnSeries (c : O) :
    reduce D (algebraMap O D.ring c) = HahnSeries.C (residue O c) := by
  show (algebraMap O O⸨X⸩ c).map (residue O) = _
  rw [algebraMapEqHahnSeries_3, HahnSeries.map_C]

private lemma algebraMapEqMul_13 (t : (D.map O.subtype).ring) (a : L) (y₀ : D.ring)
    (h : t.1 = a • y₀.1.map O.subtype) :
    algebraMap (D.map O.subtype).ring K t = algebraMapSubtype_3 D K a * mvPolynomialFractionRing_3 D K hmapImpl y₀ := by
  have ht : t = algebraMap L (D.map O.subtype).ring a * ⟨y₀.1.map O.subtype, hmapImpl _ y₀.2⟩ := by
    apply Subtype.ext
    rw [h, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMapEqHahnSeries_3, HahnSeries.C_mul_eq_smul]
  rw [ht, map_mul]
  rfl

private lemma algebraMapIdentity_496 (c : O) :
    mvPolynomialFractionRing_3 D K hmapImpl (algebraMap O D.ring c) = algebraMapSubtype_3 D K (c : L) := by
  show algebraMap _ K (⟨(algebraMap O O⸨X⸩ c).map O.subtype, hmapImpl _ (algebraMap O D.ring c).2⟩ :
      (D.map O.subtype).ring) =
    algebraMap _ K (algebraMap L (D.map O.subtype).ring (c : L))
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap]
  exact algebraMapIdentity_419 O.subtype c

variable [IsFractionRing (D.map O.subtype).ring K]

private lemma injectiveInProof_111 : Function.Injective (mvPolynomialFractionRing_3 D K hmapImpl) := by
  intro x y h
  have h1 := IsFractionRing.injective (D.map O.subtype).ring K h
  have h2 : x.1.map O.subtype = y.1.map O.subtype := congrArg Subtype.val h1
  exact Subtype.ext (injectiveGt_30 O.subtype (fun a b hab => Subtype.ext hab) h2)

private lemma aevalIdentity_214 {x : K} {u s u' s' : D.ring} (hs : reduce D s ≠ 0)
    (hs' : reduce D s' ≠ 0) (h : x * mvPolynomialFractionRing_3 D K hmapImpl s = mvPolynomialFractionRing_3 D K hmapImpl u)
    (h' : x * mvPolynomialFractionRing_3 D K hmapImpl s' = mvPolynomialFractionRing_3 D K hmapImpl u') :
    reduce D u / reduce D s = reduce D u' / reduce D s' := by
  have key : mvPolynomialFractionRing_3 D K hmapImpl (u * s') = mvPolynomialFractionRing_3 D K hmapImpl (u' * s) := by
    rw [map_mul, map_mul, ← h, ← h']
    ring
  have := congrArg (reduce D) (injectiveInProof_111 D K hmapImpl key)
  rw [map_mul, map_mul] at this
  rw [div_eq_div_iff hs hs']
  exact this

private def valuationSubringInProof_51 (hS : NormedAddCommGroupInnerProduct_4) (hD : D.IsAdmissibleImpl) : ValuationSubring K where
  carrier := {x | ∃ u s : D.ring, reduce D s ≠ 0 ∧ x * mvPolynomialFractionRing_3 D K hmapImpl s = mvPolynomialFractionRing_3 D K hmapImpl u}
  mul_mem' := by
    rintro x y ⟨u, s, hs, h⟩ ⟨u', s', hs', h'⟩
    refine ⟨u * u', s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [one_mul]⟩
  add_mem' := by
    rintro x y ⟨u, s, hs, h⟩ ⟨u', s', hs', h'⟩
    refine ⟨u * s' + u' * s, s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero_mul, map_zero]⟩
  neg_mem' := by
    rintro x ⟨u, s, hs, h⟩
    exact ⟨-u, s, hs, by rw [map_neg, ← h, neg_mul]⟩
  mem_or_inv_mem' := by
    intro x
    obtain ⟨⟨y, z, hz⟩, hxz⟩ := IsLocalization.surj (nonZeroDivisors (D.map O.subtype).ring) x
    simp only at hxz
    have hz0Impl : (z : L⸨X⸩) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hz (Subtype.ext h0)
    have hZImpl : algebraMap _ K z ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz
    by_cases hy0 : (y : L⸨X⸩) = 0
    · left
      have hx : x = 0 := by
        have : y = 0 := Subtype.ext hy0
        rw [this, map_zero] at hxz
        exact (mul_eq_zero.1 hxz).resolve_right hZImpl
      rw [hx]
      exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero_mul, map_zero]⟩
    obtain ⟨a, y₀, hy₀, hryImpl, hya, -⟩ := mvPolynomialDistinct_5 hS D hD y.2 hy0
    obtain ⟨b, z₀, hz₀, hDistLeE, hzb, -⟩ := mvPolynomialDistinct_5 hS D hD z.2 hz0Impl
    rw [algebraMapEqMul_13 D K hmapImpl y a ⟨y₀, hy₀⟩ hya,
      algebraMapEqMul_13 D K hmapImpl z b ⟨z₀, hz₀⟩ hzb] at hxz
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [hya, zero_smul])
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      exact hz0Impl (by rw [hzb, zero_smul])
    rcases O.mem_or_inv_mem (a / b) with hc | hc
    · left
      refine ⟨algebraMap O D.ring ⟨a / b, hc⟩ * ⟨y₀, hy₀⟩, ⟨z₀, hz₀⟩, hDistLeE, ?_⟩
      rw [map_mul, algebraMapIdentity_496]
      apply mul_left_cancel₀ ((map_ne_zero (algebraMapSubtype_3 D K)).2 hb0Impl)
      have e : b * (a / b) = a := by field_simp
      calc algebraMapSubtype_3 D K b * (x * mvPolynomialFractionRing_3 D K hmapImpl ⟨z₀, hz₀⟩)
          = x * (algebraMapSubtype_3 D K b * mvPolynomialFractionRing_3 D K hmapImpl ⟨z₀, hz₀⟩) := by ring
        _ = algebraMapSubtype_3 D K a * mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩ := hxz
        _ = algebraMapSubtype_3 D K b * (algebraMapSubtype_3 D K (a / b) * mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩) := by
          rw [← mul_assoc, ← map_mul, e]
    · right
      have hJImpl : mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩ ≠ 0 := by
        intro h0
        rw [← map_zero (mvPolynomialFractionRing_3 D K hmapImpl)] at h0
        have := injectiveInProof_111 D K hmapImpl h0
        exact hryImpl (by rw [← map_zero (reduce D), ← this]; rfl)
      have hx : x ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hxz
        exact mul_ne_zero ((map_ne_zero (algebraMapSubtype_3 D K)).2 ha0) hJImpl hxz.symm
      refine ⟨algebraMap O D.ring ⟨(a / b)⁻¹, hc⟩ * ⟨z₀, hz₀⟩, ⟨y₀, hy₀⟩, hryImpl, ?_⟩
      rw [map_mul, algebraMapIdentity_496]
      apply mul_left_cancel₀ ((map_ne_zero (algebraMapSubtype_3 D K)).2 ha0)
      have e : a * (a / b)⁻¹ = b := by field_simp
      calc algebraMapSubtype_3 D K a * (x⁻¹ * mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩)
          = x⁻¹ * (algebraMapSubtype_3 D K a * mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩) := by ring
        _ = x⁻¹ * (x * (algebraMapSubtype_3 D K b * mvPolynomialFractionRing_3 D K hmapImpl ⟨z₀, hz₀⟩)) := by rw [hxz]
        _ = algebraMapSubtype_3 D K b * mvPolynomialFractionRing_3 D K hmapImpl ⟨z₀, hz₀⟩ := by
          rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
        _ = algebraMapSubtype_3 D K a * (algebraMapSubtype_3 D K ((a / b)⁻¹) * mvPolynomialFractionRing_3 D K hmapImpl ⟨z₀, hz₀⟩) := by
          rw [← mul_assoc, ← map_mul, e]

variable (hS : NormedAddCommGroupInnerProduct_4) (hD : D.IsAdmissibleImpl)

private lemma valuationSubringIffReduce {x : K} : x ∈ valuationSubringInProof_51 D K hmapImpl hS hD ↔
    ∃ u s : D.ring, reduce D s ≠ 0 ∧ x * mvPolynomialFractionRing_3 D K hmapImpl s = mvPolynomialFractionRing_3 D K hmapImpl u := Iff.rfl

private def residueFieldInProof_3 (x : valuationSubringInProof_51 D K hmapImpl hS hD) : (ResidueField O)⸨X⸩ :=
  reduce D (Classical.choose ((valuationSubringIffReduce D K hmapImpl hS hD).1 x.2)) /
    reduce D (Classical.choose (Classical.choose_spec ((valuationSubringIffReduce D K hmapImpl hS hD).1 x.2)))

private lemma residueFieldEqReduce (x : valuationSubringInProof_51 D K hmapImpl hS hD) {u s : D.ring} (hs : reduce D s ≠ 0)
    (h : (x : K) * mvPolynomialFractionRing_3 D K hmapImpl s = mvPolynomialFractionRing_3 D K hmapImpl u) :
    residueFieldInProof_3 D K hmapImpl hS hD x = reduce D u / reduce D s := by
  obtain ⟨hs₀, h₀⟩ := Classical.choose_spec (Classical.choose_spec ((valuationSubringIffReduce D K hmapImpl hS hD).1 x.2))
  exact aevalIdentity_214 D K hmapImpl hs₀ hs h₀ h

private def valuationSubringResidueField : valuationSubringInProof_51 D K hmapImpl hS hD →+* (ResidueField O)⸨X⸩ where
  toFun := residueFieldInProof_3 D K hmapImpl hS hD
  map_one' := by
    have h1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [residueFieldEqReduce D K hmapImpl hS hD 1 h1 (by rw [map_one, mul_one]; rfl), div_self h1]
  map_mul' x y := by
    obtain ⟨u, s, hs, h⟩ := (valuationSubringIffReduce D K hmapImpl hS hD).1 x.2
    obtain ⟨u', s', hs', h'⟩ := (valuationSubringIffReduce D K hmapImpl hS hD).1 y.2
    have hss : reduce D (s * s') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs hs'
    rw [residueFieldEqReduce D K hmapImpl hS hD (x * y) hss (u := u * u') (by
        show (x : K) * y * _ = _
        rw [map_mul, map_mul, ← h, ← h']
        ring),
      residueFieldEqReduce D K hmapImpl hS hD x hs h, residueFieldEqReduce D K hmapImpl hS hD y hs' h', map_mul, map_mul,
      div_mul_div_comm]
  map_zero' := by
    have h1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [residueFieldEqReduce D K hmapImpl hS hD 0 h1 (u := 0) (by
        show (0 : K) * _ = _
        rw [zero_mul, map_zero]), map_zero, zero_div]
  map_add' x y := by
    obtain ⟨u, s, hs, h⟩ := (valuationSubringIffReduce D K hmapImpl hS hD).1 x.2
    obtain ⟨u', s', hs', h'⟩ := (valuationSubringIffReduce D K hmapImpl hS hD).1 y.2
    have hss : reduce D (s * s') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs hs'
    rw [residueFieldEqReduce D K hmapImpl hS hD (x + y) hss (u := u * s' + u' * s) (by
        show ((x : K) + y) * _ = _
        rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
        ring),
      residueFieldEqReduce D K hmapImpl hS hD x hs h, residueFieldEqReduce D K hmapImpl hS hD y hs' h',
      div_add_div _ _ hs hs', map_add, map_mul, map_mul, map_mul]
    ring

private lemma reduceIdentity_13 (x : valuationSubringInProof_51 D K hmapImpl hS hD) {u s : D.ring} (hs : reduce D s ≠ 0)
    (h : (x : K) * mvPolynomialFractionRing_3 D K hmapImpl s = mvPolynomialFractionRing_3 D K hmapImpl u) :
    valuationSubringResidueField D K hmapImpl hS hD x = reduce D u / reduce D s :=
  residueFieldEqReduce D K hmapImpl hS hD x hs h

end Valuation

theorem rootIffSubtypeMembership : ValuationCondition_35 := by
  intro hC L K _ _ O g D _ _ hD
  have hS := hC.rootIff
  have hmapImpl := subtypeMembership_2 hS D hD
  have hr1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  refine ⟨valuationSubringInProof_51 D K hmapImpl hS hD, valuationSubringResidueField D K hmapImpl hS hD, ?_, fun y => ⟨?_, ?_, ?_⟩⟩
  · intro h
    rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    obtain ⟨u, s, hs, hus⟩ := h.2
    rw [reduceIdentity_13 D K hmapImpl hS hD h hs hus, div_eq_zero_iff, or_iff_left hs]
    constructor
    · intro hu hunit
      obtain ⟨h', hh'⟩ := hunit.exists_right_inv
      obtain ⟨u', s', hs', hHmonoIdentity_2⟩ := h'.2
      have e1 : (h : K) * (h' : K) = 1 := congrArg Subtype.val hh'
      have key : mvPolynomialFractionRing_3 D K hmapImpl (u * u') = mvPolynomialFractionRing_3 D K hmapImpl (s * s') := by
        rw [map_mul, map_mul, ← hus, ← hHmonoIdentity_2]
        calc (h : K) * mvPolynomialFractionRing_3 D K hmapImpl s * ((h' : K) * mvPolynomialFractionRing_3 D K hmapImpl s')
            = ((h : K) * (h' : K)) * (mvPolynomialFractionRing_3 D K hmapImpl s * mvPolynomialFractionRing_3 D K hmapImpl s') := by ring
          _ = _ := by rw [e1, one_mul]
      have := congrArg (reduce D) (injectiveInProof_111 D K hmapImpl key)
      rw [map_mul, map_mul, hu, zero_mul] at this
      exact mul_ne_zero hs hs' this.symm
    · intro hnot
      by_contra hu
      apply hnot
      have hx : (h : K) ≠ 0 := by
        intro h0
        rw [h0, zero_mul, ← map_zero (mvPolynomialFractionRing_3 D K hmapImpl)] at hus
        exact hu (by rw [injectiveInProof_111 D K hmapImpl hus.symm, map_zero])
      have hmem : (h : K)⁻¹ ∈ valuationSubringInProof_51 D K hmapImpl hS hD :=
        ⟨s, u, hu, by rw [← hus, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]⟩
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩
  · constructor
    · rintro ⟨u, s, hs, hus⟩
      by_cases hy0 : y.1 = 0
      · intro n
        rw [hy0, HahnSeries.coeff_zero]
        exact zero_mem O
      obtain ⟨a, y₀, hy₀, hr, hya, -⟩ := mvPolynomialDistinct_5 hS D hD y.2 hy0
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hy0 (by rw [hya, zero_smul])
      by_cases ha : a ∈ O
      · intro n
        rw [hya, HahnSeries.coeff_smul, smul_eq_mul]
        exact mul_mem ha (by simp)
      exfalso
      have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left ha
      have hres : residue O ⟨a⁻¹, hinv⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hunit
        obtain ⟨w, hw⟩ := hunit.exists_right_inv
        have hw' : a⁻¹ * (w : L) = 1 := congrArg Subtype.val hw
        exact ha ((inv_mul_eq_one₀ ha0).1 hw' ▸ w.2)
      have e1 := algebraMapEqMul_13 D K hmapImpl y a ⟨y₀, hy₀⟩ hya
      rw [e1] at hus
      have key : mvPolynomialFractionRing_3 D K hmapImpl (⟨y₀, hy₀⟩ * s) = mvPolynomialFractionRing_3 D K hmapImpl (algebraMap O D.ring ⟨a⁻¹, hinv⟩ * u) := by
        rw [map_mul, map_mul, algebraMapIdentity_496, ← hus]
        have : algebraMapSubtype_3 D K (a⁻¹) * algebraMapSubtype_3 D K a = 1 := by
          rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
        calc mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩ * mvPolynomialFractionRing_3 D K hmapImpl s
            = (algebraMapSubtype_3 D K (a⁻¹) * algebraMapSubtype_3 D K a) * (mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩ * mvPolynomialFractionRing_3 D K hmapImpl s) := by
              rw [this, one_mul]
          _ = _ := by ring
      have := congrArg (reduce D) (injectiveInProof_111 D K hmapImpl key)
      rw [map_mul, map_mul, reduceEqHahnSeries, hres, map_zero, zero_mul] at this
      exact mul_ne_zero hr hs this
    · intro hW
      by_cases hy0 : y.1 = 0
      · have : y = 0 := Subtype.ext hy0
        rw [this, map_zero]
        exact zero_mem _
      obtain ⟨a, y₀, hy₀, -, hya, n, hn⟩ := mvPolynomialDistinct_5 hS D hD y.2 hy0
      have ha : a ∈ O := hn ▸ hW n
      refine ⟨algebraMap O D.ring ⟨a, ha⟩ * ⟨y₀, hy₀⟩, 1, hr1, ?_⟩
      rw [map_one, mul_one, map_mul, algebraMapIdentity_496, algebraMapEqMul_13 D K hmapImpl y a ⟨y₀, hy₀⟩ hya]
  · intro y₀ hy₀ subringIdentity_57
    have hm : mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩ * mvPolynomialFractionRing_3 D K hmapImpl 1 = mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩ := by
      rw [map_one, mul_one]
    refine ⟨⟨mvPolynomialFractionRing_3 D K hmapImpl ⟨y₀, hy₀⟩, (valuationSubringIffReduce D K hmapImpl hS hD).2 ⟨_, 1, hr1, hm⟩⟩, ?_, ?_⟩
    · show algebraMap _ K _ = _
      congr 1
      exact Subtype.ext subringIdentity_57
    · rw [reduceIdentity_13 D K hmapImpl hS hD _ hr1 hm, map_one, div_one]
      rfl
  · intro hy
    obtain ⟨a, y₀, h1, h2, h3, -⟩ := mvPolynomialDistinct_5 hS D hD y.2 (fun h => hy (Subtype.ext h))
    exact ⟨a, y₀, h1, h2, h3⟩

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
