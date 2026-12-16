import P.PointedCurveHeights.DiscFormComparison.BaseChange

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.DiscFormComparison.SubalgebraAbsoluteValueCondition.HfTopSmulFinsumTheory
open GenusImpl GenusImpl.NormalForms

private theorem coeffDistinct_6 {E : Type} [Field E] (y : E⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Set.mem_Iic]
  by_contra h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem orderEqLeadingCoeff_2 {E : Type} [Field E] {x : E⸨X⸩} {n : ℤ} (h : x.coeff n ≠ 0)
    (hl : ∀ m < n, x.coeff m = 0) : x.order = n := by
  have hx := HahnSeries.ne_zero_of_coeff_ne_zero h
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h) (not_lt.mp fun hlt => ?_)
  have h0 := hl _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h0
  exact hx (HahnSeries.leadingCoeff_eq_zero.mp h0)

private def gramEqDet {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • u l

private theorem supportGtCoeff_6 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • u l).Finite :=
  (coeffDistinct_6 y).subset fun l hl h => hl (by simp only [h, zero_smul])

private theorem addIdentity_7 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y y' : E⸨X⸩) :
    gramEqDet u (y + y') = gramEqDet u y + gramEqDet u y' := by
  unfold gramEqDet
  rw [← finsum_add_distrib (supportGtCoeff_6 u y) (supportGtCoeff_6 u y')]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_add, add_smul]

private theorem spanIdentityEq {E : Type} [Field E] (u : ℕ → E⸨X⸩) (c : E) (y : E⸨X⸩) :
    gramEqDet u (c • y) = c • gramEqDet u y := by
  unfold gramEqDet
  rw [smul_finsum' c (supportGtCoeff_6 u y)]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_smul]

private theorem combEqZero {E : Type} [Field E] (u : ℕ → E⸨X⸩) : gramEqDet u 0 = 0 := by
  simp [gramEqDet]

private theorem sumEqRange_11 {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) (hf : ∀ l, N ≤ l → f l = 0) :
    ∑ᶠ l, f l = ∑ l ∈ Finset.range N, f l :=
  finsum_eq_sum_of_support_subset f fun l hl => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (hf l (not_lt.mp h))

private theorem coeffEqZero_101 {E : Type} [Field E] (y : E⸨X⸩) (l : ℕ) (hl : (-y.order).toNat < l) :
    y.coeff (-(l : ℤ)) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private theorem coeffIdentity_339 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (hu : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0)
    (y : E⸨X⸩) (L : ℕ) (hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0) :
    (∀ n < -(L : ℤ), (gramEqDet u y).coeff n = 0) ∧
      (gramEqDet u y).coeff (-(L : ℤ)) = y.coeff (-(L : ℤ)) * (u L).coeff (-(L : ℤ)) := by
  have hsum : gramEqDet u y = ∑ l ∈ Finset.range (L + 1), y.coeff (-(l : ℤ)) • u l :=
    sumEqRange_11 _ _ fun l hl => by rw [hL l (by omega), zero_smul]
  rw [hsum]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [HahnSeries.coeff_smul, hu l n (by omega), smul_zero]
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single L]
    · rw [HahnSeries.coeff_smul, smul_eq_mul]
    · intro l hl hNeInProof
      rw [Finset.mem_range] at hl
      rw [HahnSeries.coeff_smul, hu l (-(L : ℤ)) (by omega), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h

private theorem algebraMapIdentity_163 {F E : Type} [Field F] [Field E] [Algebra F E] (x y : F⸨X⸩) :
    (x * y).map (algebraMap F E) = x.map (algebraMap F E) * y.map (algebraMap F E) :=
  HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)

theorem coeffConditionEqAdjoin (cells : TopIntSmulSubData) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (hA : OrderEncardCondition g A) (ι : A →ₐ[F] E⸨X⸩) (μ : Eˣ)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : E) ^ f.1.order * algebraMap F E f.1.leadingCoeff) :
    ∃ Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩, CoeffCondition_4 μ Φ ∧ (∀ a : A, Φ (a.1.map (algebraMap F E)) = ι a) ∧
      ∃ C : MvPolynomialPolynomialConstBallData E g, C.IsAdmissibleImpl ∧ C.ring = Algebra.adjoin E (Set.range ι) := by
  classical
  obtain ⟨C, hC, hExpEqOne, hCA⟩ := (cells.rootIff.extensionsInProof F g A).1 hA.1 hA.2
  have hbl := cells.rootIff.genusInProof F g C hC
  obtain ⟨isAdmissibleInProof_14, -, -, hmapmem, -⟩ := hbl.2.2.2.2.2.1 E (algebraMap F E)
  have hbl' := cells.rootIff.genusInProof E g (C.map (algebraMap F E)) isAdmissibleInProof_14
  have hfA : ∀ l, C.f l ∈ A := fun l => by rw [← hCA]; exact Algebra.subset_adjoin ⟨l, rfl⟩
  set ρ := algebraMap F E with hρ
  set b : ℕ → A := fun l => ⟨C.f l, hfA l⟩ with hb
  set u : ℕ → E⸨X⸩ := fun l => ι (b l) with hu
  have hCoeffIdentity_77 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C.f l).coeff n = 0 := fun l n hn => by
    have := hExpEqOne l (n + l) (by omega)
    simpa [MvPolynomialPolynomialConstBallData.c] using this
  have hf_top : ∀ l ∉ C.cardLeDistBound, (C.f l).coeff (-(l : ℤ)) = 1 := fun l hl => by
    simpa using hC.mvPolynomialEqCoeff l hl l hl
  have hOrderIdentity_7 : ∀ l ∉ C.cardLeDistBound, (C.f l).order = -(l : ℤ) := fun l hl =>
    orderEqLeadingCoeff_2 (by rw [hf_top l hl]; exact one_ne_zero) (hCoeffIdentity_77 l)
  have hHahnSeries_11 : ∀ l ∈ C.cardLeDistBound, u l = 0 := fun l hl => by
    have : b l = 0 := Subtype.ext (hC.zero l hl)
    simp only [hu, this, map_zero]
  have hOrderEqLeadingCoeff : ∀ l ∉ C.cardLeDistBound, (u l).order = -(l : ℤ) ∧ (u l).leadingCoeff = (μ : E) ^ (-(l : ℤ)) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hι (b l)
    rw [show ((b l : A) : F⸨X⸩) = C.f l from rfl] at h1 h2
    have hlead : (C.f l).leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, hOrderIdentity_7 l hl, hf_top l hl]
    refine ⟨h1.trans (hOrderIdentity_7 l hl), ?_⟩
    rw [h2, hOrderIdentity_7 l hl, hlead, map_one, mul_one]
  have hCoeffIdentity_67 : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0 := fun l n hn => by
    by_cases hl : l ∈ C.cardLeDistBound
    · rw [hHahnSeries_11 l hl, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hOrderEqLeadingCoeff l hl).1]; exact hn)
  have hCoeffEqPow_2 : ∀ l ∉ C.cardLeDistBound, (u l).coeff (-(l : ℤ)) = (μ : E) ^ (-(l : ℤ)) := fun l hl => by
    rw [← (hOrderEqLeadingCoeff l hl).2, HahnSeries.leadingCoeff_eq, (hOrderEqLeadingCoeff l hl).1]
  have halg : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (ρ c) := fun c => by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, hρ]
  have hHahnSeries_29 : ∀ a : A, gramEqDet u (a.1.map ρ) = ι a := by
    intro a
    set N := (-a.1.order).toNat + 1
    have hz : ∀ l, N ≤ l → a.1.coeff (-(l : ℤ)) = 0 := fun l hl => coeffEqZero_101 _ l (by omega)
    have hrep : a = ∑ l ∈ Finset.range N, a.1.coeff (-(l : ℤ)) • b l := by
      apply Subtype.ext
      have h := (hbl.1 a.1).1 (by rw [hCA]; exact a.2)
      rw [sumEqRange_11 _ N fun l hl => by rw [hz l hl, zero_smul]] at h
      refine h.trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
        Subalgebra.coe_mul, algebraMapIdentity_7]
      rfl
    conv_rhs => rw [hrep]
    rw [map_sum, gramEqDet, sumEqRange_11 _ N fun l hl => by simp [hz l hl]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
      map_mul, AlgHom.commutes, HahnSeries.map_coeff, algebraMapIdentity_7, halg]
  set C' := C.map ρ with hC'
  have hHahnSeries_6 : ∀ l, C'.f l = (C.f l).map ρ := fun l => rfl
  have hHahnSeries_22 : ∀ l, gramEqDet u (C'.f l) = u l := fun l => hHahnSeries_29 (b l)
  have hspanImpl : ∀ y ∈ C'.ring, y ∈ Submodule.span E (Set.range C'.f) := by
    intro y hy
    have h := (hbl'.1 y).1 hy
    rw [sumEqRange_11 _ ((-y.order).toNat + 1)
      fun l hl => by rw [coeffEqZero_101 y l (by omega), zero_smul]] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hMulIdentity_373 : ∀ l m, gramEqDet u (C'.f l * C'.f m) = gramEqDet u (C'.f l) * gramEqDet u (C'.f m) := by
    intro l m
    rw [hHahnSeries_22, hHahnSeries_22, hHahnSeries_6, hHahnSeries_6, ← algebraMapIdentity_163]
    exact (hHahnSeries_29 (b l * b m)).trans (map_mul ι (b l) (b m))
  have hSubmoduleMembership_10 : ∀ y ∈ Submodule.span E (Set.range C'.f), ∀ y' ∈ Submodule.span E (Set.range C'.f),
      gramEqDet u (y * y') = gramEqDet u y * gramEqDet u y' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨m, rfl⟩ := hx'
        exact hMulIdentity_373 l m
      | zero => rw [mul_zero, combEqZero, mul_zero]
      | add x' y' _ _ h1 h2 => rw [mul_add, addIdentity_7, addIdentity_7, h1, h2, mul_add]
      | smul c x' _ h =>
        rw [algebraMapIdentity_7, mul_left_comm, ← algebraMapIdentity_7, ← algebraMapIdentity_7, spanIdentityEq,
          spanIdentityEq, h, algebraMapIdentity_7, algebraMapIdentity_7, mul_left_comm]
    | zero => intro y' _; rw [zero_mul, combEqZero, zero_mul]
    | add x x' _ _ h1 h2 =>
      intro y' hy'
      rw [add_mul, addIdentity_7, addIdentity_7, h1 y' hy', h2 y' hy', add_mul]
    | smul c x _ h =>
      intro y' hy'
      rw [algebraMapIdentity_7, mul_assoc, ← algebraMapIdentity_7, ← algebraMapIdentity_7, spanIdentityEq, spanIdentityEq,
        h y' hy', algebraMapIdentity_7, algebraMapIdentity_7, mul_assoc]
  have hHahnSeriesIdentity_8 : (1 : F⸨X⸩).map ρ = 1 := by ext n; simp [HahnSeries.coeff_one]
  have hHahnSeries_15 : gramEqDet u 1 = 1 := by
    have h1 := hHahnSeries_29 1
    rw [OneMemClass.coe_one, hHahnSeriesIdentity_8, map_one] at h1
    exact h1
  let ι' : C'.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun y => gramEqDet u y.1
      map_one' := hHahnSeries_15
      map_mul' := fun y y' => hSubmoduleMembership_10 y.1 (hspanImpl y.1 y.2) y'.1 (hspanImpl y'.1 y'.2)
      map_zero' := combEqZero u
      map_add' := fun y y' => addIdentity_7 u y.1 y'.1
      commutes' := fun c => by
        show gramEqDet u (algebraMap E E⸨X⸩ c) = algebraMap E E⸨X⸩ c
        rw [← mul_one (algebraMap E E⸨X⸩ c), ← algebraMapIdentity_7, spanIdentityEq, hHahnSeries_15] }
  have hCoeffIdentity_71 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C'.f l).coeff n = 0 := fun l n hn => by
    rw [hHahnSeries_6, HahnSeries.map_coeff, hCoeffIdentity_77 l n hn, map_zero]
  have horder : ∀ y : C'.ring, (ι' y).order = y.1.order ∧
      (ι' y).leadingCoeff = (μ : E) ^ y.1.order * y.1.leadingCoeff := by
    rintro ⟨y, hy⟩
    show (gramEqDet u y).order = y.order ∧ (gramEqDet u y).leadingCoeff = (μ : E) ^ y.order * y.leadingCoeff
    by_cases hy0 : y = 0
    · subst hy0
      simp [combEqZero]
    have hrep : gramEqDet C'.f y = y := ((hbl'.1 y).1 hy).symm
    have hordImpl : y.order ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      apply hy0
      rw [← hrep, gramEqDet]
      refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
    set L := (-y.order).toNat with hLdef
    have hIcoMembership_2 : y.order = -(L : ℤ) := by omega
    have hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0 := fun l hl => coeffEqZero_101 y l hl
    have hyL : y.coeff (-(L : ℤ)) ≠ 0 := by
      rw [← hIcoMembership_2, ← HahnSeries.leadingCoeff_eq]
      exact mt HahnSeries.leadingCoeff_eq_zero.mp hy0
    have hMatrixBound : L ∉ C.cardLeDistBound := by
      intro hg
      obtain ⟨-, hyc⟩ := coeffIdentity_339 C'.f hCoeffIdentity_71 y L hL
      rw [hrep, hHahnSeries_6, hC.zero L hg, HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero, mul_zero] at hyc
      exact hyL hyc
    obtain ⟨hlowImpl, htop⟩ := coeffIdentity_339 u hCoeffIdentity_67 y L hL
    rw [hCoeffEqPow_2 L hMatrixBound] at htop
    have hNeInProof : (gramEqDet u y).coeff (-(L : ℤ)) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero hyL (zpow_ne_zero _ μ.ne_zero)
    have isOpenInProof_32 := orderEqLeadingCoeff_2 hNeInProof hlowImpl
    refine ⟨isOpenInProof_32.trans hIcoMembership_2.symm, ?_⟩
    rw [HahnSeries.leadingCoeff_eq, isOpenInProof_32, htop, HahnSeries.leadingCoeff_eq, hIcoMembership_2, mul_comm]
  obtain ⟨-, hiso2, hCellsGenus_2⟩ := cells.genusInProof_3 E g C' μ isAdmissibleInProof_14
  obtain ⟨Φ, hΦ, hValues_6⟩ := hCellsGenus_2 ι' horder
  have hAbsNormIdentity : ∀ a : A, Φ (a.1.map ρ) = ι a := by
    intro a
    have := hValues_6 ⟨a.1.map ρ, hmapmem a.1 (by rw [hCA]; exact a.2)⟩
    rw [← hHahnSeries_29 a]
    exact this.symm
  obtain ⟨C'', hCInProof_14, -, hiso⟩ := hiso2 Φ hΦ
  refine ⟨Φ, hΦ, hAbsNormIdentity, C'', hCInProof_14, ?_⟩
  rw [← hiso.2]
  apply le_antisymm
  · show (Algebra.adjoin E (Set.range C'.f)).map (Φ : E⸨X⸩ →ₐ[E] E⸨X⸩) ≤ _
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨b l, (hAbsNormIdentity (b l)).symm⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨a.1.map ρ, hmapmem a.1 (by rw [hCA]; exact a.2), hAbsNormIdentity a⟩

end Arithmetic.MilnorWood.DiscFormComparison.SubalgebraAbsoluteValueCondition.HfTopSmulFinsumTheory
