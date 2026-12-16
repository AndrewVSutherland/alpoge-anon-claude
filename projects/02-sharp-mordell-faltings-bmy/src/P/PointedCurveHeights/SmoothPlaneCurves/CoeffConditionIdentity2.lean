import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.SupportSmulSubsetLeftSmulFinsumTheory
open GenusImpl GenusImpl.NormalForms Function

variable {K : Type} [Field K]

private lemma supportGtCoeff_4 (y : K⸨X⸩) : (support fun k : ℕ => y.coeff (-(k : ℤ))).Finite := by
  refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset ?_
  intro k hk
  have h := HahnSeries.order_le_of_coeff_ne_zero hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

private lemma orderEqLeadingCoeff_6 {y : K⸨X⸩} {m : ℤ} {a : K} (ha : a ≠ 0) (h1 : y.coeff m = a)
    (h2 : ∀ n < m, y.coeff n = 0) : y.order = m ∧ y.leadingCoeff = a := by
  have hm : y.coeff m ≠ 0 := h1 ▸ ha
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  have hle := HahnSeries.order_le_of_coeff_ne_zero hm
  have hgeImpl : m ≤ y.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (lt_of_not_ge hlt))
  have hordImpl : y.order = m := le_antisymm hle hgeImpl
  exact ⟨hordImpl, by rw [HahnSeries.leadingCoeff_eq, hordImpl, h1]⟩

private lemma supportGtCoeff_3 (y : K⸨X⸩) (u : ℕ → K⸨X⸩) :
    (support fun k : ℕ => y.coeff (-(k : ℤ)) • u k).Finite :=
  (supportGtCoeff_4 y).subset (support_smul_subset_left (fun k : ℕ => y.coeff (-(k : ℤ))) u)

private def powerSeriesExpand (u : ℕ → K⸨X⸩) : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun y := ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k
  map_add' y z := by
    simp only [HahnSeries.coeff_add, add_smul]
    exact finsum_add_distrib (supportGtCoeff_3 y u) (supportGtCoeff_3 z u)
  map_smul' c y := by
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (supportGtCoeff_3 y u)).symm

private lemma mulEqFrame (u : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    powerSeriesExpand u y = ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k := rfl

private lemma sumIdentity_775 {a : ℕ → K} {S : Finset ℕ} (hS : support a ⊆ S) (w : ℕ → K⸨X⸩) :
    ∑ᶠ k, a k • w k = ∑ k ∈ S, a k • w k :=
  finsum_eq_sum_of_support_subset _ ((support_smul_subset_left a w).trans hS)

private lemma sumIdentity_754 {u w : ℕ → K⸨X⸩} (hmul : ∀ l m, powerSeriesExpand u (w l * w m) = u l * u m)
    {a b : ℕ → K} {S T : Finset ℕ} (ha : support a ⊆ S) (hb : support b ⊆ T) :
    powerSeriesExpand u ((∑ᶠ l, a l • w l) * ∑ᶠ m, b m • w m) = (∑ᶠ l, a l • u l) * ∑ᶠ m, b m • u m := by
  rw [sumIdentity_775 ha, sumIdentity_775 hb, sumIdentity_775 ha, sumIdentity_775 hb,
    Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ (c d : K) (p q : K⸨X⸩), c • p * (d • q) = (c * d) • (p * q) := fun c d p q => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  rw [e, e, map_smul, hmul]

private lemma orderEqMax {a : ℕ → K} {w : ℕ → K⸨X⸩} {ν : K} (hν : ν ≠ 0) {S cardLeDistBound : Finset ℕ} {m : ℕ}
    (hm : a m ≠ 0) (hmSImpl : m ∈ S) (hmgImpl : m ∉ cardLeDistBound) (hmax : ∀ k ∈ S, a k ≠ 0 → k ∉ cardLeDistBound → k ≤ m)
    (hw0 : ∀ k ∈ cardLeDistBound, w k = 0)
    (hw : ∀ k ∉ cardLeDistBound, (w k).coeff (-(k : ℤ)) = ν ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (w k).coeff n = 0) :
    (∑ k ∈ S, a k • w k).order = -(m : ℤ) ∧
      (∑ k ∈ S, a k • w k).leadingCoeff = ν ^ (-(m : ℤ)) * a m := by
  refine orderEqLeadingCoeff_6 (mul_ne_zero (zpow_ne_zero _ hν) hm) ?_ ?_
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (hw m hmgImpl).1, smul_eq_mul, mul_comm]
    · intro k hk injRingHom
      by_cases hak : a k = 0
      · simp [hak]
      by_cases hKLeG : k ∈ cardLeDistBound
      · simp [hw0 k hKLeG]
      have hlt : k < m := lt_of_le_of_ne (hmax k hk hak hKLeG) injRingHom
      rw [HahnSeries.coeff_smul, (hw k hKLeG).2 _ (by omega), smul_zero]
    · exact fun h => absurd hmSImpl h
  · intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hak : a k = 0
    · simp [hak]
    by_cases hKLeG : k ∈ cardLeDistBound
    · simp [hw0 k hKLeG]
    have hle := hmax k hk hak hKLeG
    rw [HahnSeries.coeff_smul, (hw k hKLeG).2 _ (by omega), smul_zero]

theorem coeffConditionIdentity_2 (cells : TopIntSmulSubData) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (C : MvPolynomialPolynomialConstBallData F g) (hC : C.IsAdmissibleImpl) (hCe : C.ValuationSubringMvPolynomial) (hA : C.ring = A)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (hι : IsDisc g v ι μ) :
    ∃ (μ' : Eˣ) (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), (μ' : E) = μ ∧ CoeffCondition_4 μ' Φ ∧
      ∀ f : A, ι f = Φ (f.1.map (algebraMap F E)) := by
  subst hA
  obtain ⟨hμ, hordImpl, -⟩ := hι
  have hmem : ∀ k, C.f k ∈ C.ring := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  set u : ℕ → E⸨X⸩ := fun k => ι ⟨C.f k, hmem k⟩ with hu
  have basis := cells.rootIff.genusInProof
  obtain ⟨hBasisAlgebraMap, -, -, hBasisAlgebraMap_2, -⟩ := (basis F g C hC).2.2.2.2.2.1 E (algebraMap F E)
  set etaleCoordinates := C.map (algebraMap F E) with hCE
  have hsmulImpl : ∀ (c : F) (a : C.ring), ι (c • a) = algebraMap F E c • ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have hexpImpl : ∀ y (hy : y ∈ C.ring), powerSeriesExpand u (y.map (algebraMap F E)) = ι ⟨y, hy⟩ := fun y hy => by
    have hb := ((basis F g C hC).1 y).1 hy
    have hS := supportGtCoeff_4 y
    have hy' : (⟨y, hy⟩ : C.ring) = ∑ k ∈ hS.toFinset, y.coeff (-(k : ℤ)) • ⟨C.f k, hmem k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul]
      conv_lhs => rw [hb]
      rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (fun k hk => by
        simp only [Set.Finite.coe_toFinset, mem_support] at hk ⊢
        intro h0
        exact hk (by rw [h0, zero_smul]))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    rw [mulEqFrame, hy', map_sum, sumIdentity_775 (S := hS.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsmulImpl]
      rfl
    · intro k hk
      simp only [mem_support, HahnSeries.map_coeff, ne_eq, map_eq_zero] at hk
      simpa using hk
  have hMatrix_4 : ∀ p q : F⸨X⸩,
      (p * q).map (algebraMap F E) = p.map (algebraMap F E) * q.map (algebraMap F E) :=
    fun p q => HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  have hHahnSeriesIdentity_8 : (1 : F⸨X⸩).map (algebraMap F E) = 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  have hgen : ∀ l m, powerSeriesExpand u (etaleCoordinates.f l * etaleCoordinates.f m) = u l * u m := fun l m => by
    rw [hCE]
    change powerSeriesExpand u ((C.f l).map _ * (C.f m).map _) = _
    rw [← hMatrix_4, hexpImpl _ (C.ring.mul_mem (hmem l) (hmem m)), ← map_mul]
    rfl
  have honeImpl : powerSeriesExpand u 1 = 1 := by
    conv_lhs => rw [← hHahnSeriesIdentity_8]
    rw [hexpImpl _ C.ring.one_mem]
    exact map_one ι
  have hmul : ∀ x y : etaleCoordinates.ring, powerSeriesExpand u (x.1 * y.1) = powerSeriesExpand u x.1 * powerSeriesExpand u y.1 := by
    intro x y
    have hx := ((basis E g etaleCoordinates hBasisAlgebraMap).1 x.1).1 x.2
    have hy := ((basis E g etaleCoordinates hBasisAlgebraMap).1 y.1).1 y.2
    conv_lhs => rw [hx, hy]
    exact sumIdentity_754 hgen (by rw [Set.Finite.coe_toFinset (supportGtCoeff_4 x.1)])
      (by rw [Set.Finite.coe_toFinset (supportGtCoeff_4 y.1)])
  let submoduleSubfieldZMod_2 : etaleCoordinates.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun f => powerSeriesExpand u f.1
      map_one' := honeImpl
      map_mul' := hmul
      map_zero' := map_zero (powerSeriesExpand u)
      map_add' := fun x y => map_add (powerSeriesExpand u) x.1 y.1
      commutes' := fun r => by
        change powerSeriesExpand u (algebraMap E E⸨X⸩ r) = algebraMap E E⸨X⸩ r
        have hr : algebraMap E E⸨X⸩ r = r • (1 : E⸨X⸩) := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, HahnSeries.ofPowerSeries_C, ← HahnSeries.C_mul_eq_smul, mul_one]
        rw [hr, map_smul, honeImpl] }
  have hLeSupLeftIdentity : ∀ f : etaleCoordinates.ring, submoduleSubfieldZMod_2 f = powerSeriesExpand u f.1 := fun f => rfl
  have hEtaleCoordinatesEqCastNonneg : ∀ k ∈ C.cardLeDistBound, etaleCoordinates.f k = 0 := fun k hk => by
    rw [hCE]
    change (C.f k).map _ = 0
    rw [hC.zero k hk]
    ext n
    simp
  have hfkImpl : ∀ k ∉ C.cardLeDistBound, (C.f k).order = -(k : ℤ) ∧ (C.f k).leadingCoeff = 1 := fun k hk =>
    orderEqLeadingCoeff_6 one_ne_zero (by simpa using hC.mvPolynomialEqCoeff k hk k hk) fun n hn => by
      have := hCe k (n + k) (by omega)
      simpa [MvPolynomialPolynomialConstBallData.c] using this
  have hEtaleCoordinatesEqPow_2 : ∀ k ∉ C.cardLeDistBound, (etaleCoordinates.f k).coeff (-(k : ℤ)) = (1 : E) ^ (-(k : ℤ)) ∧
      ∀ n < -(k : ℤ), (etaleCoordinates.f k).coeff n = 0 := fun k hk => by
    rw [hCE]
    refine ⟨?_, fun n hn => ?_⟩
    · change ((C.f k).map _).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := C.f k)
      rw [(hfkImpl k hk).1, (hfkImpl k hk).2] at h
      rw [HahnSeries.map_coeff, ← h]
      simp
    · change ((C.f k).map _).coeff _ = _
      rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hfkImpl k hk).1]; exact hn), map_zero]
  have hu0 : ∀ k ∈ C.cardLeDistBound, u k = 0 := fun k hk => by
    have h0 : (⟨C.f k, hmem k⟩ : C.ring) = 0 := Subtype.ext (hC.zero k hk)
    simp only [u, h0, map_zero]
  have hwu : ∀ k ∉ C.cardLeDistBound, (u k).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (u k).coeff n = 0 :=
    fun k hk => by
      obtain ⟨ho, hl⟩ := hordImpl ⟨C.f k, hmem k⟩
      simp only [(hfkImpl k hk).1, (hfkImpl k hk).2, map_one, mul_one] at ho hl
      refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
      change (ι ⟨C.f k, hmem k⟩).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := ι ⟨C.f k, hmem k⟩)
      rw [ho] at h
      rw [← h, hl]
  have hPowEqMatrix : ∀ f : etaleCoordinates.ring, (submoduleSubfieldZMod_2 f).order = f.1.order ∧
      (submoduleSubfieldZMod_2 f).leadingCoeff = ((Units.mk0 μ hμ : Eˣ) : E) ^ f.1.order * f.1.leadingCoeff := by
    intro f
    rw [hLeSupLeftIdentity, Units.val_mk0]
    by_cases rEqZero : f.1 = 0
    · rw [rEqZero, map_zero]
      simp
    set S := (supportGtCoeff_4 f.1).toFinset
    have hSsubImpl : support (fun k : ℕ => f.1.coeff (-(k : ℤ))) ⊆ S := by rw [Set.Finite.coe_toFinset]
    have hfE : f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • etaleCoordinates.f k := by
      rw [← sumIdentity_775 hSsubImpl]
      exact ((basis E g etaleCoordinates hBasisAlgebraMap).1 f.1).1 f.2
    have hCoeffIdentity_7 : powerSeriesExpand u f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • u k := by
      rw [mulEqFrame, sumIdentity_775 hSsubImpl]
    set T := S.filter fun k => k ∉ C.cardLeDistBound
    have hT : T.Nonempty := by
      by_contra hT
      apply rEqZero
      rw [hfE]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases hKLeG : k ∈ C.cardLeDistBound
      · rw [hEtaleCoordinatesEqCastNonneg k hKLeG, smul_zero]
      · exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk, hKLeG⟩⟩ hT
    have hMulLeT := Finset.mem_filter.mp (T.max'_mem hT)
    have hm : f.1.coeff (-((T.max' hT : ℕ) : ℤ)) ≠ 0 := by
      have h := hMulLeT.1
      rwa [Set.Finite.mem_toFinset] at h
    have hmax : ∀ k ∈ S, f.1.coeff (-(k : ℤ)) ≠ 0 → k ∉ C.cardLeDistBound → k ≤ T.max' hT := fun k hk _ hKLeG =>
      T.le_max' k (Finset.mem_filter.mpr ⟨hk, hKLeG⟩)
    obtain ⟨h1, h2⟩ := orderEqMax one_ne_zero hm hMulLeT.1 hMulLeT.2 hmax hEtaleCoordinatesEqCastNonneg hEtaleCoordinatesEqPow_2
    obtain ⟨h3, h4⟩ := orderEqMax hμ hm hMulLeT.1 hMulLeT.2 hmax hu0 hwu
    rw [← hfE] at h1 h2
    rw [hCoeffIdentity_7, h3, h4, h1, h2]
    simp
  obtain ⟨Φ, hΦ, hCellsHcoverAdm⟩ := (cells.genusInProof_3 E g etaleCoordinates (Units.mk0 μ hμ) hBasisAlgebraMap).2.2 submoduleSubfieldZMod_2 hPowEqMatrix
  refine ⟨Units.mk0 μ hμ, Φ, rfl, hΦ, fun f => ?_⟩
  have h := hCellsHcoverAdm ⟨f.1.map (algebraMap F E), hBasisAlgebraMap_2 _ f.2⟩
  rw [hLeSupLeftIdentity] at h
  rw [← h, hexpImpl _ f.2]

end Arithmetic.MilnorWood.PlaneCurves.SupportSmulSubsetLeftSmulFinsumTheory
