import P.PointedCurveHeights.CurvesDiscsAndForms.SubalgebraConditionCondition

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData.FinsumInductionZeroZpowTheory

open Arithmetic.MilnorWood Arithmetic.MilnorWood.GenusImpl

private theorem orderEqMax {K : Type} [Field K] (e : ℕ → K⸨X⸩) (lam : ℕ → K) (s : Finset ℕ) (c : ℕ → K)
    (he : ∀ l ∈ s, (∀ n < -(l : ℤ), (e l).coeff n = 0) ∧ (e l).coeff (-(l : ℤ)) = lam l ∧ lam l ≠ 0)
    (hs : s.Nonempty) (hc : ∀ l ∈ s, c l ≠ 0) :
    (∑ l ∈ s, c l • e l).order = -((s.max' hs : ℕ) : ℤ) ∧
      (∑ l ∈ s, c l • e l).leadingCoeff = c (s.max' hs) * lam (s.max' hs) := by
  set m := s.max' hs
  have hm : m ∈ s := s.max'_mem hs
  have hlowImpl : ∀ n < -(m : ℤ), (∑ l ∈ s, c l • e l).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hlm : l ≤ m := s.le_max' l hl
    rw [HahnSeries.coeff_smul, (he l hl).1 n (by omega), smul_zero]
  have htop : (∑ l ∈ s, c l • e l).coeff (-(m : ℤ)) = c m * lam m := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (he m hm).2.1, smul_eq_mul]
    · intro l hl hlm
      have hle : l ≤ m := s.le_max' l hl
      rw [HahnSeries.coeff_smul, (he l hl).1 _ (by omega), smul_zero]
    · intro h
      exact absurd hm h
  have hNeInProof : (∑ l ∈ s, c l • e l).coeff (-(m : ℤ)) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (hc m hm) (he m hm).2.2
  have hne0 : (∑ l ∈ s, c l • e l) ≠ 0 := fun h => hNeInProof (by rw [h, HahnSeries.coeff_zero])
  have hordImpl : (∑ l ∈ s, c l • e l).order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hNeInProof) ?_
    by_contra h
    exact hne0 (HahnSeries.coeff_order_eq_zero.1 (hlowImpl _ (lt_of_not_ge h)))
  exact ⟨hordImpl, by rw [HahnSeries.leadingCoeff_eq, hordImpl, htop]⟩


private theorem coeffEqOne_12 {F : Type} [Field F] {g : ℕ} {C : MvPolynomialPolynomialConstBallData F g} (hC : C.IsAdmissibleImpl) (hCe : C.ValuationSubringMvPolynomial) {l : ℕ}
    (hl : l ∉ C.cardLeDistBound) : (∀ n < -(l : ℤ), (C.f l).coeff n = 0) ∧ (C.f l).coeff (-(l : ℤ)) = 1 := by
  refine ⟨fun n hn => ?_, by simpa using hC.mvPolynomialEqCoeff l hl l hl⟩
  have h := hCe l (n + l) (by omega)
  simpa [MvPolynomialPolynomialConstBallData.c] using h

private theorem orderEqLeadingCoeff_4 {K : Type} [Field K] {y : K⸨X⸩} {l : ℕ} (hy : (∀ n < -(l : ℤ), y.coeff n = 0) ∧
    y.coeff (-(l : ℤ)) = 1) : y.order = -(l : ℤ) ∧ y.leadingCoeff = 1 := by
  have hNeInProof : y.coeff (-(l : ℤ)) ≠ 0 := by rw [hy.2]; exact one_ne_zero
  have hne0 : y ≠ 0 := fun h => hNeInProof (by rw [h, HahnSeries.coeff_zero])
  have hordImpl : y.order = -(l : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hNeInProof) ?_
    by_contra h
    exact hne0 (HahnSeries.coeff_order_eq_zero.1 (hy.1 _ (lt_of_not_ge h)))
  exact ⟨hordImpl, by rw [HahnSeries.leadingCoeff_eq, hordImpl, hy.2]⟩

theorem orderIdentity_14 {F L : Type} [Field F] [Field L] [Algebra F L] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    {A' : Subalgebra L L⸨X⸩} {j : A →+* A'} {C : MvPolynomialPolynomialConstBallData F g} (hC : C.IsAdmissibleImpl) (hCe : C.ValuationSubringMvPolynomial) (hCA : C.ring = A)
    (genusInProof : IsAdmissibleCoeffCondition) (hj : AlgebraMapSubmoduleCondition j) {ι : A →ₐ[F] F⸨X⸩} {μ : F}
    (hahnSeries_10 : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F F f.1.leadingCoeff)
    {ι' : A' →ₐ[L] L⸨X⸩} (hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L)) :
    ∀ f : A', (ι' f).order = f.1.order ∧
      (ι' f).leadingCoeff = algebraMap F L μ ^ f.1.order * algebraMap L L f.1.leadingCoeff := by
  have hAevalEqBy : ∀ l, C.f l ∈ A := fun l => hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  let a : ℕ → A := fun l => ⟨C.f l, hAevalEqBy l⟩
  have hMatrixBound : 2 * g + 1 ∉ C.cardLeDistBound := fun h => by have := (hC.range _ h).2; omega
  have hμ : μ ≠ 0 := by
    intro h0
    obtain ⟨ho, hl⟩ := orderEqLeadingCoeff_4 (coeffEqOne_12 hC hCe hMatrixBound)
    obtain ⟨hHahnSeries_54, hHahnSeries_43⟩ := hahnSeries_10 (a (2 * g + 1))
    change _ = (C.f (2 * g + 1)).order at hHahnSeries_54
    change _ = μ ^ (C.f (2 * g + 1)).order * _ at hHahnSeries_43
    rw [ho, h0, zero_zpow _ (by omega), zero_mul, HahnSeries.leadingCoeff_eq_zero] at hHahnSeries_43
    rw [hHahnSeries_43, HahnSeries.order_zero, ho] at hHahnSeries_54
    omega
  have hAlgebraMapEqPowerSeries : ∀ l ∉ C.cardLeDistBound, (∀ n < -(l : ℤ), ((ι (a l)).map (algebraMap F L)).coeff n = 0) ∧
      ((ι (a l)).map (algebraMap F L)).coeff (-(l : ℤ)) = algebraMap F L (μ ^ (-(l : ℤ))) ∧
      algebraMap F L (μ ^ (-(l : ℤ))) ≠ 0 := by
    intro l hl
    obtain ⟨ho, hlc⟩ := orderEqLeadingCoeff_4 (coeffEqOne_12 hC hCe hl)
    obtain ⟨hHahnSeries_54, hHahnSeries_43⟩ := hahnSeries_10 (a l)
    change _ = (C.f l).order at hHahnSeries_54
    change _ = μ ^ (C.f l).order * algebraMap F F (C.f l).leadingCoeff at hHahnSeries_43
    rw [ho] at hHahnSeries_54 hHahnSeries_43
    rw [hlc, map_one, mul_one] at hHahnSeries_43
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (hHahnSeries_54 ▸ hn), map_zero]
    · rw [HahnSeries.map_coeff, ← hHahnSeries_54, ← HahnSeries.leadingCoeff_eq, hHahnSeries_43, hHahnSeries_54]
    · exact (map_ne_zero _).2 (zpow_ne_zero _ hμ)
  have arithmeticSubmoduleMatrix_87 : ∀ l ∉ C.cardLeDistBound, (∀ n < -(l : ℤ), ((C.f l).map (algebraMap F L)).coeff n = 0) ∧
      ((C.f l).map (algebraMap F L)).coeff (-(l : ℤ)) = 1 ∧ (1 : L) ≠ 0 := by
    intro l hl
    obtain ⟨h1, h2⟩ := coeffEqOne_12 hC hCe hl
    refine ⟨fun n hn => by rw [HahnSeries.map_coeff, h1 n hn, map_zero], by rw [HahnSeries.map_coeff, h2, map_one],
      one_ne_zero⟩
  have hdec : ∀ f : A', ∃ (s : Finset ℕ) (c : ℕ → L), (∀ l ∈ s, l ∉ C.cardLeDistBound ∧ c l ≠ 0) ∧
      f = ∑ l ∈ s, c l • j (a l) := by
    intro f
    have hA : ∀ x : A, x.1 ∈ Submodule.span F (Set.range C.f) := by
      intro x
      have hx : x.1 ∈ C.ring := hCA ▸ x.2
      rw [((genusInProof F g C hC).1 x.1).1 hx]
      exact finsum_induction (· ∈ Submodule.span F (Set.range C.f)) (Submodule.zero_mem _)
        (fun _ _ => Submodule.add_mem _) (fun l => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    have hjs : ∀ (d : F) (x : A), j (d • x) = algebraMap F L d • j x := by
      intro d x
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      apply Subtype.ext
      rw [hj.1, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, algebraMapEqHahnSeries, algebraMapEqHahnSeries]
      ext n
      by_cases hn : n = 0 <;> simp [hn]
    have hAlgebraMapIdentity_12 : ∀ x : A, j x ∈ Submodule.span L (Set.range (fun l => j (a l))) := by
      intro x
      obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hA x)
      have hx : x = d.sum fun l t => t • a l := by
        apply Subtype.ext
        rw [← hd, Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def (d l) (a l), Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMapIdentity_7]
      rw [hx, Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun l _ => by
        rw [hjs]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hf : f ∈ Submodule.span L (Set.range (fun l => j (a l))) := by
      have h1 : Submodule.span L (Set.range j) ≤ Submodule.span L (Set.range (fun l => j (a l))) :=
        Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hAlgebraMapIdentity_12 x)
      exact h1 (hj.2 ▸ Submodule.mem_top)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
    refine ⟨c.support.filter (· ∉ C.cardLeDistBound), c, fun l hl => ?_, ?_⟩
    · rw [Finset.mem_filter, Finsupp.mem_support_iff] at hl
      exact ⟨hl.2, hl.1⟩
    · rw [← hc, Finsupp.sum, Finset.sum_filter_of_ne]
      intro l _ hNeInProof hMatrixBound
      apply hNeInProof
      have h0 : a l = 0 := Subtype.ext (hC.zero l hMatrixBound)
      rw [h0, map_zero, smul_zero]
  intro f
  obtain ⟨s, c, hs, rfl⟩ := hdec f
  have hvalImpl : ((∑ l ∈ s, c l • j (a l) : A') : L⸨X⸩) = ∑ l ∈ s, c l • (C.f l).map (algebraMap F L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hj.1, algebraMapIdentity_7]
  have hSumEqAlgebraMap : ι' (∑ l ∈ s, c l • j (a l)) = ∑ l ∈ s, c l • (ι (a l)).map (algebraMap F L) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ι' (c l • j (a l)) = c l • ι' (j (a l)) from by
      first
        | exact ι'.toLinearMap.map_smul (c l) (j (a l))
        | exact AlgHom.map_smul_of_tower ι' (c l) (j (a l))
        | (rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMapIdentity_7]), hι']
  rw [hvalImpl, hSumEqAlgebraMap]
  rcases s.eq_empty_or_nonempty with rfl | hNeInProof
  · simp
  · obtain ⟨h1, h2⟩ := orderEqMax _ _ s c (fun l hl => hAlgebraMapEqPowerSeries l (hs l hl).1) hNeInProof (fun l hl => (hs l hl).2)
    obtain ⟨h3, h4⟩ := orderEqMax _ _ s c (fun l hl => arithmeticSubmoduleMatrix_87 l (hs l hl).1) hNeInProof (fun l hl => (hs l hl).2)
    rw [h1, h2, h3, h4, map_zpow₀, Algebra.algebraMap_self, RingHom.id_apply]
    exact ⟨rfl, by ring⟩

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData.FinsumInductionZeroZpowTheory
