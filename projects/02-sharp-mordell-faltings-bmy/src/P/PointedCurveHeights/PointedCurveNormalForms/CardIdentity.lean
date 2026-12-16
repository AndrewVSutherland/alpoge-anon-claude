import P.PointedCurveHeights.PointedCurveNormalForms.MvPolynomialValuation

noncomputable section

open scoped LaurentSeries
open IsLocalRing Module

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.AddValLeIffDvdHUcardTheory

open Arithmetic.MilnorWood.GenusImpl Arithmetic.MilnorWood.GenusImpl.NormalForms.OrderTopAddLeMulSingleEqZeroTheory

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

private theorem mvPolynomialDistinct_5 {x : O⸨X⸩} (hx : x ≠ 0) :
    ∃ (c : O) (x' : O⸨X⸩), c ≠ 0 ∧ (∀ n, x.coeff n = c * x'.coeff n) ∧ ∃ n, x'.coeff n = 1 := by
  classical
  obtain ⟨n₀, hn₀, hminImpl⟩ : ∃ n₀ ∈ x.support, ∀ n ∈ x.support,
      ¬ IsDiscreteValuationRing.addVal O (x.coeff n) < IsDiscreteValuationRing.addVal O (x.coeff n₀) := by
    obtain ⟨v, ⟨n₀, hn₀, rfl⟩, hvImpl⟩ := WellFounded.has_min wellFounded_lt
      ((fun n => IsDiscreteValuationRing.addVal O (x.coeff n)) '' x.support)
      ((HahnSeries.support_nonempty_iff.2 hx).image _)
    exact ⟨n₀, hn₀, fun n hn => hvImpl _ ⟨n, hn, rfl⟩⟩
  have hc0 : x.coeff n₀ ≠ 0 := (HahnSeries.mem_support _ _).1 hn₀
  have hdvd : ∀ n, x.coeff n₀ ∣ x.coeff n := by
    intro n
    by_cases hn : x.coeff n = 0
    · rw [hn]; exact dvd_zero _
    · exact IsDiscreteValuationRing.addVal_le_iff_dvd.1 (not_lt.1 (hminImpl n ((HahnSeries.mem_support _ _).2 hn)))
  choose d hd using hdvd
  refine ⟨x.coeff n₀, ⟨d, x.isPWO_support.mono ?_⟩, hc0, hd, n₀, ?_⟩
  · intro n hn
    rw [Function.mem_support] at hn
    rw [HahnSeries.mem_support, hd n]
    exact mul_ne_zero hc0 hn
  · exact mul_left_cancel₀ hc0 (by rw [mul_one]; exact (hd n₀).symm)

private def toFunCoeff_4 (n : ℤ) : K⸨X⸩ →ₗ[K] K where
  toFun t := t.coeff n
  map_add' _ _ := HahnSeries.coeff_add
  map_smul' _ _ := HahnSeries.coeff_smul

private def algebraMapRange_4 (W : Submodule K K⸨X⸩) : Set K⸨X⸩ :=
  {y | y ∈ W ∧ LowStepFtopData (algebraMap O K).range y}

private theorem linearIndependentLeSubmodule : ∀ (d : ℕ) (W : Submodule K K⸨X⸩), d ≤ finrank K W →
    Submodule.span K (algebraMapRange_4 (O := O) W) = W →
    ∃ w : Fin d → O⸨X⸩, (∀ i, (w i).map (algebraMap O K) ∈ W ∧ (w i).map (residue O) ≠ 0) ∧
      Function.Injective fun i => ((w i).map (residue O)).order := by
  intro d
  induction d with
  | zero => intro W _ _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ d ih =>
    intro W hd hspImpl
    have hinj := IsFractionRing.injective O K
    have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
    obtain ⟨y, ⟨hyWImpl, hyi⟩, hy0⟩ : ∃ y ∈ algebraMapRange_4 (O := O) W, y ≠ 0 := by
      by_contra h
      push Not at h
      have hW : W = ⊥ := by
        rw [← hspImpl, Submodule.span_eq_bot]; exact h
      rw [hW, finrank_bot] at hd; omega
    obtain ⟨x, rfl⟩ := existsBaseChangeToAffine _ hinj hyi
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hy0 (by ext; simp)
    obtain ⟨c, x', hc0, hcx, n₁, hn₁⟩ := mvPolynomialDistinct_5 hx0
    have hz0Impl : x'.map (residue O) ≠ 0 := by
      intro h
      have := congrArg (fun t => t.coeff n₁) h
      simp [hn₁] at this
    set o := (x'.map (residue O)).order with ho
    have hzo : (x'.map (residue O)).coeff o ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hz0Impl
    have hu : IsUnit (x'.coeff o) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]; exact hzo
    have continuousInProof_99 : algebraMap O K c ≠ 0 := (map_ne_zero_iff _ hinj).2 hc0
    have hAlgebraMapEqBy_42 : x'.map (algebraMap O K) ∈ W := by
      have : x'.map (algebraMap O K) = (algebraMap O K c)⁻¹ • x.map (algebraMap O K) := by
        ext n
        simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul, smul_eq_mul, hcx n, map_mul]
        rw [← mul_assoc, inv_mul_cancel₀ continuousInProof_99, one_mul]
      rw [this]; exact W.smul_mem _ hyWImpl
    set algebraMapRatFunc := x'.map (algebraMap O K) with hxK
    have sumSubtypeAddSumSubtype_2 : toFunCoeff_4 o algebraMapRatFunc = algebraMap O K (x'.coeff o) := rfl
    have hMapNeZeroIffDistinct_6 : toFunCoeff_4 o algebraMapRatFunc ≠ 0 := by rw [sumSubtypeAddSumSubtype_2]; exact (map_ne_zero_iff _ hinj).2 hu.ne_zero
    set ψ := (toFunCoeff_4 (K := K) o).domRestrict W
    set W' : Submodule K K⸨X⸩ := (LinearMap.ker ψ).map W.subtype with hW'
    have hmemImpl : ∀ t, t ∈ W' ↔ t ∈ W ∧ toFunCoeff_4 o t = 0 := by
      intro t; constructor
      · rintro ⟨v, hvImpl, rfl⟩; exact ⟨v.2, hvImpl⟩
      · rintro ⟨htWImpl, ht⟩; exact ⟨⟨t, htWImpl⟩, ht, rfl⟩
    have hdim : d ≤ finrank K W' := by
      rw [hW', Submodule.finrank_map_subtype_eq]
      have h1 := LinearMap.finrank_range_add_finrank_ker ψ
      have h2 : finrank K (LinearMap.range ψ) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
      omega
    set P : K⸨X⸩ →ₗ[K] K⸨X⸩ := LinearMap.id - (toFunCoeff_4 o algebraMapRatFunc)⁻¹ • (toFunCoeff_4 o).smulRight algebraMapRatFunc with hPdef
    have hP : ∀ t, P t = t - ((toFunCoeff_4 o algebraMapRatFunc)⁻¹ * toFunCoeff_4 o t) • algebraMapRatFunc := by
      intro t; simp [hPdef, mul_smul]
    have hspImpl_2 : Submodule.span K (algebraMapRange_4 (O := O) W') = W' := by
      apply le_antisymm
      · exact Submodule.span_le.2 fun t ht => ht.1
      · intro t ht
        have htWImpl := (hmemImpl t).1 ht
        have key : W ≤ (Submodule.span K (algebraMapRange_4 (O := O) W')).comap P := by
          rw [← hspImpl]
          apply Submodule.span_le.2
          rintro v ⟨hvW, hviImpl⟩
          apply Submodule.subset_span
          obtain ⟨elimInr_5, rfl⟩ := existsBaseChangeToAffine _ hinj hviImpl
          refine ⟨(hmemImpl _).2 ⟨?_, ?_⟩, ?_⟩
          · rw [hP]; exact W.sub_mem hvW (W.smul_mem _ hAlgebraMapEqBy_42)
          · rw [hP, map_sub, map_smul, smul_eq_mul, mul_assoc, mul_comm (toFunCoeff_4 o _) (toFunCoeff_4 o algebraMapRatFunc), ← mul_assoc,
              inv_mul_cancel₀ hMapNeZeroIffDistinct_6, one_mul, sub_self]
          · intro n
            rw [hP]
            refine ⟨elimInr_5.coeff n - (↑hu.unit⁻¹ * elimInr_5.coeff o) * x'.coeff n, ?_⟩
            have hinv : algebraMap O K (↑hu.unit⁻¹ : O) = (algebraMap O K (x'.coeff o))⁻¹ := by
              apply eq_inv_of_mul_eq_one_left
              rw [← map_mul]; simp
            simp only [map_sub, map_mul, hinv, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul,
              HahnSeries.map_coeff, hxK]
            rfl
        have := key htWImpl.1
        rw [Submodule.mem_comap, hP, htWImpl.2, mul_zero, zero_smul, sub_zero] at this
        exact this
    obtain ⟨w', hw', hinjImpl⟩ := ih W' hdim hspImpl_2
    refine ⟨Fin.cons x' w', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hAlgebraMapEqBy_42, hz0Impl⟩
      · exact ⟨((hmemImpl _).1 (hw' j).1).1, (hw' j).2⟩
    · have heq : (fun i => (((Fin.cons x' w' : Fin (d + 1) → O⸨X⸩) i).map (residue O)).order) =
          Fin.cons o (fun j => ((w' j).map (residue O)).order) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [ho]
      rw [heq, Fin.cons_injective_iff]
      refine ⟨?_, hinjImpl⟩
      rintro ⟨j, hj⟩
      have h0 : (w' j).coeff o = 0 := by
        apply hinj
        rw [map_zero]
        exact ((hmemImpl _).1 (hw' j).1).2
      have h1 : ((w' j).map (residue O)).coeff o = 0 := by simp [h0]
      rw [← hj] at h1
      exact (hw' j).2 (HahnSeries.coeff_order_eq_zero.1 h1)

private def submoduleInProof_637 (N : ℤ) : Submodule K K⸨X⸩ where
  carrier := {y | ∀ n < -N, y.coeff n = 0}
  add_mem' ha hb n hn := by rw [HahnSeries.coeff_add, ha n hn, hb n hn, add_zero]
  zero_mem' _ _ := HahnSeries.coeff_zero
  smul_mem' c _ hy n hn := by rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

private def submoduleInProof_631 (A : Subalgebra K K⸨X⸩) : Submodule K K⸨X⸩ where
  carrier := A
  add_mem' := A.add_mem
  zero_mem' := A.zero_mem
  smul_mem' c _ hy := aMembership_4 A c hy

theorem cardIdentity_125 {g : ℕ} (C : MvPolynomialPolynomialConstBallData K g) (hC : C.IsAdmissibleImpl)
    (hf : ∀ h < 2 * g, ∃ a ≠ (0 : K), LowStepFtopData (algebraMap O K).range (a • C.f h)) :
    ∃ s : Finset (ResidueField O)⸨X⸩, s.card = g ∧
      (∀ z ∈ s, z ∈ mvPolynomialValuation (O := O) C.ring ∧ z ≠ 0 ∧ ∀ n < -((2 * g - 1 : ℕ) : ℤ), z.coeff n = 0) ∧
      Set.InjOn HahnSeries.order (s : Set (ResidueField O)⸨X⸩) := by
  classical
  have hinj := IsFractionRing.injective O K
  set U : Finset ℕ := Finset.range (2 * g) \ C.cardLeDistBound with hU
  have hUg : ∀ h ∈ U, h < 2 * g ∧ h ∉ C.cardLeDistBound := fun h hh =>
    ⟨Finset.mem_range.1 (Finset.mem_sdiff.1 hh).1, (Finset.mem_sdiff.1 hh).2⟩
  have hUcard : U.card = g := by
    rw [hU, Finset.card_sdiff_of_subset (fun i hi => Finset.mem_range.2 (hC.range i hi).2), Finset.card_range,
      hC.card]
    omega
  set v : U → K⸨X⸩ := fun h => C.f h.1 with hvImpl
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s c hs i hi
    have h1 := congrArg (toFunCoeff_4 (K := K) (-(i.1 : ℤ))) hs
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h1
    · have h2 := hC.mvPolynomialEqCoeff i.1 (hUg _ i.2).2 i.1 (hUg _ i.2).2
      simpa [toFunCoeff_4, hvImpl, h2] using h1
    · intro j _ hji
      have h2 := hC.mvPolynomialEqCoeff j.1 (hUg _ j.2).2 i.1 (hUg _ i.2).2
      have hNeInProof : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [toFunCoeff_4, hvImpl, h2, hNeInProof]
    · intro h; exact absurd hi h
  set W := Submodule.span K (Set.range v) with hW
  have hrank : finrank K W = g := by
    rw [hW, finrank_span_eq_card hli, Fintype.card_coe, hUcard]
  have hspImpl : Submodule.span K (algebraMapRange_4 (O := O) W) = W := by
    apply le_antisymm (Submodule.span_le.2 fun t ht => ht.1)
    apply Submodule.span_le.2
    rintro _ ⟨h, rfl⟩
    obtain ⟨a, ha, hai⟩ := hf h.1 (hUg _ h.2).1
    have hmem : a • C.f h.1 ∈ algebraMapRange_4 (O := O) W :=
      ⟨W.smul_mem a (Submodule.subset_span ⟨h, rfl⟩), hai⟩
    have := Submodule.smul_mem _ a⁻¹ (Submodule.subset_span (R := K) hmem)
    rwa [inv_smul_smul₀ ha] at this
  have hSubmoduleEqBy_48 : W ≤ submoduleInProof_631 C.ring := by
    apply Submodule.span_le.2
    rintro _ ⟨h, rfl⟩
    exact Algebra.subset_adjoin ⟨h.1, rfl⟩
  have hSubmoduleEqBy_75 : W ≤ submoduleInProof_637 ((2 * g - 1 : ℕ) : ℤ) := by
    apply Submodule.span_le.2
    rintro _ ⟨h, rfl⟩ n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    have hh := hUg _ h.2
    have hm : 2 * g ≤ m := by omega
    have hmgImpl : m ∉ C.cardLeDistBound := fun hmgImpl => by have := (hC.range m hmgImpl).2; omega
    have h2 := hC.mvPolynomialEqCoeff h.1 hh.2 m hmgImpl
    rw [h2, ite_eq_right_iff]
    intro h; omega
  obtain ⟨w, hw, hwo⟩ := linearIndependentLeSubmodule g W hrank.ge hspImpl
  have hred : Function.Injective fun i => (w i).map (residue O) := fun i j hij =>
    hwo (congrArg HahnSeries.order hij)
  refine ⟨Finset.univ.image fun i => (w i).map (residue O), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hred, Finset.card_univ, Fintype.card_fin]
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨zMembership_18.2 ⟨w i, hSubmoduleEqBy_48 (hw i).1, rfl⟩, (hw i).2, fun n hn => ?_⟩
    have h0 : (w i).coeff n = 0 := hinj (by rw [map_zero]; exact hSubmoduleEqBy_75 (hw i).1 n hn)
    simp [h0]
  · intro z hz z' hz' h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz')
    rw [hwo h]

end Arithmetic.MilnorWood.GenusImpl.NormalForms.AddValLeIffDvdHUcardTheory
