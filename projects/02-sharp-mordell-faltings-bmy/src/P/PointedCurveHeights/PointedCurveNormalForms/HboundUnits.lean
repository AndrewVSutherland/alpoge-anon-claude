import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

private theorem orderEqLeadingCoeff_3 {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have hgeImpl : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) hgeImpl
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def toFunAlgebraMap (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeffEqAlgebraMap {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (toFunAlgebraMap F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem algebraMapEqHahnSeries_7 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem algebraMapIdentity_252 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    toFunAlgebraMap F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [coeffEqAlgebraMap, GenusImpl.algebraMapEqHahnSeries, algebraMapEqHahnSeries_7]
  by_cases h : n = 0 <;> simp [h]

private theorem algebraMapIdentity_206 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [algebraMapEqHahnSeries_7, GenusImpl.algebraMapEqHahnSeries]

theorem hboundUnits : ArithmeticGenusCondition_17 := by
  intro hS F E _ _ _ g A C Φ D Ψ μ v hC hΦ hA hD hΨ hμ hbound
  set unitsInProof_3 : Eˣ := Units.mk0 μ hμ with hUnivNeMeasure
  have valuationEvalSubring : ∀ n : ℤ, ((unitsInProof_3 ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, hUnivNeMeasure, Units.val_mk0]
  obtain ⟨σ, hσ, cardInProof_127⟩ := ((hS.genusInProof_2 E).2 unitsInProof_3).1
  let ρ : A →+* E⸨X⸩ := (toFunAlgebraMap F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (toFunAlgebraMap F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, algebraMapIdentity_252, algebraMapIdentity_206,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, hH1NeZero⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (toFunAlgebraMap F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [coeffEqAlgebraMap, h1 m hm, map_zero]
    obtain ⟨h3, valuationIdentity_252⟩ := hΨ.1 n _ h2
    obtain ⟨h4, degreeOfInProof_2⟩ := hσ n _ h3
    have hvalImpl : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (toFunAlgebraMap F E (Φ f.1)))).coeff n = _
      rw [degreeOfInProof_2, valuationIdentity_252, coeffEqAlgebraMap, hH1NeZero, valuationEvalSubring]
      simp
    have hNeInProof : (ι f).coeff n ≠ 0 := by
      rw [hvalImpl]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := orderEqLeadingCoeff_3 (fun m hm => by rw [hι]; exact h4 m hm) hNeInProof
    refine ⟨ho, ?_⟩
    rw [hl, hvalImpl, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have hmonImpl : CoeffCondition_2 k (D.f k) := (hS.genusInProof E g D hD).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have hSubsetAdjoinIdentity : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hA] at hSubsetAdjoinIdentity
      obtain ⟨a, ha, hjaImpl⟩ := Subalgebra.mem_map.1 hSubsetAdjoinIdentity
      refine ⟨⟨a, ha⟩, ?_⟩
      show toFunAlgebraMap F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← hjaImpl]
      rfl
    have hmapV := ((hS.genusInProof F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
    have hLevelMapEqBy := ((hS.genusInProof E g _ hmapV).1 y).1 hy
    have hSubmoduleEqBy : y ∈ Submodule.span E (Set.range ρ) := by
      rw [hLevelMapEqBy]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    have hSubmoduleEqBy_24 : σ (D.f k) ∈ Submodule.span E (Set.range ι) := by
      rw [← hyk]
      change σ (Ψ y) ∈ _
      clear hyk hLevelMapEqBy hy
      induction hSubmoduleEqBy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact Submodule.subset_span ⟨a, (hι a).symm⟩
      | zero => simp
      | add z z' _ _ hz hz' =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hz hz'
      | smul c z _ hz =>
        rw [GenusImpl.mapMulAlgEquivEq, GenusImpl.mapMulAlgEquivEq]
        exact Submodule.smul_mem _ _ hz
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, cardInProof_127, valuationEvalSubring, smul_eq_mul]
    refine ⟨μ ^ k • σ (D.f k), Submodule.smul_mem _ _ hSubmoduleEqBy_24, ?_⟩
    have hlowImpl : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, hmonImpl.2 m hm, mul_zero, mul_zero]
    have honeImpl : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, hmonImpl.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := orderEqLeadingCoeff_3 hlowImpl (by rw [honeImpl]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, honeImpl], fun n => ?_⟩
    by_cases hn : n < -(k : ℤ)
    · rw [hlowImpl n hn, map_zero]
      exact zero_le_one
    · obtain ⟨w, hw⟩ : ∃ w : ℕ, n = (w : ℤ) - k := ⟨(n + k).toNat, by omega⟩
      have heq : (μ ^ k • σ (D.f k)).coeff n = μ ^ w * D.c k w := by
        rw [hcoeff, ← mul_assoc, MvPolynomialPolynomialConstBallData.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
        congr 2
        omega
      rw [heq]
      exact hbound k hk w

end Arithmetic.MilnorWood.GenusImpl.NormalForms
