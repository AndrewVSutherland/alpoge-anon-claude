import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable.MulFinsumSumSmulIndexTheory

open Arithmetic.MilnorWood Arithmetic.MilnorWood.GenusImpl Arithmetic.MilnorWood.MarkedCurves

private theorem supportGtCoeff_2 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hc : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have ho := HahnSeries.order_le_of_coeff_ne_zero hc
  simp only [Set.mem_Iic]
  omega

private theorem valueIdentity_2 {R : Type} [CommRing R] (p : ℕ → R) (y z : R⸨X⸩) :
    valueImpl p (y + z) = valueImpl p y + valueImpl p z := by
  unfold valueImpl
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (supportGtCoeff_2 p y) (supportGtCoeff_2 p z)

private theorem valueIdentity_3 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    valueImpl p (c • y) = c * valueImpl p y := by
  unfold valueImpl
  rw [mul_finsum' _ _ (supportGtCoeff_2 p y)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem iffValuationMapSubLt {R : Type} [CommRing R] (p : ℕ → R) : valueImpl p 0 = 0 := by
  simp [valueImpl]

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

theorem existsCoreCells_2 (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData) {F E : Type} [Field F] [Field E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (C : MvPolynomialPolynomialConstBallData F g)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.IsAdmissibleImpl) (hΦ : CoeffCondition_4 1 Φ) (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring)
    (p : Fin n → ℕ → F) (hp : ∀ i, IsPointInProof C (p i)) (sumSmulIndex : ∀ i (a : A), χ i a = valueImpl (p i) (Φ a))
    (D : CellData E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ) (hD : D.IsAdmissibleImpl)
    (hiso : ((⟨C, p⟩ : CellData F g n).map (algebraMap F E)).subsemiringDep D 1 Ψ) (hμ : μ ≠ 0)
    (hb : ∀ j ∈ Set.Icc (2 * g) (4 * g), (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) :
    ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι μ := by
  have hS := coreInProof_3.cells.rootIff
  have hΨ : (C.map (algebraMap F E)).subsemiringDep D.toMvPolynomialPolynomialConstBallData 1 Ψ := hiso.1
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
  have hmapV := ((hS.genusInProof F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
  have hFinrankEqBy : ∀ i, IsPointInProof (C.map (algebraMap F E)) (algebraMap F E ∘ p i) := fun i =>
    ((freeRingFilterCondition F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E) |>.1
  have hAlgebraMapEqValue : ∀ i (a : A), algebraMap F E (χ i a) = valueImpl (algebraMap F E ∘ p i) (ρ a) := fun i a => by
    rw [sumSmulIndex]
    exact (((freeRingFilterCondition F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E)).2 (Φ a) |>.symm
  have hCombIdentity : ∀ y ∈ Submodule.span E (Set.range ρ), ∃ c : A →₀ E, σ (Ψ y) = (c.sum fun a e => e • ι a) ∧
      ∀ i, (c.sum fun a e => e * algebraMap F E (χ i a)) = valueImpl (algebraMap F E ∘ p i) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨Finsupp.single a 1, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_single_index (by simp), one_smul, hι]
      · rw [Finsupp.sum_single_index (by simp), one_mul, hAlgebraMapEqValue]
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      rw [Finsupp.sum_zero_index, iffValuationMapSubLt]
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hci⟩ := hz
      obtain ⟨c', hc', hci'⟩ := hz'
      refine ⟨c + c', ?_, fun i => ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), map_add, map_add,
          hc, hc']
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _), valueIdentity_2, hci, hci']
    | smul e z _ hz =>
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨e • c, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_smul_index (fun _ => by simp), GenusImpl.mapMulAlgEquivEq, GenusImpl.mapMulAlgEquivEq, hc,
          Finsupp.smul_sum]
        simp only [mul_smul]
      · rw [Finsupp.sum_smul_index (fun _ => by simp), valueIdentity_3, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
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
    have hmonImpl : CoeffCondition_2 k (D.f k) := (hS.genusInProof E g D.toMvPolynomialPolynomialConstBallData hD.1).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have hSubsetAdjoinIdentity : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hCA] at hSubsetAdjoinIdentity
      obtain ⟨a, ha, hjaImpl⟩ := Subalgebra.mem_map.1 hSubsetAdjoinIdentity
      refine ⟨⟨a, ha⟩, ?_⟩
      show toFunAlgebraMap F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← hjaImpl]
      rfl
    have hLevelMapEqBy := ((hS.genusInProof E g _ hmapV).1 y).1 hy
    have hSubmoduleEqBy : y ∈ Submodule.span E (Set.range ρ) := by
      rw [hLevelMapEqBy]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    obtain ⟨c, hc, hci⟩ := hCombIdentity y hSubmoduleEqBy
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, cardInProof_127, valuationEvalSubring, smul_eq_mul]
    refine ⟨μ ^ k • c, μ ^ k • σ (D.f k), ?_, ?_⟩
    · have powersInProof : σ (D.f k) = σ (Ψ y) := by rw [← show Ψ y = D.f k from hyk]
      rw [Finsupp.sum_smul_index (fun _ => by   simp), powersInProof, hc, Finsupp.smul_sum]
      simp only [mul_smul]
    have hlowImpl : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, hmonImpl.2 m hm, mul_zero, mul_zero]
    have honeImpl : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, hmonImpl.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := orderEqLeadingCoeff_3 hlowImpl (by rw [honeImpl]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, honeImpl], fun m => ?_, fun i => ?_⟩
    · by_cases hm : m < -(k : ℤ)
      · rw [hlowImpl m hm, map_zero]
        exact zero_le_one
      · obtain ⟨w, hw⟩ : ∃ w : ℕ, m = (w : ℤ) - k := ⟨(m + k).toNat, by omega⟩
        have heq : (μ ^ k • σ (D.f k)).coeff m = μ ^ w * D.c k w := by
          rw [hcoeff, ← mul_assoc, MvPolynomialPolynomialConstBallData.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
          congr 2
          omega
        rw [heq]
        exact (hb k hk).1 w
    · have hvalImpl : valueImpl (algebraMap F E ∘ p i) y = D.val i k := by
        rw [((freeRingFilterCondition E g _ hmapV).2 _ (hFinrankEqBy i)).2.2.2.2.2 D.toMvPolynomialPolynomialConstBallData 1 Ψ hD.1 hΨ |>.2 (D.val i) (hD.2 i)
          (hiso.2 i) y hy, show Ψ y = D.f k from hyk]
        exact ((freeRingFilterCondition E g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.1 k
      rw [Finsupp.sum_smul_index (fun _ => by simp)]
      have hsum : (c.sum fun a e => μ ^ k * e * algebraMap F E (χ i a)) = μ ^ k * D.val i k := by
        rw [← hvalImpl, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [hsum]
      exact (hb k hk).2 i

end Arithmetic.MilnorWood.MarkedCurves.ProofTable.MulFinsumSumSmulIndexTheory
