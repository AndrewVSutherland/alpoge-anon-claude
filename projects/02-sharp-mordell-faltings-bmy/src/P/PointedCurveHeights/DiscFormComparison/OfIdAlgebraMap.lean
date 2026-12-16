import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters2
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.DiscFormComparison.IncludeRightQuotient
import P.PointedCurveHeights.DiscFormComparison.OrderCondition

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
open GenusImpl GenusImpl.BaseChange DiscFormComparison DiscFormComparison.LinearIndepOnIffMemSpanImageIffTheory

variable {F : Type} [Field F]

private theorem algebraMapEqHahnSeries_3 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem orderIdentity_8 {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := orderEqLeadingCoeff_2 (x := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem keyOrder_2 (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : OrderEncardCondition g A) : OrderEncardCondition g (extend A E) := by
  have key : ∀ k : ℕ, (∃ f ∈ extend A E, f.order = -(k : ℤ)) ↔ ∃ f ∈ A, f.order = -(k : ℤ) := by
    intro k
    constructor
    · rintro ⟨f, hf, hk⟩
      by_cases h0 : f = 0
      · refine ⟨0, A.zero_mem, ?_⟩
        rw [h0, HahnSeries.order_zero] at hk
        rw [HahnSeries.order_zero]
        exact hk
      · obtain ⟨a, ha, -, hao⟩ := valuationEqExp E hA.1 hf h0
        exact ⟨a, ha, hao.trans hk⟩
    · rintro ⟨a, ha, hk⟩
      exact ⟨_, algebraMapMembership_15 E ha, (orderIdentity_8 (algebraMap F E) a).1.trans hk⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases h0 : f = 0
    · simp [h0]
    · obtain ⟨a, ha, -, hao⟩ := valuationEqExp E hA.1 hf h0
      exact hao ▸ hA.1 a ha
  · have hsetImpl : {k : ℕ | ∀ f ∈ extend A E, f.order ≠ -(k : ℤ)} = {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} := by
      ext k
      have := key k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.2 ⟨f, hf, hk⟩
        exact h f' hf' hk'
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.1 ⟨f, hf, hk⟩
        exact h f' hf' hk'
    rw [hsetImpl]
    exact hA.2

private theorem algebraMapIdentity_235 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E R : Type} [Field E]
    [CommRing R] [Algebra F E] [Algebra F R] [Algebra E R] [IsScalarTower F E R] (κ : A →ₐ[F] R) :
    ∃ κ' : extend A E →ₐ[E] R, ∀ a : A, κ' ⟨a.1.map (algebraMap F E), algebraMapMembership_15 E a.2⟩ = κ a := by
  set ψ : TensorProduct F E A →ₐ[E] R :=
    Algebra.TensorProduct.lift (Algebra.ofId E R) κ fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (liftOfId A E) (injectiveInProof_46 hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (rangeIdentity_85 A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (rangeIdentity_85 A E).symm ⟨a.1.map (algebraMap F E), algebraMapMembership_15 E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = liftOfId A E (1 ⊗ₜ a)
    rw [algebraMapIdentity_58, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (rangeIdentity_85 A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E R) κ (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = κ a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem orderEqMax {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have hlowImpl : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk hNeInProof
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) hNeInProof
      rw [HahnSeries.coeff_smul, hlowImpl k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have hNeInProof : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := orderEqLeadingCoeff_2 (htop ▸ hNeInProof) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, hlowImpl k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem existsAlgebraMap_4 {g n : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → extend A E →ₐ[E] E}
    (hχ : SamePoints χ χ') {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : IsMarkedDisc g χ v ι μ) :
    ∃ ι' : extend A E →ₐ[E] L⸨X⸩, IsMarkedDisc g χ' w ι' (algebraMap E' L μ) := by
  classical
  let ρ := toFunAlgebraMap (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, algebraMapEqHahnSeries_3, algebraMapEqHahnSeries_3, arithmeticGenusEq, HahnSeries.map_C,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := algebraMapIdentity_108 hA (E := E) κ
  obtain ⟨P, e, he, hspanImpl⟩ := coeffConditionMemSubmodule E hA
  let φ : A → extend A E := fun a => ⟨a.1.map (algebraMap F E), algebraMapMembership_15 E a.2⟩
  have hsum : ∀ d : A →₀ E', ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c • ι' a) =
      ρ (d.sum fun a c => c • ι a) := by
    intro d
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c • ι' a) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c • ι' (φ a)) (fun _ => zero_smul _ _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hι' a, arithmeticGenusEq, submoduleSystemIdentity_3]
    rfl
  have hvalImpl : ∀ (d : A →₀ E') (i : Fin n),
      ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c * algebraMap E L (χ' i a)) =
        algebraMap E' L (d.sum fun a c => c * algebraMap F E' (χ i a)) := by
    intro d i
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c * algebraMap E L (χ' i a)) (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c * algebraMap E L (χ' i (φ a))) (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ i a (φ a) rfl, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply F E' L]
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases rEqZero : f = 0
    · subst rEqZero
      simp
    obtain ⟨l, hValueNonneg_30, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (hspanImpl f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => hValueNonneg_30 hk
    have hAlgebraMapNeZero : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply rEqZero
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' hAlgebraMapNeZero
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem hAlgebraMapNeZero
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho⟩ := yNeOrder (he k (hsupp k hk)).2
      have hlc : (e k).leadingCoeff = 1 := by
        rw [HahnSeries.leadingCoeff_eq, ho]
        exact (he k (hsupp k hk)).2.1
      obtain ⟨hOneLeInvIdentity, hAlgebraMapIdentity_32⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, arithmeticGenusEq]
      obtain ⟨hm1, hm2Impl⟩ := orderIdentity_8 (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have hLeadingCoeffEqAlgebraMap : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, hm2Impl, hAlgebraMapIdentity_32]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, hOneLeInvIdentity]; exact ho, hLeadingCoeffEqAlgebraMap⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, hLeadingCoeffEqAlgebraMap]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      have hm := coeffConditionAlgebraMap E (he k (hsupp k hk)).2
      obtain ⟨h0, ho⟩ := yNeOrder hm
      refine ⟨h0, ho, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, ho]
      exact hm.1
    have hSupportIdentity : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ extend A E := fun k hk =>
      algebraMapMembership_15 E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (extend A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [hSupportIdentity, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, algebraMapIdentity_93, Algebra.algebraMap_self,
        RingHom.id_apply]
    have hCoeffIdentity_7 : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, algebraMapIdentity_93, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have hFinsuppDistinct_2 : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    have hPrimrecSuccIdentity := orderEqMax l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) hFinsuppDistinct_2 hk₀ hmax
    have hPrimrecSuccIdentity_2 := orderEqMax l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (hFinsuppDistinct_2 k hk)) hk₀ hmax
    rw [hCoeffIdentity_7, hSupportIdentity]
    refine ⟨hPrimrecSuccIdentity_2.1.trans hPrimrecSuccIdentity.1.symm, ?_⟩
    rw [hPrimrecSuccIdentity_2.2, hPrimrecSuccIdentity.2, hPrimrecSuccIdentity.1, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨d, pairIdentity, rfl, ho, hlc, hvImpl, hLogExpIdentity⟩ := hι.2.2 k hk
    obtain ⟨hm1, hm2Impl⟩ := orderIdentity_8 (algebraMap E' L) (d.sum fun a c => c • ι a)
    refine ⟨(d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ, _, rfl, ?_, ?_, fun m => ?_, fun i => ?_⟩
    · rw [hsum, arithmeticGenusEq, hm1, ho]
    · rw [hsum, arithmeticGenusEq, hm2Impl, hlc, map_one]
    · rw [hsum, arithmeticGenusEq, HahnSeries.map_coeff]
      exact (hvw _).2 (hvImpl m)
    · rw [hvalImpl]
      exact (hvw _).2 (hLogExpIdentity i)

private theorem finrankInProof_21 (maximalIdealEqLog : primeAlgebraicNumbers) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → extend A E →ₐ[E] E}
    {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hχ : SamePoints χ χ') (hle : MarkedHeightLe g χ h) :
    MarkedHeightLe g χ' (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := AdjoinRangeCondition_2.letIInProof_3 F E E'
  obtain ⟨hinf, r, hr, hSupportIdentity⟩ := maximalIdealEqLog E' L
  obtain ⟨hfin', hs2Impl⟩ := hSupportIdentity ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, hfin', ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact existsAlgebraMap_4 hA hχ (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact existsAlgebraMap_4 hA hχ (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, hs2Impl]
    linear_combination hd + h * hrank

theorem ofIdAlgebraMap : ArithmeticGeneratorsCondition_36 := by
  intro _ maximalIdealEqLog F E _ _ _ _ _ g n A χ hA
  choose χ' hχ' using fun i => algebraMapIdentity_235 hA.1 (E := E) ((Algebra.ofId F E).comp (χ i))
  have hValuationIff : SamePoints χ χ' := by
    intro i a a' ha
    obtain rfl : a' = ⟨a.1.map (algebraMap F E), algebraMapMembership_15 E a.2⟩ := Subtype.ext ha
    exact hχ' i a
  exact ⟨keyOrder_2 E hA, χ', hValuationIff, fun h hle => finrankInProof_21 maximalIdealEqLog hA.1 hValuationIff hle⟩

end Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
