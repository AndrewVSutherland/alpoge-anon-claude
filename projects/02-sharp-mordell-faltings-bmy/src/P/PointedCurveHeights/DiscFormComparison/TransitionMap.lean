import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters2
import P.PointedCurveHeights.CurvesDiscsAndForms.DivisorReduction
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.DiscFormComparison.IncludeRightQuotient
import P.PointedCurveHeights.DiscFormComparison.OrderCondition

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open MilnorWood MilnorWood.GenusImpl MilnorWood.GenusImpl.BaseChange MilnorWood.DiscFormComparison MilnorWood.DiscFormComparison.LinearIndepOnIffMemSpanImageIffTheory

variable {F : Type} [Field F]

private theorem algebraMapEqHahnSeries_3 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

theorem orderIdentity_8 {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := orderEqLeadingCoeff_2 (x := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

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

private theorem existsAlgebraMap_4 {g n n' : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {χ : Fin n' → A →ₐ[F] E'} {χ' : Fin n → extend A E →ₐ[E] E}
    (hχ : ∀ i, ∃ k, ∀ a : A, algebraMap E L (χ' i ⟨_, algebraMapMembership_15 E a.2⟩) = algebraMap E' L (χ k a))
    {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : IsDivisorDisc g χ v ι μ) :
    ∃ ι' : extend A E →ₐ[E] L⸨X⸩, IsMarkedDisc g χ' w ι' (algebraMap E' L μ) := by
  classical
  choose τ hχ using hχ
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
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c • ι' (φ a)) (fun _ => zero_smul _ _),
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hι' a, arithmeticGenusEq, submoduleSystemIdentity_3]
    rfl
  have hvalImpl : ∀ (d : A →₀ E') (i : Fin n),
      ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c * algebraMap E L (χ' i a)) =
        algebraMap E' L (d.sum fun a c => c * χ (τ i) a) := by
    intro d i
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c * algebraMap E L (χ' i a)) (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c * algebraMap E L (χ' i (φ a))) (fun _ => zero_mul _),
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ i a, map_mul]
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
      exact (hvw _).2 (hLogExpIdentity (τ i))

section
variable {R L : Type} [CommRing R] [Algebra F R] [Field L] [Algebra F L] {I : Ideal R} [Module.Finite F (R ⧸ I)]

theorem finrankLeNcard {ι : Type} [Fintype ι] {χ : ι → R →ₐ[F] L} (hχ : Function.Injective χ) (h0 : ∀ i, ∀ a ∈ I, χ i a = 0) :
    Fintype.card ι ≤ finrank F (R ⧸ I) := by
  refine le_trans ?_ (card_algHom_le_finrank F (R ⧸ I) L)
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun i => Ideal.Quotient.liftₐ I (χ i) (h0 i)) fun i k h => hχ ?_
  ext a
  exact congrArg (fun φ => φ (Ideal.Quotient.mk I a)) h

theorem existsCardAlgebraicIndependent {χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L} (hχ : Function.Injective χ) (h0 : ∀ i, ∀ a ∈ I, χ i a = 0)
    {ψ : R →ₐ[F] L} (hψ : ∀ a ∈ I, ψ a = 0) : ∃ k, ψ = χ k := by
  by_contra h
  have h' : ∀ k, ψ ≠ χ k := fun k e => h ⟨k, e⟩
  have := finrankLeNcard (I := I) (χ := fun o : Option (Fin (finrank F (R ⧸ I))) => o.elim ψ χ) (by
    rintro (_ | i) (_ | k) e
    exacts [rfl, (h' k e).elim, (h' i e.symm).elim, congrArg some (hχ e)]) (by
    rintro (_ | i)
    exacts [hψ, h0 i])
  simp at this

omit [Module.Finite F (R ⧸ I)] in
theorem injectiveGtToAlgHom (M : Type) [Field M] [Algebra F M] [Algebra L M] [IsScalarTower F L M] :
    Function.Injective fun χ : R →ₐ[F] L => (IsScalarTower.toAlgHom F L M).comp χ := fun _ _ h =>
  AlgHom.ext fun a => (algebraMap L M).injective (congrArg (fun φ => φ a) h)

end

variable {E : Type} [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩}

def up (h : A' = extend A E) : A →+* A' :=
  ((toFunAlgebraMap (algebraMap F E)).comp A.val.toRingHom).codRestrict A' fun a => h.ge (algebraMapMembership_15 E a.2)

theorem algebraMapIdentity_54 (h : A' = extend A E) (a : A) : (up h a).1 = a.1.map (algebraMap F E) := rfl

section
variable {L : Type} [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

def transitionMapImpl (h : A' = extend A E) (χ : A' →ₐ[E] L) : A →ₐ[F] L :=
  ⟨(χ : A' →+* L).comp (up h), fun r => by
    have : up h (algebraMap F A r) = algebraMap E A' (algebraMap F E r) := Subtype.ext (by
      rw [algebraMapIdentity_54, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, algebraMapEqHahnSeries_3, algebraMapEqHahnSeries_3,
        HahnSeries.map_C]
      rfl)
    change χ (up h (algebraMap F A r)) = _
    rw [this, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]⟩

theorem zModIdentity_63 (h : A' = extend A E) (χ : A' →ₐ[E] L) (a : A) : transitionMapImpl h χ a = χ (up h a) := rfl

theorem injectiveTransitionMap (h : A' = extend A E) : Function.Injective (transitionMapImpl (L := L) h) := fun _ _ e =>
  AlgHom.ext_of_eq_adjoin h (by
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg (fun φ => φ ⟨a, ha⟩) e)

theorem surjectiveTransitionMap (hA : ∀ f ∈ A, f.order ≤ 0) (h : A' = extend A E) : Function.Surjective (transitionMapImpl (L := L) h) := by
  subst h
  intro ψ
  obtain ⟨χ, hχ⟩ := algebraMapIdentity_235 hA (E := E) ψ
  exact ⟨χ, AlgHom.ext hχ⟩

end

theorem finrankInProof_7 (maximalIdealEqLog : DiscFormComparison.primeAlgebraicNumbers) [NumberField F] [NumberField E] {g n : ℕ} {I : Ideal A}
    [Module.Finite F (A ⧸ I)] (e : A' = extend A E) {χ' : Fin n → A' →ₐ[E] E} {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (h0 : ∀ i, ∀ a ∈ I, χ' i (up e a) = 0) (hle : DivisorHeightLe g I h) : MarkedHeightLe g χ' (finrank F E * h) := by
  subst e
  obtain ⟨E', _, _, _, χ, μ, ν, hinj, hI, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := AdjoinRangeCondition_2.letIInProof_3 F E E'
  have hχ : ∀ i, ∃ k, ∀ a : A, algebraMap E L (χ' i ⟨_, algebraMapMembership_15 E a.2⟩) = algebraMap E' L (χ k a) := fun i => by
    obtain ⟨k, hk⟩ := existsCardAlgebraicIndependent (I := I) ((injectiveGtToAlgHom L).comp hinj) (fun k a ha => by simp [hI k a ha])
      (ψ := (IsScalarTower.toAlgHom F E L).comp (transitionMapImpl rfl (χ' i))) fun a ha => by simp [zModIdentity_63, h0 i a ha]
    exact ⟨k, fun a => congrArg (fun φ => φ a) hk⟩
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

end Arithmetic.SmoothCurve.FamilyHeightBounds
