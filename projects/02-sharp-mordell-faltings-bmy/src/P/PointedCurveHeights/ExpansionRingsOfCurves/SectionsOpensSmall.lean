import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace sectionsOpens

open AlgebraicGeometry CategoryTheory

theorem valuationIffAsIdeal_3 {K : Type} [Field K] (P : ValuationSubring K) {v : K} (hvImpl : v ∈ P)
    (hinv : v ≠ 0 → v⁻¹ ∉ P) : P.valuation v < 1 := by
  by_cases h0 : v = 0
  · subst h0; simp
  rcases lt_or_eq_of_le ((P.valuation_le_one_iff v).2 hvImpl) with h | h
  · exact h
  · exfalso; apply hinv h0
    rw [← P.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuationEqOne_11 {K : Type} [Field K] (P : ValuationSubring K) {v : K} (hvImpl : v ∈ P)
    (hinv : v⁻¹ ∈ P) (h0 : v ≠ 0) : P.valuation v = 1 := by
  have hu : IsUnit (⟨v, hvImpl⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨v⁻¹, hinv⟩ : P) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (P.valuation_eq_one_iff _).1 hu

def small {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K)
    (T : Set (ValuationSubring K)) : Ideal B where
  carrier := {f | ∀ P ∈ T, (B : Set K) ⊆ P → P.valuation f.1 < 1}
  add_mem' {a b} ha hb P hP castInProof_95 := by
    show P.valuation (a.1 + b.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt (ha P hP castInProof_95) (hb P hP castInProof_95))
  zero_mem' P _ _ := by simp
  smul_mem' c a ha P hP castInProof_95 := by
    show P.valuation (c.1 * a.1) < 1
    have h1 : P.valuation c.1 ≤ 1 := (P.valuation_le_one_iff _).2 (castInProof_95 c.2)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1) (ha P hP castInProof_95)

theorem presheafMemIsLocalRing {X Z : Scheme.{0}} (z : Z ⟶ X) (U : X.Opens) (w : Z) (hw : z w ∈ U)
    (a : Γ(X, U)) (ha : z.app U a = 0) :
    X.presheaf.germ U (z w) hw a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (z w)) := by
  intro hu
  have := hu.map (z.stalkMap w).hom
  rw [Scheme.Hom.germ_stalkMap_apply, ha, map_zero] at this
  exact not_isUnit_zero this

theorem evalNeZero_2 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x : X} (h : x ∈ U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, h⟩

theorem coeffMemE {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}} [IsIntegral X]
    (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hBUImpl : (B : Set K) = e '' specialisesLeLogHeight U) {s : X.functionField} (hs : s ∈ specialisesLeLogHeight U) :
    e s ∈ B := by
  show e s ∈ (B : Set K)
  rw [hBUImpl]
  exact ⟨s, hs, rfl⟩

theorem xIdentity_200 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R))
    [IsProper t] (hC : AlgebraMapCondition_3) (hS : PrimeSubfieldCondition_3) {U : X.Opens} (hU : IsAffineOpen U)
    (hg : genericPoint X ∈ U) (W : ValuationSubring X.functionField) (hW : specialisesLeLogHeight U ⊆ W) :
    ∃ x ∈ U, DominatesImpl W (localRing x) ∧ ∀ x', DominatesImpl W (localRing x') → x' = x := by
  obtain ⟨x, hxU, hx⟩ := ((hS R X t U hg).2.2 hU).2 W hW
  obtain ⟨x0, -, hu⟩ := hC R X t W (fun a => hW ((hS R X t U hg).1 a))
  exact ⟨x, hxU, hx, fun x' h' => (hu x' h').trans (hu x hx).symm⟩

theorem dominatesComap {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K)
    (P : ValuationSubring K) (y : X) (hP : (P : Set K) = e '' localRing y) :
    DominatesImpl (P.comap e.toRingHom) (localRing y) := by
  have h1 : ∀ f, f ∈ P.comap e.toRingHom ↔ f ∈ localRing y := by
    intro f
    rw [ValuationSubring.mem_comap]
    show e f ∈ (P : Set K) ↔ _
    rw [hP]
    exact ⟨fun ⟨g, hg, hgf⟩ => e.injective hgf ▸ hg, fun h => ⟨f, h, rfl⟩⟩
  refine ⟨fun f hf => (h1 f).2 hf, fun f hf hvImpl => (h1 _).1 ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hvImpl, inv_one]

theorem valuationIdentity_20 {R K : Type} [CommRing R] [Field K] [Algebra R K] {X Z : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
    (e : X.functionField ≃+* K) (he : ∀ a, e (constants t a) = algebraMap R K a) (hC : AlgebraMapCondition_3)
    (hS : PrimeSubfieldCondition_3) {U : X.Opens} (hU : IsAffineOpen U) (hg : genericPoint X ∈ U)
    (B : Subalgebra R K) (hBUImpl : (B : Set K) = e '' specialisesLeLogHeight U) :
    Algebra.FormallyUnramified R
      (B ⧸ small B {P | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing y}) := by
  set T := {P : ValuationSubring K | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing y}
  have hV : IsAffineOpen (z ⁻¹ᵁ U) := hU.preimage z
  let φ : R →+* Γ(X, U) :=
    (t.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let ψ : Γ(X, U) →+* Γ(Z, z ⁻¹ᵁ U) := (z.app U).hom
  have hψ : Function.Surjective ψ := z.app_surjective U hU
  have hfu : (ψ.comp φ).FormallyUnramified := by
    have h1 := Etale.etale_appLE (z ≫ t) (isAffineOpen_top (Spec (.of R))) hV
      (fun _ _ => trivial)
    have h2 : ψ.comp (t.appLE ⊤ U (fun _ _ => trivial)).hom =
        ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE z t ⊤ U (z ⁻¹ᵁ U) (fun _ _ => trivial) le_rfl,
        Scheme.Hom.appLE_eq_app]
      rfl
    have h3 : ψ.comp φ = ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom := by
      rw [← h2]; rfl
    rw [h3]
    refine RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective ?_)
      h1.formallyUnramified
    exact Function.RightInverse.surjective (g := (Scheme.ΓSpecIso (.of R)).hom.hom)
      (fun x => by simp)
  let α : Γ(X, U) →+* B := (e.toRingHom.comp (X.presheaf.germ U _ hg).hom).codRestrict B
    (fun a => coeffMemE e hBUImpl ⟨hg, a, rfl⟩)
  have hα : Function.Surjective α := by
    rintro ⟨b, hb⟩
    have : b ∈ e '' specialisesLeLogHeight U := by rw [← hBUImpl]; exact hb
    obtain ⟨s, ⟨h, a, rfl⟩, rfl⟩ := this
    exact ⟨a, rfl⟩
  have hkerImpl : RingHom.ker ψ ≤ RingHom.ker ((Ideal.Quotient.mk (small B T)).comp α) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rintro P ⟨_, ⟨w, rfl⟩, hP⟩ castInProof_95
    have hW : specialisesLeLogHeight U ⊆ P.comap e.toRingHom := fun s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]; exact castInProof_95 (coeffMemE e hBUImpl hs)
    obtain ⟨x, hxU, -, hu⟩ := xIdentity_200 t hC hS hU hg _ hW
    have hy : z w ∈ U := (hu _ (dominatesComap e P _ hP)) ▸ hxU
    have hm := presheafMemIsLocalRing z U w hy a ha
    set s := X.presheaf.germ U (z w) hy a
    have : Nonempty U := ⟨⟨_, hg⟩⟩
    have hs : e (algebraMap _ X.functionField s) = (α a).1 := by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X hy a]
      rfl
    rw [← hs]
    apply valuationIffAsIdeal_3
    · show _ ∈ (P : Set K)
      rw [hP]
      exact ⟨_, RingHom.mem_range.2 ⟨s, rfl⟩, rfl⟩
    · intro h0 hviImpl
      have : (e (algebraMap _ X.functionField s))⁻¹ ∈ (P : Set K) := hviImpl
      rw [hP] at this
      obtain ⟨g, hg', hgeImpl⟩ := this
      obtain ⟨s', rfl⟩ := RingHom.mem_range.1 hg'
      have h1 : algebraMap (X.presheaf.stalk (z w)) X.functionField (s * s') =
          algebraMap (X.presheaf.stalk (z w)) X.functionField 1 := by
        apply e.injective
        rw [map_mul, map_mul, hgeImpl, map_one, map_one, mul_inv_cancel₀ h0]
      have h2 := IsFractionRing.injective (X.presheaf.stalk (z w)) X.functionField h1
      exact (IsLocalRing.mem_maximalIdeal _).1 hm (IsUnit.of_mul_eq_one s' h2)
  let g := ψ.liftOfSurjective hψ ⟨(Ideal.Quotient.mk (small B T)).comp α, hkerImpl⟩
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := hα b
    exact ⟨ψ a, by simp [g, RingHom.liftOfSurjective_comp_apply]⟩
  have key : g.comp (ψ.comp φ) = algebraMap R (B ⧸ small B T) := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    simp only [g, RingHom.liftOfSurjective_comp_apply]
    rw [← Ideal.Quotient.mk_algebraMap, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    show e (X.presheaf.germ U _ hg (φ r)) = algebraMap R K r
    rw [← he]
    congr 1
    simp only [φ, constants, Scheme.Hom.appLE, RingHom.comp_apply, CommRingCat.hom_comp]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  rw [← RingHom.formallyUnramified_algebraMap, ← key]
  exact RingHom.FormallyUnramified.comp hfu (RingHom.FormallyUnramified.of_surjective hgs)

end sectionsOpens

theorem sectionsOpens : GenusConditionCondition_21 := by
  intro hB R K _ _ _ X Z _ t _ _ z _ _ e he
  classical
  have hS := hB.sections' R X t
  have hE := hB.etaleChart R K X t e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ genericPoint X ∈ U ∧
    (c.1 : Set K) = e '' specialisesLeLogHeight U ∧ CommGroupTopologicalSpaceOpenData c.1 c.2}, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro c ⟨U, -, -, -, h⟩
    exact h
  · intro W hW
    obtain ⟨x, hx, -⟩ := hB.valuationLtOne_25 R X t (W.comap e.toRingHom) (fun a => by
      rw [ValuationSubring.mem_comap]
      show e _ ∈ W
      rw [he]
      exact hW a)
    obtain ⟨U, B, y, hxU, hU, hBUImpl, hch⟩ := hE x
    have hg := sectionsOpens.evalNeZero_2 hxU
    refine ⟨(B, y), ⟨U, hU, hg, hBUImpl, hch⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' specialisesLeLogHeight U := by rw [← hBUImpl]; exact hb
    obtain ⟨s, hs, rfl⟩ := hb'
    have h1 := hx.1 (((hS U hg).2.1 s).1 hs x hxU)
    rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
    exact h1
  · intro W c hc c' hc' hcWImpl hcW' b hb
    obtain ⟨U, hU, hg, hBUImpl, -⟩ := hc
    obtain ⟨U', hU', hg', hHUHg, -⟩ := hc'
    have sub : ∀ {V : X.Opens} {B : Subalgebra R K}, (B : Set K) = e '' specialisesLeLogHeight V →
        (B : Set K) ⊆ W → specialisesLeLogHeight V ⊆ W.comap e.toRingHom := fun hbasisInProof hBMemW s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]
      exact hBMemW (sectionsOpens.coeffMemE e hbasisInProof hs)
    obtain ⟨x, hxU, hx, -⟩ :=
      sectionsOpens.xIdentity_200 t hB.valuationLtOne_25 hB.sections' hU hg _ (sub hBUImpl hcWImpl)
    obtain ⟨x', hxUImpl, hx', hu'⟩ :=
      sectionsOpens.xIdentity_200 t hB.valuationLtOne_25 hB.sections' hU' hg' _ (sub hHUHg hcW')
    have hHuIdentity_4 : x ∈ U' := (hu' x hx) ▸ hxUImpl
    have hb2 : b ∈ e '' specialisesLeLogHeight U' := by rw [← hHUHg]; exact hb
    obtain ⟨s', hs', rfl⟩ := hb2
    have hHgIdentity_4 := ((hS U' hg').2.1 s').1 hs' x hHuIdentity_4
    obtain ⟨s, hs, hs0, hsi, hss⟩ := ((hS U hg).2.2 hU).1 x hxU s' hHgIdentity_4
    refine ⟨e s, sectionsOpens.coeffMemE e hBUImpl hs, ?_, ?_⟩
    · apply sectionsOpens.valuationEqOne_11
      · exact hcWImpl (sectionsOpens.coeffMemE e hBUImpl hs)
      · have h1 := hx.1 hsi
        rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
        simpa using h1
      · simpa using hs0
    · rw [← map_mul]
      exact sectionsOpens.coeffMemE e hBUImpl hss
  · rintro c ⟨U, hU, hg, hBUImpl, -⟩
    exact ⟨sectionsOpens.small c.1 _, fun f hf P hP hcP => hf P hP hcP,
      sectionsOpens.valuationIdentity_20 t z e he hB.valuationLtOne_25 hB.sections' hU hg c.1 hBUImpl⟩

end Arithmetic.SmoothCurve
