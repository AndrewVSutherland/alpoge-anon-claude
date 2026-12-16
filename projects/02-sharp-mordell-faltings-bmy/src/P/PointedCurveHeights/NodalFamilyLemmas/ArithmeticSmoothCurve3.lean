import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



theorem subEqZeroMapSubEq_2 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type}
    [Field Ω] {ℓ : (∀ k, L k) →+* Ω} (hℓ : SurjectiveCondition 𝒰 ℓ) {u v : ∀ k, L k}
    (h : ∀ᶠ k in 𝒰, u k = v k) :
    ℓ u = ℓ v := by
  rw [← sub_eq_zero, ← map_sub]
  exact (hℓ.2 _).2 (h.mono fun k hk => by simp [hk])

open CategoryTheory AlgebraicGeometry in
theorem basicOpenEqPresheaf_2 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (hg : genericPoint X ∈ U) {f : X.functionField} (hf : f ∈ localRing x) :
    ∃ a b : Γ(X, U), x ∈ X.basicOpen b ∧
      f * X.presheaf.germ U _ hg b = X.presheaf.germ U _ hg a := by
  obtain ⟨s, rfl⟩ := RingHom.mem_range.mp hf
  let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have hL := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl s
  refine ⟨a, m, ?_, ?_⟩
  · rw [X.mem_basicOpen m x hx]
    exact IsLocalization.map_units (X.presheaf.stalk x) m
  · have := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hm
    rw [map_mul] at this
    convert this using 2 <;> exact (X.presheaf.germ_stalkSpecializes_apply hx _ _).symm

open CategoryTheory AlgebraicGeometry in
theorem iffBasicOpenLeHunit (presheafInProof_2 : SchemeIsIntegralCondition_3) (hVMemL : DerivationValuationCondition) {X : Scheme.{0}} [IsIntegral X]
    {U : X.Opens} (hg : genericPoint X ∈ U) {L : Type} [Field L] (p : Spec (.of L) ⟶ X)
    (ψ : Γ(X, U) →+* L) (hψ : ∀ a, SchemeStalkClosedPointToCondition p a (ψ a)) {f : X.functionField} {a b : Γ(X, U)}
    (hb : comapAlgebraMap p ∈ X.basicOpen b)
    (hf : f * X.presheaf.germ U _ hg b = X.presheaf.germ U _ hg a) :
    ψ b ≠ 0 ∧ ∀ z, Value p f z ↔ z = ψ a / ψ b := by
  have hpU : comapAlgebraMap p ∈ U := X.basicOpen_le b hb
  obtain ⟨⟨φ, incInProof, hRingHomEqBy⟩, hsecImpl, -⟩ := hVMemL X L p
  obtain ⟨ha, hφa⟩ := (incInProof _ _).1 ((hsecImpl U hg a _ hpU).2 (hψ a))
  obtain ⟨hbmImpl, startInProof⟩ := (incInProof _ _).1 ((hsecImpl U hg b _ hpU).2 (hψ b))
  have hunit : IsUnitAt (comapAlgebraMap p) (X.presheaf.germ U _ hg b) :=
    (((presheafInProof_2 X).2.2 U hg b _ hpU).2).2 hb
  have hfe : f = X.presheaf.germ U _ hg a / X.presheaf.germ U _ hg b := (eq_div_iff hunit.1).2 hf
  have hfm : f ∈ localRing (comapAlgebraMap p) := by
    rw [hfe, div_eq_mul_inv]; exact mul_mem ha hunit.2.2
  have hb0Impl : ψ b ≠ 0 := startInProof ▸ (hRingHomEqBy _).2 hunit
  have hmul : φ ⟨f, hfm⟩ * ψ b = ψ a := by
    rw [← hφa, ← startInProof, ← map_mul]; congr 1; exact Subtype.ext hf
  refine ⟨hb0Impl, fun z => ⟨fun h => ?_, fun h => (incInProof _ _).2 ⟨hfm, ?_⟩⟩⟩
  · obtain ⟨_, rfl⟩ := (incInProof _ _).1 h
    exact (eq_div_iff hb0Impl).2 hmul
  · rw [h]; exact (eq_div_iff hb0Impl).2 hmul

open CategoryTheory AlgebraicGeometry in
theorem opensIsAffineOpen_3 : ArithmeticSmoothCurveCondition_74 := by
  classical
  intro _ presheafInProof_2 hVMemL hSLImpl X _ _ 𝒰 L _ Ω _ ℓ p hℓ
  obtain ⟨U, hU, hpU⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ ∀ᶠ k in 𝒰, comapAlgebraMap (p k) ∈ U := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => (U : X.Opens).isOpen)
      (fun x _ => by
        obtain ⟨U, hU, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
          (show x ∈ (⊤ : X.Opens) from trivial)
        exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩)
    have : (⋃ i ∈ (t : Set X.affineOpens), {k | comapAlgebraMap (p k) ∈ (i : X.Opens)}) ∈ 𝒰 :=
      Filter.univ_mem' fun k => by simpa using ht (Set.mem_univ (comapAlgebraMap (p k)))
    obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).1 this
    exact ⟨i, i.2, hi⟩
  choose ψ hψ using fun k (hk : comapAlgebraMap (p k) ∈ U) => ((hSLImpl X U (L k)).1 (p k)).1 hk
  let Ψ : Γ(X, U) → ∀ k, L k := fun g k => if hk : comapAlgebraMap (p k) ∈ U then ψ k hk g else 0
  have hΨ : ∀ g k (hk : comapAlgebraMap (p k) ∈ U), Ψ g k = ψ k hk g := fun g k hk => by simp [Ψ, hk]
  let φ : Γ(X, U) →+* Ω :=
    { toFun := fun g => ℓ (Ψ g)
      map_one' := by
        rw [← map_one ℓ]
        exact subEqZeroMapSubEq_2 hℓ (hpU.mono fun k hk => by simp only [hΨ _ k hk, map_one]; rfl)
      map_mul' := fun a b => by
        rw [← map_mul ℓ]
        exact subEqZeroMapSubEq_2 hℓ (hpU.mono fun k hk => by
          simp only [Pi.mul_apply, hΨ _ k hk, map_mul])
      map_zero' := by
        rw [← map_zero ℓ]
        exact subEqZeroMapSubEq_2 hℓ (hpU.mono fun k hk => by simp only [hΨ _ k hk, map_zero]; rfl)
      map_add' := fun a b => by
        rw [← map_add ℓ]
        exact subEqZeroMapSubEq_2 hℓ (hpU.mono fun k hk => by
          simp only [Pi.add_apply, hΨ _ k hk, map_add]) }
  obtain ⟨q, hq, -⟩ := (hSLImpl X U Ω).2 hU φ
  have hLogLeU : comapAlgebraMap q ∈ U := (hq 1).1
  obtain ⟨χ, hχ⟩ := ((hSLImpl X U Ω).1 q).1 hLogLeU
  have hχφ : ∀ g, χ g = φ g := fun g => ((hχ g).1 _).1 (hq g)
  have hlim : ∀ g, φ g ≠ 0 → ∀ᶠ k in 𝒰, ∃ hk : comapAlgebraMap (p k) ∈ U, ψ k hk g ≠ 0 := by
    intro g hg
    have h1 : ¬ ∀ᶠ k in 𝒰, Ψ g k = 0 := fun h => hg ((hℓ.2 _).2 h)
    rw [← Ultrafilter.eventually_not] at h1
    exact (h1.and hpU).mono fun k ⟨h2, hk⟩ => ⟨hk, by rwa [← hΨ g k hk]⟩
  refine ⟨q, fun V hV => ?_, fun f z hfz => ?_⟩
  · obtain ⟨g, hgV, hEvalIdeal⟩ := hU.exists_basicOpen_le ⟨comapAlgebraMap q, hV⟩ hLogLeU
    have hg0 : φ g ≠ 0 := by rw [← hχφ]; exact (hχ g).2.2 hEvalIdeal
    exact (hlim g hg0).mono fun k ⟨hk, hNeInProof⟩ => hgV ((hψ k hk g).2.1 hNeInProof)
  · have hg : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨comapAlgebraMap q, trivial, hLogLeU⟩
    obtain ⟨s, hs, -⟩ := id hfz
    obtain ⟨a, b, hqb, hab⟩ := basicOpenEqPresheaf_2 hU hLogLeU hg ⟨s, hs⟩
    have hqv := iffBasicOpenLeHunit presheafInProof_2 hVMemL hg q φ hq hqb hab
    have hz : z = φ a / φ b := (hqv.2 z).1 hfz
    refine ⟨fun k => Ψ a k / Ψ b k, ?_, ?_⟩
    · rw [hz, eq_div_iff hqv.1]
      show ℓ _ * ℓ (Ψ b) = ℓ (Ψ a)
      rw [← map_mul]
      refine subEqZeroMapSubEq_2 hℓ ((hlim b hqv.1).mono fun k ⟨hk, hNeInProof⟩ => ?_)
      simp only [Pi.mul_apply, hΨ _ k hk]
      exact div_mul_cancel₀ _ hNeInProof
    · refine (hlim b hqv.1).mono fun k ⟨hk, hNeInProof⟩ => ?_
      simp only [hΨ _ k hk]
      exact ((iffBasicOpenLeHunit presheafInProof_2 hVMemL hg (p k) (ψ k hk)
        (fun g => ((hψ k hk g).1 _).2 rfl) ((hψ k hk b).2.1 hNeInProof) hab).2 _).2 rfl

theorem arithmeticSmoothCurve_10 : ArithmeticSmoothCurveCondition_74 := opensIsAffineOpen_3

end Arithmetic.SmoothCurve.NodalFamilyLemmas
