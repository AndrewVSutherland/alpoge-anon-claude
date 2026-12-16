import P.ArithmeticHyperbolicity.ModelsAndBlowups.CoordBlowupChartRingNonZeroCondition

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem subschemeEqLimits {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    {A A' : Subalgebra k K} (hABound_3 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hABound_3).toRingHom) ≫ ι)
    {W : X'.Opens} (hWa : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : CoordBlowupChartRingNonZeroCondition π ι am l W hW) :
    ∃ ρ : Spec Γ(X', W) ⟶ Spec (CommRingCat.of A'), ρ ≫ ι' = hWa.fromSpec := by
  classical
  set θ : A →+* Γ(X', W) := (coordBlowupChartRing π ι W hW).hom with eNNRealOfReal_14
  obtain ⟨hnz, hdivImpl⟩ := hC
  have hmem : ∀ m, u m * (am l : K) ∈ A := fun m => by rw [hua m]; exact (am m).2
  have hs : ∀ m, ∃ s : Γ(X', W), θ (am m) = θ (am l) * s := fun m => hdivImpl m
  choose s hs using hs
  obtain ⟨ψ, hψ⟩ := subalgebraIdentity_11 hABound_3 u hu (am l) (by exact_mod_cast ha) hmem hgen θ
    hnz s (fun m => by
      have : (⟨u m * (am l : K), hmem m⟩ : A) = am m := Subtype.ext (hua m)
      rw [this, hs m, mul_comm])
  refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
  have hg : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap (hWa.fromSpec ≫ π)) := by
    rw [← specEqFromSpec_2 π ι W hWa hW]
    refine isLocallyGeneratedByNonZeroDivisor_4 J _ (θ (am l)) hnz ?_
    rw [show coordBlowupChartRing π ι W hW = CommRingCat.ofHom θ from rfl, specIdentity_13, hJImpl,
      Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hdivImpl m)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨l, rfl⟩
  refine uniqueEq hπ hg ?_ rfl
  rw [Category.assoc, hι', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  exact specEqFromSpec_2 π ι W hWa hW

theorem baseIdentity_7 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    {A A' : Subalgebra k K} (hABound_3 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hABound_3).toRingHom) ≫ ι)
    {W : X'.Opens} (hWa : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : CoordBlowupChartRingNonZeroCondition π ι am l W hW) {x' : X'} (hx : x' ∈ W) : ∃ q, ι'.base q = x' := by
  obtain ⟨ρ, hρ⟩ := subschemeEqLimits hπ hABound_3 hJImpl u hu l hua hgen ha hι' hWa hW hC
  have hx' : x' ∈ Set.range hWa.fromSpec.base := by rw [hWa.range_fromSpec]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨ρ.base y, by rw [← hρ]; rfl⟩

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
