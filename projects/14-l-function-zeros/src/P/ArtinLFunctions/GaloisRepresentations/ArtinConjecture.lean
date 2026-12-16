module

public import P.ArtinLFunctions.GaloisRepresentations.IsFrobeniusAt
public import P.ArtinLFunctions.GaloisRepresentations.ExtendedRiemannHypothesis
public import P.ArtinLFunctions.GaloisRepresentations.RegularizedArtinGRH
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExistsDifferentiableExp
public import P.ArtinLFunctions.GaloisRepresentations.ExtendedRiemannHypothesis2
public import P.ArtinLFunctions.GaloisRepresentations.GalRestrictNormalHom
public import P.ArtinLFunctions.GaloisRepresentations.IsAlgebraicIdentity
public import P.ArtinLFunctions.GaloisRepresentations.MulIdentity
public import P.ArtinLFunctions.GaloisRepresentations.HasProdGtIdeal
public import P.ArtinLFunctions.GaloisRepresentations.ExistsIsEulerFactor
public import P.ArtinLFunctions.GaloisRepresentations.KeyHeightOneSpectrum
public import P.ArtinLFunctions.GaloisRepresentations.AlgEquivRestrictNormalHom
public import P.ArtinLFunctions.ExplicitFormula.AevalIdentity
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PrimeDiscrEqCard

@[expose] public section

namespace ArtinLSeries

open NumberField

noncomputable section

theorem torsionPointsGal (hG : ArtinLSeriesCondition_13) (hH : NumberFieldDifferentiableCondition) (hZImpl : NumberFieldDifferentiableCondition_2) (hR : NumberFieldIsGaloisCondition)
    (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L)) → PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L)) :
    RegularizedArtinGRH := by
  obtain ⟨hB, hdInProof, torsionPoints_3, errInProof_14, hMI, hMC, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.isAlgebraicIdentity K L
  obtain ⟨W, _, _, _, ρ', hLamBound_4, hdim⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.characterEqFinrank (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, hdec⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, galInProof_5 M ρ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g := fun g => by
    rw [← hLamBound_4 g, hdec g]
  have hpos : ArtinLSeriesCondition_12 (galInProof_5 M ρ) := fun θ hθ => by
    have h := hdInProof Gal(M/ℚ) W ρ' θ hθ
    simp_rw [hLamBound_4] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, galInProof_5 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← hMC Gal(M/ℚ) W ρ']
    simp_rw [hLamBound_4]
  have hE : ∀ D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M), ∑ σ, D.aevalIdentity_4 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.aevalIdentity_4 γ σ).re) → ∀ γ : ℝ, StarRingEndCondition (D.aevalIdentity_4 γ) :=
    fun D h0 _ γ => D.aevalIdentity_278 (hQ M ⟨D⟩) (ZeroFreeHalfPlane.primeConditionPrimeDiscr M) h0 γ
  obtain ⟨f, hf, hfz, hfe⟩ := FiniteDimensionalSubalgebraCondition.expEqPow_2 hH hR hZImpl nhdsInProof errInProof_14 torsionPoints_3 hMI hE H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := GalIsDedekindDomainTheory.hasProdGtIdeal ρ P hP hs
  rwa [unfoldEqInProof_13 (M := M) ρ hs, hfe s hs] at h

theorem artinLSeries_61 (hG : ArtinLSeriesCondition_13) (hH : NumberFieldDifferentiableCondition) (hZImpl : NumberFieldDifferentiableCondition_2)
    (hR : NumberFieldIsGaloisCondition) (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L)) → PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L)) :
    RegularizedArtinHolomorphy := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨fun v => GalIsDedekindDomainTheory.existsIsEulerFactor ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := torsionPointsGal hG hH hZImpl hR nhdsInProof hQ K L V ρ P hP
  exact ⟨f, hf, hfe⟩

theorem artinConjecture_2 (hG : ArtinLSeriesCondition_13) (hH : NumberFieldDifferentiableCondition) (hZImpl : NumberFieldDifferentiableCondition_2)
    (hR : NumberFieldIsGaloisCondition) (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight L)) → PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L)) :
    ArtinConjectureImpl := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => GalIsDedekindDomainTheory.existsIsEulerFactor ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := torsionPointsGal hG hH hZImpl hR nhdsInProof hQ K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg⟩ := hnt
      apply hg
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

end

end ArtinLSeries
