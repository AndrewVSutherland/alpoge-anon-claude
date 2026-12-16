module

public import P.ArtinLFunctions.GaloisRepresentations.IsFrobeniusAt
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

@[expose] public section

namespace ArtinLSeries

open NumberField

noncomputable section

theorem unfoldEqInProof_13 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] [IsGalois ℚ M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries_6 (isCyclotomicExtensionGalEquivZMod ρ) s = artinLSeries_6 (K := ℚ) (galInProof_5 M ρ) s := by
  unfold galInProof_5
  rw [GalIsDedekindDomainTheory.keyHeightOneSpectrum _ hs]
  unfold artinLSeries_6 idealAbsNorm_4
  congr 1
  funext vj
  rw [GalIsDedekindDomainTheory.algEquivRestrictNormalHom (isCyclotomicExtensionGalEquivZMod ρ) vj.1 (vj.2 + 1) (by omega)]

theorem cardGal (hG : ArtinLSeriesCondition_13) (hH : NumberFieldDifferentiableCondition) (hZImpl : NumberFieldDifferentiableCondition_2)
    (hR : NumberFieldIsGaloisCondition) (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) : NumberFieldIsGaloisCondition_32 := by
  obtain ⟨hB, -, -, errInProof_14, hMI, hMC, hInv, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.isAlgebraicIdentity K L
  obtain ⟨W, _, _, _, ρ', hLamBound_4, hdim⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.characterEqFinrank (M := M) hI ρ
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, galInProof_5 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← hMC Gal(M/ℚ) W ρ']
    simp_rw [hLamBound_4]
  have hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ AevalMatrixCondition_2 matrixInProof_2 : ℕ,
      (galInProof_5 M ρ 1 + galInProof_5 M ρ τ) / 2 = AevalMatrixCondition_2 ∧
      (galInProof_5 M ρ 1 - galInProof_5 M ρ τ) / 2 = matrixInProof_2 ∧ Module.finrank ℂ ρ.invariants ≤ AevalMatrixCondition_2 := by
    intro τ hτ
    obtain ⟨a, b, h1, h2, h3⟩ := hInv Gal(M/ℚ) W ρ' τ hτ
    refine ⟨a, b, ?_, ?_, hdim ▸ h3⟩
    · rw [← hLamBound_4, ← hLamBound_4, h1, h2]
      ring
    · rw [← hLamBound_4, ← hLamBound_4, h1, h2]
      ring
  by_cases h1 : Module.finrank ℂ V = 1
  · obtain ⟨ψ, hψ⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.galIdentity_6 (M := M) ρ h1
    obtain ⟨f, g, hf, hg, hg0, hgzImpl, hfz, hfe, hg1⟩ :=
      FiniteDimensionalSubalgebraCondition.existsDifferentiableExp hH hR hZImpl nhdsInProof errInProof_14 hMI (ι := Unit) (fun _ => subgroupGal K M) (fun _ => ψ)
        (fun _ => 1) (galInProof_5 M ρ) (fun x => by simp [hψ x]) _ hm hN
    refine ⟨f, g, hf, hg, hg0, hgzImpl, hfz, fun s hs => ?_, fun _ => hg1 fun _ => zero_le_one⟩
    have h := GalIsDedekindDomainTheory.hasProdGtIdeal ρ P hP hs
    rwa [unfoldEqInProof_13 (M := M) ρ hs, hfe s hs] at h
  · obtain ⟨ι, _, H, ψ, n, hdec⟩ := hB Gal(M/ℚ) W ρ'
    have hχ : ∀ g, galInProof_5 M ρ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g := fun g => by
      rw [← hLamBound_4 g, hdec g]
    obtain ⟨f, g, hf, hg, hg0, hgzImpl, hfz, hfe, -⟩ :=
      FiniteDimensionalSubalgebraCondition.existsDifferentiableExp hH hR hZImpl nhdsInProof errInProof_14 hMI H ψ n _ hχ _ hm hN
    refine ⟨f, g, hf, hg, hg0, hgzImpl, hfz, fun s hs => ?_, fun h => absurd h h1⟩
    have h := GalIsDedekindDomainTheory.hasProdGtIdeal ρ P hP hs
    rwa [unfoldEqInProof_13 (M := M) ρ hs, hfe s hs] at h

theorem extendedRiemannHypothesis_2 (hZImpl : NumberFieldDifferentiableCondition_2) (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) : NumberFieldDifferentiableCondition_3 :=
  FiniteDimensionalSubalgebraCondition.extendedRiemannHypothesis hZImpl nhdsInProof

end

end ArtinLSeries
