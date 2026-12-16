module
public import P.SmallPlaneModels.WittVectorCoeffs.SizeCondition
public import P.SmallPlaneModels.ChartEquations.FinrankIdentity
public import P.SmallPlaneModels.WittVectorCoeffs.MvPolynomialLeSupport
public import P.SmallPlaneModels.WittVectorCoeffs.RingHomEqIdeal
public import P.SmallPlaneModels.WittVectorCoeffs.FractionRingEquiv

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain IntermediateField Module

def NumberFieldHeightOneSpectrum_70 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ g →
    ∃ T : Finset (MvPolynomial (Fin 2) F),
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
        [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
        Algebra.IsPushout F K (AlgebraicClosure F) L → AlgebraicFunctionFields.V.submoduleInProof_4 (AlgebraicClosure F) L →
        AlgebraicFunctionFields.V.genusImpl (AlgebraicClosure F) L = g → (∀ l ∉ S, SpaceDetIdentityCondition K (AlgebraicClosure F) L l) →
          ∃ G ∈ T, Irreducible G ∧ Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G}))

theorem existsTranscendental_3 {F K k L σ : Type} [Field F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L]
    [IsScalarTower F k L] [Algebra.IsPushout F K k L] [AlgebraicFunctionFields.V.submoduleInProof_4 k L] {z : σ → K}
    (hz : adjoin F (Set.range z) = ⊤) : ∃ i, Transcendental F (z i) := by
  by_contra! h
  have htop := adjoinEqTop_9 k L hz
  have hle : adjoin k (algebraMap K L '' Set.range z) ≤ algebraicClosure k L := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (((not_not.mp (h i)).algebraMap (A := L)).tower_top k)
  obtain ⟨t, ht, -⟩ := AlgebraicFunctionFields.V.submoduleInProof_4.ex (k := k) (F := L)
  have hmem : t ∈ algebraicClosure k L := hle (htop ▸ mem_top)
  exact ht (mem_algebraicClosure_iff.mp hmem)

theorem finrankLogIdeal (h : ArithmeticCondition_180) : NumberFieldHeightOneSpectrum_70 := by
  intro F _ _ g S hg
  obtain ⟨A, hA⟩ := h g (finrank ℚ F) hg
  refine ⟨(mvPolynomialLeSupport_5 F (8 * g - 8) (A * conductorSize F S)).toFinset, ?_⟩
  intro K L _ _ _ _ _ _ _ _ hp hf hgen hS
  obtain ⟨z, G, hz, hG, h0, hd, hh⟩ := hA F rfl K L hp hf hgen S hS
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨hd, hh⟩, hG, fractionRingEquiv hz ?_⟩
  exact ringHomEqIdeal_2
    (existsTranscendental_3 (k := AlgebraicClosure F) (L := L) hz) hG h0

theorem sizeCondition (h : IdealMvPolynomialCondition_17) : NumberFieldHeightOneSpectrum_70 :=
  finrankLogIdeal (sizeCondition_4 h)

end Arithmetic.CurveReduction
