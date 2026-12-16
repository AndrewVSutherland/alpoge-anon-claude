module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SignIdentityWittVectorCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaloisPrimeEstimates.PrimeDigitElements.Blank

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.LeUSizeLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem submoduleHA {Γ₁ Γ₂ pullInProof_22 hGt_16 : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype pullInProof_22] [Fintype hGt_16]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup pullInProof_22] [AddCommGroup hGt_16] {N : ℕ}
    (A : MixedSampleSpace → Γ₁) (B : MixedSampleSpace → Γ₂) (C : MixedSampleSpace → pullInProof_22) (unpairPair : ℕ → MixedSampleSpace → pullInProof_22) (ZcImpl : ℕ → MixedSampleSpace → hGt_16)
    (h : IsUniformLocal fun ω => (A ω, B ω, C ω, fun i : Fin N => (unpairPair i ω, ZcImpl i ω))) (j : ℕ) (hj : j < N) :
    IsUniformLocal fun ω => (A ω, B ω, unpairPair j ω, fun i : Fin 0 => (unpairPair i ω, ZcImpl i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × pullInProof_22 × (Fin N → pullInProof_22 × hGt_16) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × pullInProof_22 × (Fin 0 → pullInProof_22 × hGt_16)))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (cardEqFintypeCardCardSubtype f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.LeUSizeLeTheory

namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem unpairPairGt (j : ℕ) (hj : j < G.N) :
    IsUniformLocal fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.unpairPair j ω, fun i : Fin 0 => (G.unpairPair i ω, G.ZcImpl i ω)) :=
  LeUSizeLeTheory.submoduleHA _ G.Z G.R G.unpairPair G.ZcImpl G.valuationIdentity_2 j hj

def lawOneBound (j : ℕ) (hj : j < G.N) : BasisPrimesNeZeroData b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  neZeroInProof_15 := G.neZeroInProof_15
  neZeroInProof_16 := G.neZeroInProof_16
  π := G.π
  realInProof_12 := G.realInProof_12
  law := G.law
  oneBound_16 := G.oneBound_16
  hOneLeReal := G.hOneLeReal
  normLeHeight := G.normLeHeight
  le_u := G.le_u
  hRealBound_3 := G.hRealBound_3
  hPowDivisibility := G.hPowDivisibility
  X := G.X
  Z := G.Z
  R := G.unpairPair j
  unpairPair := G.unpairPair
  ZcImpl := G.ZcImpl
  valuationIdentity_2 := G.unpairPairGt j hj

theorem leU {k : ℕ} (hk : k < G.n) : IsUniformLocal (G.X k) :=
  EquivFunApplyValIntCastTheory.indepIffBlank G hk

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData

namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SignIdentityWittVectorCondition.lawOneBound {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof} {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition}
    {p₀ : valuationSubringInProof L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.lawOneBound j hj).SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.logBound, h.naturalInProof_6, h.hLabEqZero, h.hSubalgebraBound, h.addBound_6, h.card_le, h.hCardBound_2, h.hCardBound_4, h.expIdentityBound, h.hPowBound_12, h.size_le, h.hValuePos_8,
    h.share, h.hCardBound_6, h.hOneBound_3, h.hLogBound_6, h.hAlgebraMapBound, h.hCardBound_7, h.hAlgebraMapBound_4⟩

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
