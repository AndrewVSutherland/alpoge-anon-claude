module
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleExpIdentityCondition
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
namespace ArtinLSeries.SubTranscendentalCondition.PiCongrLeftMapUnivEquivTheory_2

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem hXSubmoduleIndep_2 {w : PairMemDomUpperData L} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {sc : UltrafilterTendstoAtTopRepData} {q : τ → ℕ} [∀ β, NeZero (q β)] {a : τ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ β, w.MulSemiringActionCarrier sc (q β) (a β)) {R D ε : ℝ} (h : SubmoduleExpIdentityCondition_2 w (fun α => J (e α)) R D ε) :
    SubmoduleExpIdentityCondition_2 w J R D ε := by
  classical
  intro X hX
  have hX' : IsUniformLocal fun o (α : σ) => X (e α) o :=
    submoduleIndep hX (Equiv.piCongrLeft' (fun β => expIdentity w.D (q β)) e.symm)
  have hArtinLSeriesIdentity_3 : w.spanUniv_8 J X = w.spanUniv_8 (fun α => J (e α)) (fun α => X (e α)) := by
    have : w.W.IsDense := w.toExt.isDense
    obtain ⟨hXLeExp, hXI⟩ := (iffCardSubmoduleIndep (E := X)).mp hX
    have hcen := PairMemDomUpperData.submoduleMatrixGtSpanUniv_2 w J X hXLeExp
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hXI (x := fun β => w.pderivIdentity (J β) (X β))
      fun β => ⟨(hcen.1 β).2, (hcen.1 β).1⟩
    have hmapImpl := spanIdentity_68 hK e.toEmbedding Finset.univ
      (u := fun β => w.pderivIdentity (J β) (X β)) fun i _ => hmem i
    rw [Finset.map_univ_equiv] at hmapImpl
    unfold PairMemDomUpperData.spanUniv_8
    exact hmapImpl
  rw [hArtinLSeriesIdentity_3, ← Fintype.card_congr e]
  exact h _ hX'

end ArtinLSeries.SubTranscendentalCondition.PiCongrLeftMapUnivEquivTheory_2
