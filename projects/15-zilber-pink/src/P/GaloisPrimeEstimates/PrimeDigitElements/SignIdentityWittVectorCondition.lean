module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.TelescopingSums.IsGaloisExp
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def toAffinePoint_7 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.submoduleInProof_18 k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 => (J (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (G.X mulZeroInProof_2.1)

def spanRange_11 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 =>
    (J (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M mulZeroInProof_2.1) (G.factorialBound mulZeroInProof_2.1 o)

structure SignIdentityWittVectorCondition (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (p₀ : valuationSubringInProof L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  logBound : w.RpowNonnegCondition c sc g
  naturalInProof_6 : p₀.1.P = G.q₀
  hLabEqZero : ∀ k < G.n, p₀.1.ι (quantitativeInProof_8 G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  hSubalgebraBound : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  addBound_6 : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  hCardBound_2 : sc.T ^ c ≤ (G.u : ℝ)
  hCardBound_4 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  expIdentityBound : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.MatrixTraceCondition : ℝ) ≤ sc.τ / 8
  hPowBound_12 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.MatrixTraceCondition : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) ≤ sc.T
  hValuePos_8 : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  hCardBound_6 : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  hOneBound_3 : 1 ≤ G₀
  hLogBound_6 : Real.log (G₀ / e₀) ≤ sc.T
  hAlgebraMapBound : 50 * w.algebraMapInProof * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  hCardBound_7 : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  hAlgebraMapBound_4 : (50 * w.algebraMapInProof * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
