module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Small

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def TowerConstantsImpl.trunc {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) (r : ℕ) : DepTauCardDepData g where
  φ := fun _ => 1
  f := fun i => min (t.finiteTypeEqSpec i) r - min (t.finiteTypeEqSpec (i + L)) r
  hOneBound_4 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

namespace PrimesSubmoduleZModTopData
variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} (L : PrimesSubmoduleZModTopData) {G₀ e₀ ε₀ : ℝ} (a : ℕ → ℕ → ℝ → ℝ≥0)

def toAffinePoint_7 (J : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  boxSum (Finset.range L.n) fun k => (J (L.n - k) k).Y (L.X k)

def spanRange_11 (J : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.M k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  boxSum (Finset.range L.n) fun k => (J (L.n - k) k).Y (submoduleInProof_2 (L.M k) (L.factorialBound k))

structure SignIdentityWittVectorCondition (L : PrimesSubmoduleZModTopData) (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {Lp : ℕ} (t : TowerConstantsImpl g Lp) (G₀ e₀ ε₀ : ℝ) :
    Prop where
  logBound : ParWidthFactorialBoundTestData c sc g
  hSubalgebraBound : ((L.q₀ : ℕ) : ℝ) ≤ sc.T
  n_eq : t.n = L.n
  addBound_6 : L.n ≤ sc.n
  card_le : (L.n : ℝ) + 2 ≤ sc.T
  logPos : Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T)
  hCardBound_2 : sc.T ^ c ≤ (L.u : ℝ)
  hCardBound_4 : 8 * ((L.n : ℝ) + 1) / L.u ≤ sc.τ
  expIdentityBound : ∀ P ∈ sc.ω.S, 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ sc.τ / 8
  hPowBound_12 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
  size_le : ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T
  hValuePos_8 : 0 < e₀
  share : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10
  hCardBound_6 : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e
  hOneBound_3 : 1 ≤ G₀
  hLogBound_6 : Real.log (G₀ / e₀) ≤ sc.T
  hAlgebraMapBound : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
