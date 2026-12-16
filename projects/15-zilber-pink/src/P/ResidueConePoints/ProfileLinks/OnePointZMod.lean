module
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.PrimeDigitModels.DigitModelConstruction.ZModOnePoint
public import P.PrimeDigitModels.DigitModelConstruction.Shift
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime]

def onePointZMod_32 (n : ℕ) : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, (s.val : ZMod (p ^ n)); 0, 1]

theorem isUnitInProof_22 (n : ℕ) (v : OnePoint (ZMod p)) : IsUnit (onePointZMod_32 n v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases v with
  | infty => simp [onePointZMod_32, Matrix.det_fin_two_of]
  | coe s => simp [onePointZMod_32, Matrix.det_fin_two_of]

theorem inftyEq_4 {n : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    natDegreeNeEval (onePointZMod_32 n v 0) ![E₁, E₂] = onePointZMod E₁ E₂ v := by
  rw [ConjMetricSpaceTheory.addIdentity_107]
  cases v with
  | infty => funext ω; simp [onePointZMod_32, onePointZMod]
  | coe s => funext ω; simp [onePointZMod_32, onePointZMod]

theorem inftyEq_3 {n : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    natDegreeNeEval (onePointZMod_32 n v 1) ![E₁, E₂] = onePointZMod_2 E₁ E₂ v := by
  rw [ConjMetricSpaceTheory.addIdentity_107]
  cases v with
  | infty => funext ω; simp [onePointZMod_32, onePointZMod_2]
  | coe s => funext ω; simp [onePointZMod_32, onePointZMod_2]

theorem zModEqOne_6 {n : ℕ} (hn : 1 ≤ n) : digitAt p 0 (1 : ZMod (p ^ n)) = 1 := by
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  simp [digitAt, ZMod.val_one]

theorem zModEqS_2 {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : digitAt p 0 ((s.val : ℕ) : ZMod (p ^ n)) = s := by
  have hlt : s.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt s) (Nat.le_self_pow (by omega) p)
  unfold digitAt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem zModEqZero_3 {n : ℕ} : digitAt p 0 (0 : ZMod (p ^ n)) = 0 := by
  simp [digitAt]

theorem zModEqS {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : digitAt p 0 (s.cast : ZMod (p ^ n)) = s := by
  rw [← ZMod.natCast_val]
  exact zModEqS_2 hn s

theorem submoduleZModEqZMod_2 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    submoduleZMod_14 i (onePointZMod_32 n v 0) ![E₁, E₂] = onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [submoduleZMod_14, natDegreeNeEval, onePointZMod_32, onePointZMod, Fin.sum_univ_two, zModEqOne_6 hn, zModEqS hn, zModEqZero_3]
  | coe s => simp [submoduleZMod_14, natDegreeNeEval, onePointZMod_32, onePointZMod, Fin.sum_univ_two, zModEqOne_6 hn, zModEqS hn, zModEqZero_3]

theorem submoduleZModEqZMod_3 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    submoduleZMod_14 i (onePointZMod_32 n v 1) ![E₁, E₂] = onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [submoduleZMod_14, natDegreeNeEval, onePointZMod_32, onePointZMod_2, Fin.sum_univ_two, zModEqOne_6 hn, zModEqS hn, zModEqZero_3]
  | coe s => simp [submoduleZMod_14, natDegreeNeEval, onePointZMod_32, onePointZMod_2, Fin.sum_univ_two, zModEqOne_6 hn, zModEqS hn, zModEqZero_3]

end ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory
