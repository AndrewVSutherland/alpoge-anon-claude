module
public import P.PrimeDigitModels.GoodRuleTowers.LamLow
import P.PrimeDigitModels.GoodRuleTowers.Submodule
import P.GaloisReductionEstimates.RationalBoxSums.PolynomialIdentityBound
import P.GaloisReductionEstimates.RationalBoxSums.IInfCongrConeEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace PrimePowerFiltrationSystem

private theorem submoduleZMod_85 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact TripleIndATheory.submoduleInProof_185 (S.eqvReflSubmoduleMatrix hγ hj) (S.eqvReflSubmoduleMatrix hγ hk) (S.eqvReflSubmoduleMatrix hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem submoduleZMod_25 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.submoduleZMod_85 hγ hj hj' h).mul χ

theorem polynomialIdentityIdentity_13 (hγ : IsWindowRangeWeight p γ) (hj : j + 1 ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    projFixedByStabilizer (lowDigits p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : IsUniformLocal (lowDigits p (j + 1) ∘ E) := hE.comp (polynomialIdentityZMod hj)
  have hlowImpl : lowDigits p j ∘ (lowDigits p (j + 1) ∘ E) = lowDigits p j ∘ E :=
    funext fun ω => polynomialIdentityIdentity_5 j.le_succ hj (E ω)
  have le := TripleIndATheory.polynomialIdentityBound_2 (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.isCenteredEquivariant γ (j + 1) hγ).eqv.aevalEqU hL) (S.isAsymptotic_digitFiltration γ (j + 1) _ hγ hL)
  rw [hlowImpl, ← (S.isAsymptotic_digitFiltration γ j _ hγ (hE.comp (polynomialIdentityZMod (by omega)))).castGtNeSec.2.1] at le
  have ge := (projIdentity (submoduleMatrixIsClosed (X := W.M.F) (lowDigits p j ∘ E)).1 (submoduleMatrixIsClosed _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.submoduleMatrixPolynomialIdentity hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact IsDenseEqvTheory_2.xEqY le (by rw [← matrixEqPow, sq, min_self, ← gram]; exact ge)

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
