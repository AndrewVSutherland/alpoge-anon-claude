module
public import P.PrimeDigitModels.GoodRuleTowers.WindowRange
public import P.PrimeDigitModels.GoodRuleTowers.LeShift
import P.PrimeDigitModels.GoodRuleTowers.TendstoIffDistTendstoZeroHj

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

structure PrimePowerFiltrationSystem (D : PrimeDigitModel W) where
  Z : (ℝ → ℝ≥0) → ∀ j, PrimePowerFiltrationRule W j
  seven_le : 7 ≤ p
  zero : ∀ γ E, IsWindowRangeWeight p γ → IsUniformLocal E → Z γ 0 E = 0
  isCenteredEquivariant : ∀ γ j, IsWindowRangeWeight p γ → IsCenteredEquivariant (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, IsWindowRangeWeight p γ → IsUniformLocal E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), IsWindowRangeWeight p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  isAsymptotic_digitFiltration : ∀ γ j E, IsWindowRangeWeight p γ → IsUniformLocal E → IsAsymptotic (truncEntropySum W j E) (Z γ j E) (digitFiltration D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, IsWindowRangeWeight p γ → IsWindowRangeWeight p γ' → j ≤ n → j' ≤ n → IsUniformLocal E →
    conePairing ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * weightInner p γ γ'
  mass : ∀ γ j E, IsWindowRangeWeight p γ → IsUniformLocal E → conePairing (entropyFiltration W E) (Z γ j E) = j * weightMass p γ
  link : ∀ η l, ResidueGeometry.IsAdmissibleWindow p η l → window η l ⊆ windowRange p → ∀ (L : GoodRuleTower D η l) j E, IsUniformLocal E →
    Z (windowIndicator η l) j E = L.G j E

abbrev PrimePowerFiltrationSystem.G {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (γ : ℝ → ℝ≥0) (n j : ℕ) : PrimePowerFiltrationRule W n := (S.Z γ j).up n

variable [W.IsDense] {D : PrimeDigitModel W}

theorem nonempty_primePowerFiltrationSystem_of_seven_le (D : PrimeDigitModel W) (hp : 7 ≤ p) : Nonempty (PrimePowerFiltrationSystem D) := by
  classical
  let A : ∀ γ, IsWindowRangeWeight p γ → EqvHjTheory.BaseFamLimHjData D γ := fun γ h => (EqvHjTheory.matrixPosOneDivPosOfNat D hp h).some
  exact ⟨{
    Z := fun γ j => if h : IsWindowRangeWeight p γ then (A γ h).Z j else fun _ => 0
    seven_le := hp
    zero := fun γ E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).aevalIff hE
    isCenteredEquivariant := fun γ j h => by simp only [h, ↓reduceDIte]; exact (A γ h).eqvRefl j
    unit := fun γ j β E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).mvPolynomialIdentity β hE
    sh := fun γ n j j' i h hj hj' hi => by
      simp only [h, ↓reduceDIte]; exact (A γ h).mvPolynomialPolynomial_2 i hj hj' hi
    isAsymptotic_digitFiltration := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).isOpenMemTarget hE
    gram := fun γ γ' n j j' E h h' hj hj' hE => by
      simp only [h, h', ↓reduceDIte]; exact (A γ h).cardEqT (A γ' h') hj hj' hE
    mass := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).eNNRealLeMetric hE
    link := fun η l hP hI L j E hE => by
      simp only [filterIndicatorBase hI, ↓reduceDIte]
      exact (A _ (filterIndicatorBase hI)).tendstoNhdsUniqueLeRflEq (EqvHjTheory.famIndicatorBase hP hI L) hE }⟩

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
