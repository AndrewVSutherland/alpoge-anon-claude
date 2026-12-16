module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)

def LinearIndependentRowCondition : Prop := 𝒢.GenElimCondition a X L J f ∧ LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D f).row ∧ 𝒢.AevalIdentityCondition_2 X L v u ∧
  ArithmeticCondition_18 (Submodule.span 𝒢.K (Set.range v))

def GermCondition_3 (G : ℝ) : Prop := ComputableFactorialCondition (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) (𝒢.mvPolynomialIffEval u f) G

def DerivationLamCondition : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), matrixDet_2 v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.CoeffEvalCondition X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ MvPolynomialBoundedDegreeCondition_4 a y (f ∘ I) f

def ElimExpCondition_2 (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.GenElimCondition a X L J (Sum.elim f f') ∧
  ArithmeticDepthCondition (𝒢.z.val ∘ Sum.elim f f') (𝒢.mvPolynomialIffEval v (Sum.elim f f')) (Real.exp Λ)
end Germ

def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)

def finInf : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6)

def GermDerivationCondition : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.DisjointSubgroupEquivCondition a' X L (L + dimInProof a' 7) J → 𝒢.LinearIndependentRowCondition a X L J f v u →
    𝒢.ElimExpCondition_2 a' X (L + dimInProof a' 7) J f v (J / k) ∨ 𝒢.DerivationLamCondition a' X (L + dimInProof a' 7) J f v

def DerivationCondition_2 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  logInProof_15 r a ^ 4 ≤ a' → 𝒢.DisjointSubgroupEquivCondition a' X L (dimInProof a' 11 * L) J → 𝒢.LinearIndependentRowCondition a X L J f v u →
  𝒢.DerivationLamCondition a X L J f v → ¬ 𝒢.GermCondition_3 f v u (2 * J / k)

def GermDerivationCondition_3 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → dimInProof a' 10 ≤ A → 𝒢.DisjointSubgroupEquivCondition a' X L (A ^ (2 * r + 3) * L) J → 𝒢.LinearIndependentRowCondition a X L J f v u → 0 ≤ G →
  𝒢.GermCondition_3 f v u G → -J ≤ Λ → ArithmeticDepthCondition (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.DisjointSubgroupEquivCondition a' X' L' (A * L') J ∧ 𝒢'.LinearIndependentRowCondition a' X' L' J f' v' u' ∧
        𝒢'.GermCondition_3 f' v' u' (G + min Λ (r * Λ) - 2 * J / k)

def GermDerivationCondition_8 : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.DisjointSubgroupEquivCondition a X L (finInf n a * L) J → 𝒢.LinearIndependentRowCondition a X L J f v u → ¬ 𝒢.GermCondition_3 f v u ((n + 2) ^ 2 * J / k)

def GermFinInfCondition : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.DisjointSubgroupEquivCondition a X L (finInf (s + 1) a * L) J → 𝒢.GenElimCondition a X L J f → LinearIndependent ℚ (𝒢.mvPolynomialIffEval 𝒢.D f).row →
    MatrixDetCondition_3 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))

def LogFinInfCondition : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ logInProof_15 r a ∧
    logInProof_15 r a ≤ logInProof_15 r' a' ∧ 0 < finInf r a ∧ finInf r a ≤ finInf r' a') ∧
  ∀ r a, finInf r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))

def LiftCondition_10 : Prop := PlaceDeterminants.NumberFieldPlaceCondition → PrimesMatrixCondition_2 → CharZeroGermCondition → PrimeCharPCondition_4 → CharZeroGermCondition_2 → CharZeroDerivationCondition_10 →
  LogFinInfCondition → CharZeroGermCondition_3 → MatrixDetNumberFieldCondition → DerivationCondition_2
def DerivationConditionSubmodule : Prop := MatrixCondition_19 → CharZeroGermCondition → LogFinInfCondition → GermDerivationCondition → DerivationCondition_2 → GermDerivationCondition_3 → GermDerivationCondition_8
def SubmoduleConditionCondition_41 : Prop := MatrixCondition_19 → SubmoduleCondition_12 → CharZeroGermCondition → LogFinInfCondition → GermDerivationCondition_3 → GermDerivationCondition_8 → GermFinInfCondition

end Arithmetic.V.SharpForm
