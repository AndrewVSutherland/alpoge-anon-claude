import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure ratFuncSubmodule (E : ℚ → k) (θ : ZmultiplesCarrier n → k) : Prop where
  matrixInProof_21 : EvenSubmoduleCardZmultiplesData 2 E θ
  prodLeSum : ∀ a : Fin 4 → ZmultiplesCarrier n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : toLexInProof n 2, E (subIsSymm (natDegreeEqEval b) (∑ j, a j)) * ∏ i, θ (a i + natDegreeEqEval b)

def algebraMapIdentity_8 (a : ZmultiplesCarrier n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ submoduleInProof_19 n

def submoduleAddSubmonoid (θ : ZmultiplesCarrier n → k) : Prop := ∀ a, algebraMapIdentity_8 a → ∃ b, 2 • b ∈ submoduleInProof_19 n ∧ θ (a + b) ≠ 0

def PrImpl (E : ℚ → k) (θ θ' : ZmultiplesCarrier n → k) (a a' : ZmultiplesCarrier n) : Prop :=
  ∃ c : k, c ≠ 0 ∧ subIffIdeal 4 E θ a = c • subIffIdeal 4 E θ' a'

def polynomialInProof_3 (P : toLexInProof n r → Prop) : Prop := ∀ b : toLexInProof n r, ∃ b', 4 • (natDegreeEqEval b' - natDegreeEqEval b) ∈ submoduleInProof_19 n ∧ P b'

def MatrixIntermediateFieldCondition_6 {R : Type} [CommRing R] (e : R →+* ℂ) (y : toLexInProof n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ subringMvPolynomial Ω ∧ ∀ b, intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) = c * e (y b)

def TwoFamGenSymData {p : ℕ} [Fact p.Prime] (ε : AlgebraicNumbers →+* PadicAlgCl p) (y : toLexInProof n r → AlgebraicNumbers) : Prop :=
  polynomialInProof_3 fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

def mvPolynomialInProof_5 (A : Matrix (n ⊕ n) (n ⊕ n) ℤ) (a : ZmultiplesCarrier n) : ZmultiplesCarrier n :=
  (fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inl i),
    fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inr i))

section
variable {l : ℕ} (m : Fin l → toLexInProof (Fin g) r) (f : Fin l → Fin g → ℤ)

def cardEqT (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def row (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with cardEqT m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def MvPolynomialTotalDegreeCondition_2 (ζ : k) (D : ℕ) (N : ℕ∞) (y : toLexInProof (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → toLexInProof (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) → ∑ m, x m * ∏ j, y (m j) = 0

def ixImpl (g r : ℕ) : toLexInProof (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end ThetaConstants.K

end
