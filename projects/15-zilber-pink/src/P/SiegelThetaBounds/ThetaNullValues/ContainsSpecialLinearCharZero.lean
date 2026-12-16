import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelThetaBounds.IntegralClosureBounds.BinaryPolynomial
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open MvPolynomial

def ContainsSpecialLinearCharZero_7 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : subringInProof_12 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ModelInProof S X (X ^ C) T ξ ev N
def ContainsSpecialLinearCharZero_4 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : subringInProof_12 T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ModelInProof S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, submoduleInProof_10 Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def ContainsSpecialLinearCharZero_8 : Prop := ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 0 R₀ ∧
  ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → HsImpl T u X (2 ^ X) → asIdealEqP T u ≤ X →
    submoduleInProof_10 q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    HsImpl T (aevalDistinct T u ^ (2 * Λ.card) * DDImpl δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)
def ContainsSpecialLinearCharZero_3 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (intermediateFieldInProof_13 : IntermediateField (submoduleMatrix_5 T) L) (B : Finset (intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L)),
    intermediateFieldInProof_13 = IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) → Module.finrank (submoduleMatrix_5 T) intermediateFieldInProof_13 = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, HsImpl T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    SubmoduleLiftCondition T intermediateFieldInProof_13 (T 0 * aeval T J) → Over (mvPolynomialInProof_8 T) (X 0) O → IsSaturatedImpl O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : intermediateFieldInProof_13, ψ ≠ 0 ∧ HsImpl T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M

end SiegelModularVarieties.IntegralClosureBounds
