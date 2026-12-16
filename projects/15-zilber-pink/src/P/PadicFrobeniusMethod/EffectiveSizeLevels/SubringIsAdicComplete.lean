import P.PureShimuraVarieties.LieLattices.Std
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData MvPolynomialIsHomogeneousCondition_2 Eqv matrixInProof_4)
open Lie (IsUnitCondition colIdentity)
variable {n l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) {R : Type} [CommRing R]
variable (Λ : LtImpl l) (A : Subring R)
def StdMatrixCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (P : ∀ {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → ℕ → LtImpl l → Prop) : Prop := ∀ n l (H : SingleSubmoduleSpanCoprimeData n l), Std H → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt ((PureShimuraBounds.Y.subringInProof_5 H).depGt (Sₜ)))) naturalInProof_36 PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ Λ, P H c Λ
theorem StdMatrixCondition.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {P} (hEqInProof_47 : StdMatrixCondition (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) P) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : StdMatrixCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) P := @fun x0 x1 x2Impl powBoundInProof_2 => (@hEqInProof_47 x0 x1 x2Impl powBoundInProof_2).lift hRelativeInequalityAtIdentity
def MvPolynomialTopCondition_23 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), SubringLamCondition c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, IsUnitCondition H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.finrankEqSubmodule ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.finrankEqSubmodule ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.finrankEqSubmodule ν u * x H i (a * u⁻¹.1))
def MvPolynomialTopCondition_3 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c _ => ∃ 𝒟 : Finset (FlipCondition _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], SubringLamCondition c (⊤ : Subring R) → ∀ g : FlipCondition _ R,
    IsUnitCondition H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def MvPolynomialTopCondition_68 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), SubringLamCondition c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def MvPolynomialTopCondition_130 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, IsNoetherianRingMaximalIdeal O ϖ → SubringLamCondition c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.finrankEqSubmodule ν ϖ * k'
def MvPolynomialTopCondition_67 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), SubringLamCondition c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O
def MvPolynomialTopCondition_24 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  SubringLamCondition c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ForAllDataStdCondition I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), ForAllDataStdCondition I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : MatrixMvPolynomialCondition _ O, AddSubgroupIsOpenDifferentiableOn H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), ForAllDataStdCondition I k 1 ∧ AddSubgroupIsOpenDifferentiableOn H (k *ᵥ y)
def MvPolynomialTopCondition_138 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], SubringLamCondition c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : MatrixMvPolynomialCondition _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), AddSubgroupIsOpenDifferentiableOn H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def MvPolynomialTopCondition_36 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : FlipCondition _ O), 2 ≤ q →
  SubringLamCondition c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → IsUnitCondition H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def MvPolynomialTopCondition_167 : Prop := StdMatrixCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), SubringLamCondition c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.finrankEqSubmodule ν ζ * k.map τ
end PureShimura.ChevalleyGroups
