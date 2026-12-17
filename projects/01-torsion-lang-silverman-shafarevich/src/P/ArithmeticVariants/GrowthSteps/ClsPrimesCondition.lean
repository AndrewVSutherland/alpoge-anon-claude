import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition
import P.ArithmeticVariants.GrowthSteps.HstepHcoordHcoordHspan

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl MatrixCardCondition_2 SubMatrixLowRelEqCases)
open AbcStatement (ht)
open Fintype (card)

def CharZeroElimCondition : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  NatDegreeBoundedDegreeCondition g₀ 𝒮.W → NatDegreeBoundedDegreeCondition g₀ 𝒮.B → NatDegreeBoundedDegreeCondition g₀ (𝒮.A l) → QuotOfSize g₀ w ϑ → 𝒮.RegularImpl c t ϑ →
  QuotOfSize (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z 0) l)

def NumberFieldMatrixCondition_34 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), EtalePointTangentFrames 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : FieldCharZeroCharZeroData γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.coordImpl c t ϑ = x →
  (∀ j l, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.ValuationIdentityElimCondition c t ϑ z' →
  (∀ b, 𝒮.AevalCoordCondition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.adjugateEqPerm c t ϑ I ≠ 0 →
    (∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
        w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
        w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  SubMatrixLowRelEqCases 𝓛 c₀ x A (fun b l => x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) 0) l) Λ

def HeightTransferNumberFieldCondition : Prop := PolynomialElimination.HeightTransferImpl → ∀ (a : ℕ) (G G' : ℕ → ℕ), MatrixTranslateIsSymmPhaseCases a G G' →
  CharZeroIsAlgClosedCondition_54 a G → CardMvPolynomialCondition_9 a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.CardNatAbsCondition ρ (G g) → 𝒮.IsAdmissibleImpl ρ c e →
  𝒮.RegularImpl c (fun i => x (.inl (e i))) ϑ → 𝒮.coordImpl c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, Bounded (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ germInProof_16,
    𝒮.TotalDegreeRegularCondition ρ c (G (G g)) z q t₀ germInProof_16 → PolynomialElimination.AevalElimCondition Y c) →
  Exceptional (2 ^ G' g) (x ∘ .inl) ∨ PolynomialElimination.AevalElimCondition Y (algebraMap F (AlgebraicClosure F) ∘ c)

def NumberFieldMvPolynomialCondition_102 : Prop := PolynomialElimination.EtaleCoordinatesDerivationCondition_2 → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (germInProof_16 : S), 𝒮.TotalDegreeRegularCondition ρ c n z q t₀ germInProof_16 ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  PolynomialElimination.AevalElimCondition Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (germInProof_16 : E), 𝒮.TotalDegreeRegularCondition ρ (algebraMap F E ∘ c) n z q t₀ germInProof_16 ∧
    finrank F E ≤ PolynomialElimination.arithmeticInProof_13 M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ PolynomialElimination.arithmeticInProof_13 M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def arithmeticVariants_17 (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def arithmeticVariants_16 (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((arithmeticVariants_17 G g m r s : ℝ) + 2) ^ 6 *
    ((PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def ArithmeticVariantsCondition_85 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), MatrixTranslateIsSymmPhaseCases a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  arithmeticVariants_16 G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |arithmeticVariants_16 G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def NumberFieldMatrixCondition_47 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), MatrixTranslateIsSymmPhaseCases a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  EtalePointTangentFrames 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : FieldCharZeroCharZeroData γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.CardNatAbsCondition ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.RegularImpl c t ϑ →
  𝒮.coordImpl c t ϑ = x → QuotOfSize (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.ValuationIdentityElimCondition c t ϑ z' →
  (∀ b, 𝒮.AevalCoordCondition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.adjugateEqPerm c t ϑ I ≠ 0 →
    (∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
        w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
        w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  MatrixCardCondition_2 𝓛 c₀ x A (G' g) Λ

def ClsPrimesCondition : Prop := NumberFieldMatrixCondition_47 → HeightTransferNumberFieldCondition → NumberFieldMvPolynomialCondition_102 → ArithmeticVariantsCondition_85 →
  Arithmetic.PointsImpl.HeightTransferCondition_4

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
