import P.ArithmeticVariants.GrowthSteps.Regular
import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition2
import P.EffectiveVojtaInequality.SizeArithmetic.Germ
import P.EffectiveVojtaInequality.UltrafilterFrames.TowerConstants

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.modularFormCard
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open AbcStatement (ht)
open Fintype (card)

section
variable {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ}

def MatrixIsSymmHermiteHermiteData {ι : Type} {r : ℕ} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r) ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def MatrixSubmatrixCondition_2 (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (Γ : Matrix (Fin r) σ F) (m : 𝓞 F), (∀ z : σ → F, ∃ y y', z = y ᵥ* A.submatrix id .inl + y' ᵥ* Γ) ∧ m ≠ 0 ∧
    varLocalHeight m ≤ Λ ∧ (∀ w : FinitePlace F, MatrixIsSymmHermiteHermiteData x A (Γ * V) fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, MatrixIsSymmHermiteHermiteData x A (Γ * V) fun t => w t ≤ Real.exp Λ

def InfinitePlaceExpCondition {ι : Type} (N : ℕ) (Λ : ℝ) (x : ι → F) (Z : Matrix (Fin s) ι F) : Prop :=
  (∀ (w : InfinitePlace F) a l, w (Z a l / x l) ≤ Real.exp Λ) ∧ ∀ w : FinitePlace F,
    (w N ≠ 1 → ∀ a l, w (N * (Z a l / x l)) ≤ 1) ∧ (w N = 1 → ∀ q : ℕ, q.Prime → w q < 1 →
      ∃ (U : Matrix (Fin s) (Fin s) F) (a₀ : Option (Fin s)), w U.det = 1 ∧ ∀ a l,
        (some a ≠ a₀ → w ((U * Z) a l / x l) ≤ 1) ∧ w (q * ((U * Z) a l / x l)) ≤ 1 ∧
          (w (x l) = 1 → w (q * ((U * Z) a l / x l)) < 1))
end

def NumberFieldMvPolynomialCondition_6 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ)
  (e : Fin s ↪ σ) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r + finrank ℚ F ≤ a → a ≤ L → 2 ≤ X →
  (∀ l, x l ≠ 0) → (∀ i, Bounded (size L) (ρ i)) → TangentImpl ρ x V → A = A.submatrix id .inl * V →
  A.submatrix id (.inl ∘ e) = 1 → (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    MatrixDerivationCondition X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
  let S := size (L + dimInProof a 4)
  Exceptional (2 ^ S) (x ∘ .inl) ∨ (∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatrixDerivationCondition (X ^ 2 ^ S) S H ∧
    aeval (x ∘ .inl ∘ e) H = 0) ∨ MatrixSubmatrixCondition_2 x V A (2 ^ S * Real.log X)

def NumberFieldMatrixCondition_12 : Prop := ∀ (F σ ι : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (s N : ℕ)
  (Λ Λ' : ℝ) (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (C : Matrix (Fin s) (Fin s) F),
  0 < N → 0 ≤ Λ → 0 ≤ Λ' → A = A.submatrix id .inl * V → C.det ≠ 0 → MatrixSubmatrixCondition_2 x V A Λ → InfinitePlaceExpCondition N Λ' x (C * A) →
  ∀ (a : InfinitePlace F → σ → σ ⊕ ι) (b : FinitePlace F → σ → σ ⊕ ι), (∀ w, matrixDet_3 x V (a w) ≠ 0) →
    (∀ w, matrixDet_3 x V (b w) ≠ 0) → infinitePlaceMult (matrixDet_3 x V) (fun I s => x (I s)) a b ≤
      Real.log |(discr F : ℝ)| + finrank ℚ F * card σ * (Real.log N + Λ' + 2 * Λ + card σ)

section
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

def AlgebraicIndependentAlgebraMap_2 {K : Type} [Field K] [CharZero K] (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ K ∘ c) t ϑ 𝒮.W ∧ 𝒮.RegularImpl (algebraMap ℚ K ∘ c) t ϑ ∧
    𝒮.coordImpl (algebraMap ℚ K ∘ c) t ϑ = ξ

def ElimFinitePlaceCondition {F : Type} [Field F] [NumberField F] (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (z : γ → F) (Λ : ℝ) : Prop := 𝒮.AevalCoordCondition ρ c t ϑ z ∧ ∀ I v, 𝒮.adjugateEqPerm c t ϑ I ≠ 0 →
  (∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z v) (I j) = 0) → ∀ l,
    (∀ w : FinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) → w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim z v) l) ≤ 1) ∧
    ∀ w : InfinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
      w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim z v) l) ≤ Real.exp Λ

def NumberFieldCardCondition_42 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (N : ℕ) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (n : ℕ) (y : Finset E) (z : Fin (card σ) → γ → E), ∃ q t₀ germInProof_16,
    𝒮.TotalDegreeRegularCondition ρ (algebraMap ℚ E ∘ c) n z q t₀ germInProof_16 ∧ finrank ℚ E ≤ N ∧ y.card ≤ N ∧ (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N ∧
      (∀ x ∈ y, ht x ≤ h) ∧ (∀ b k, z b k ∈ y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def CharZeroRegularCondition (c : γ → ℚ) (z : Fin (card σ) → γ → ℤ) : Prop := ∃ (E : Type) (_ : Field E) (_ : CharZero E)
  (t₀ : Fin s → E) (germInProof_16 : E), 𝒮.RegularImpl (algebraMap ℚ E ∘ c) t₀ germInProof_16 ∧
    𝒮.ValuationIdentityElimCondition (algebraMap ℚ E ∘ c) t₀ germInProof_16 fun b k => (z b k : E)
end

def IsIntegralExpCondition {E : Type} [Field E] (b : ℝ) (x : E) : Prop := IsIntegral ℤ x ∧ ∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b

def CharZeroGermCondition_10 : Prop := ∀ (F γ ι : Type) [Field F] [CharZero F] [Fintype γ] [Fintype ι] (𝒢 : Germ F) (a X L : ℕ)
  (c : γ → ℚ) (y : ι → 𝒢.K) (P : MvPolynomial (γ ⊕ ι) ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ a + 1 → card γ ≤ size L →
  (∀ k, ht (c k) ≤ size L * Real.log X) → (∀ l, 𝒢.CoeffEvalCondition X L (y l)) → Bounded (size L) P →
    𝒢.CoeffEvalCondition X (L + dimInProof a 2) (derivationInProof_2 (algebraMap ℚ 𝒢.K ∘ c) y P)

def CharZeroGermCondition_14 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ)
  (e : Fin s ↪ σ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a X L 2 → 𝒢.FieldIdentitySubmatrixCondition a X L ξ →
  ξ ∘ .inl ∘ e = 𝒢.T ∘ j → ∃ (γ : Type) (_ : Fintype γ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
    𝒮.CardNatAbsCondition 0 (size (L + 2 * dimInProof a 2)) ∧ (∀ k, ht (c k) ≤ size (L + 2 * dimInProof a 2) * Real.log X) ∧
      𝒢.CoeffEvalCondition X (L + 3 * dimInProof a 2) ϑ ∧ AlgebraicIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ ∧ ∀ ρ, (∀ i, aeval ξ (ρ i) = 0) → 𝒮.IsAdmissibleImpl ρ c e

def CharZeroGermCondition_13 : Prop := ∀ (F γ σ : Type) [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F)
  (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
  𝒢.IntermediateFieldValMaskMaskData a X L 3 → 𝒢.FieldIdentitySubmatrixCondition a X L ξ → 𝒮.CardNatAbsCondition 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) → 𝒢.CoeffEvalCondition X L ϑ →
  AlgebraicIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ → let c' := algebraMap ℚ F ∘ c; let t := 𝒢.z.val ∘ 𝒢.T ∘ j
    𝒮.RegularImpl c' t (𝒢.z.val ϑ) ∧ 𝒮.coordImpl c' t (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ ∧
    (∀ i l, 𝒮.valuationIdentity_9 c' t (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l = 𝒢.mvPolynomialIffEval 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l)) ∧
    ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
      (𝒮.ValuationIdentityElimCondition (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
        𝒮.ValuationIdentityElimCondition c' t (𝒢.z.val ϑ) fun b k => (z b k : F)

def CharZeroCardCondition_6 : Prop := ∀ (K γ σ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) (z : Fin (card σ) → γ → ℤ),
  AlgebraicIndependentAlgebraMap_2 𝒮 c t ϑ ξ → CharZeroRegularCondition 𝒮 c z → 𝒮.ValuationIdentityElimCondition (algebraMap ℚ K ∘ c) t ϑ fun b k => (z b k : K)

def NumberFieldFinrankCondition_216 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (x : σ → F) (ϑ : F),
  finrank ℚ F ≤ g → (card σ + r + 1) ^ (card σ + 1) ≤ a → 𝒮.CardNatAbsCondition ρ g → 𝒮.IsAdmissibleImpl ρ c e →
  𝒮.RegularImpl (algebraMap ℚ F ∘ c) (x ∘ e) ϑ → 𝒮.coordImpl (algebraMap ℚ F ∘ c) (x ∘ e) ϑ ∘ .inl = x →
    Exceptional (2 ^ G g) x ∨ NumberFieldCardCondition_42 𝒮 ρ c (2 ^ G g) (2 ^ G g * (1 + ∑ k, ht (c k)))

def NumberFieldFinrankCondition_280 : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (h : ℝ) (y : Finset E),
  finrank ℚ E ≤ N → y.card ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) →
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ (N + 2) ^ 4 * h ∧ ∀ x ∈ y, IsIntegralExpCondition ((N + 2) ^ 4 * h) (D * x)

def NumberFieldCardCondition_29 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E] (s r N : ℕ)
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (germInProof_16 : E) (b : ℝ), 1 ≤ b →
  finrank ℚ E ≤ N → (∀ i k, IsIntegralExpCondition b (z i k)) → 𝒮.ValuationIdentityElimCondition c t₀ germInProof_16 z →
    ∃ (ω : Fin (card σ) → E) (i : Fin (card σ) → Fin (card σ)) (z' : Fin (card σ) → γ → ℤ),
      (∀ p, IsIntegralExpCondition (N * b) (ω p) ∧ ∀ k, (z' p k : ℚ) = Algebra.trace ℚ E (ω p * z (i p) k) ∧
        ht (z' p k : ℚ) ≤ (2 * N + 1) * b) ∧ 𝒮.ValuationIdentityElimCondition c t₀ germInProof_16 fun p k => (z' p k : E)

def NumberFieldCardCondition_30 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] (s r n N D : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (z : Fin (card σ) → γ → E) q t₀ germInProof_16 (b : ℝ)
  (ω : E) (i : Fin (card σ)) (z' : γ → ℤ) (t : Fin s → F) (ϑ : F), 𝒮.TotalDegreeRegularCondition ρ (algebraMap ℚ E ∘ c) n z q t₀ germInProof_16 →
  finrank ℚ E ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ b → 0 < D → Real.log D ≤ b →
  (∀ I l k α, IsIntegralExpCondition b (D * (q i I l k).coeff α)) → IsIntegralExpCondition (N * b) ω →
  (∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * (D * z i k))) → 𝒮.RegularImpl (algebraMap ℚ F ∘ c) t ϑ →
    ElimFinitePlaceCondition 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z' k) ((3 * N + 3) * b)

def CardNumberFieldCondition_11 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r N : ℕ)
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ), 1 ≤ h → NumberFieldCardCondition_42 𝒮 ρ c N h → ∃ z : Fin (card σ) → γ → ℤ,
    (∀ b k, ht (z b k : ℚ) ≤ 3 * (N + 2) ^ 5 * h) ∧ CharZeroRegularCondition 𝒮 c z ∧ ∀ (F : Type) [Field F] [NumberField F]
      (t : Fin s → F) (ϑ : F), 𝒮.RegularImpl (algebraMap ℚ F ∘ c) t ϑ →
        ∀ b, ElimFinitePlaceCondition 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z b k) (3 * (N + 2) ^ 5 * h)

def NumberFieldCardCondition_34 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r : ℕ) (e : Fin s ↪ σ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ (c : γ → F) (t : Fin s → F) (ϑ : F) (z : Fin (card σ) → γ → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F) (Λ : ℝ), let x := 𝒮.coordImpl c t ϑ
  0 ≤ Λ → (∀ l, x l ≠ 0) → TangentImpl ρ x V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i l, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) → 𝒮.ValuationIdentityElimCondition c t ϑ z →
  (∀ b, ElimFinitePlaceCondition 𝒮 ρ c t ϑ (z b) Λ) → MatrixSubmatrixCondition_2 x V A Λ

def CharZeroMvPolynomialCondition_72 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ) (e : Fin s ↪ σ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r ≤ a → a ≤ L → 2 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i, MatrixDerivationCondition X (size L) (ρ i)) → TangentImpl ρ x V → A = A.submatrix id .inl * V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    MatrixDerivationCondition X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
    ∃ (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.FieldIdentitySubmatrixCondition a X (L + dimInProof a 1) ξ ∧ 𝒢.z.val ∘ ξ = x ∧
      ξ ∘ .inl ∘ e = 𝒢.T ∘ j ∧ (∀ i, aeval ξ (ρ i) = 0) ∧ (𝒢.IntermediateFieldValMaskMaskData a X L 3 → ∀ i, 𝒢.mvPolynomialIffEval 𝒢.D ξ (j i) = A i)

def VariantsHeightTransferCondition_3 : Prop := CharZeroGermCondition → CharZeroGermCondition_10
def VariantsHeightTransferCondition : Prop := MonotoneConditionCondition → (∀ a, IsHomogeneousGenCondition_2 a (arithmeticInProof a)^[729]) → CharZeroGermCondition → InrInlCarrier → CharZeroGermCondition_10 → CharZeroGermCondition_14
def VariantsHeightTransferCondition_2 : Prop := Variants.Toolkit.ParameterDependence.DerivationPolynomialCondition → CharZeroGermCondition → PrimeCharPCondition_4 → CharZeroGermCondition_10 → CharZeroGermCondition_13
def HeightTransferCondition_57 : Prop := MonotoneConditionCondition → PolynomialElimination.HeightTransferImpl → PolynomialElimination.EtaleCoordinatesDerivationCondition_2 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' →
  CharZeroIsAlgClosedCondition_54 a G → CardMvPolynomialCondition_11 a G → CardMvPolynomialCondition_9 a G → NumberFieldFinrankCondition_216 a G'
def ArithmeticCondition_399 : Prop := NumberFieldFinrankCondition_280 → NumberFieldCardCondition_29 → NumberFieldCardCondition_30 → CardNumberFieldCondition_11
def ArithmeticCondition_391 : Prop := CharZeroGermCondition → GermSizeCondition → CharZeroGermCondition_4 → CharZeroMvPolynomialCondition_72
def ArithmeticCondition_71 : Prop := MonotoneConditionCondition → CharZeroGermCondition → CharZeroMvPolynomialCondition_72 → CharZeroGermCondition_14 → CharZeroGermCondition_13 → CharZeroCardCondition_6 →
  (∀ a, NumberFieldFinrankCondition_216 a (arithmeticInProof a)^[9 ^ 5]) → CardNumberFieldCondition_11 → NumberFieldCardCondition_34 → NumberFieldMvPolynomialCondition_6
def ArithmeticCondition_55 : Prop := UltrafilterLogDerivatives.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4 → NumberFieldMatrixCondition_12

end Arithmetic.V.SharpForm
