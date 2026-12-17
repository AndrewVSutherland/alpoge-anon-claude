module
public import P.ArithmeticVariants.UniformEffectiveAlgebra.Height
public import P.ArithmeticVariants.UniformEffectiveAlgebra.ArithmeticCondition
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition
public import P.ArithmeticVariants.SharpInequalityAssembly.HeightTransfer

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm)
open Fintype (card)

structure FieldCharZeroCharZeroData (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace FieldCharZeroCharZeroData
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def CardNatAbsCondition (g : ℕ) : Prop := card γ ≤ g ∧ NatDegreeBoundedDegreeCondition g 𝒮.W ∧ NatDegreeBoundedDegreeCondition g 𝒮.B ∧ (∀ l, NatDegreeBoundedDegreeCondition g (𝒮.A l)) ∧
  ∀ i, Bounded g (ρ i)

def coordImpl (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := evalDerivation c t ϑ (𝒮.A l) / evalDerivation c t ϑ 𝒮.B

def RegularImpl (t : Fin s → S) (ϑ : S) : Prop := evalDerivation c t ϑ 𝒮.W = 0 ∧ evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.coordImpl c t ϑ l ≠ 0

def valuationIdentity_5 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalDerivation c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)

def valuationIdentity_9 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.valuationIdentity_5 c t ϑ z (𝒮.A l) / evalDerivation c t ϑ (𝒮.A l) - 𝒮.valuationIdentity_5 c t ϑ z 𝒮.B / evalDerivation c t ϑ 𝒮.B

def adjugateEqPerm (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def IsAdmissibleImpl (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.RegularImpl (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.coordImpl (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.coordImpl (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def AevalCoordCondition (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.coordImpl c t ϑ) (pderiv l (ρ i)) *
  (𝒮.coordImpl c t ϑ l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z 0) l) = 0

def ValuationIdentityElimCondition (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def TotalDegreeRegularCondition (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (germInProof_16 : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.RegularImpl c t₀ germInProof_16 ∧ 𝒮.ValuationIdentityElimCondition c t₀ germInProof_16 z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.RegularImpl c' t ϑ → ∀ b, 𝒮.AevalCoordCondition ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
      let v := 𝒮.valuationIdentity_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end FieldCharZeroCharZeroData

variable (a : ℕ) (G : ℕ → ℕ)

def CharZeroDenCondition : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def CharZeroIsAlgClosedCondition_54 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.CardNatAbsCondition ρ g → 𝒮.IsAdmissibleImpl ρ c e → 𝒮.RegularImpl c t ϑ → AlgebraicIndependent ℚ (𝒮.coordImpl c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ germInProof_16, 𝒮.TotalDegreeRegularCondition ρ c (G g) z q t₀ germInProof_16

def CardMvPolynomialCondition_11 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardNatAbsCondition ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, Bounded (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ germInProof_16, 𝒮.TotalDegreeRegularCondition ρ c n z q t₀ germInProof_16 → PolynomialElimination.AevalElimCondition Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ germInProof_16,
        𝒮.TotalDegreeRegularCondition ρ c n z q t₀ germInProof_16 ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def CardMvPolynomialCondition_9 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.CardNatAbsCondition ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, Bounded (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.IsAdmissibleImpl ρ c e ∧ 𝒮.RegularImpl c (x ∘ e) ϑ ∧ 𝒮.coordImpl c (x ∘ e) ϑ ∘ .inl = x

def NumberFieldCardCondition_21 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ germInProof_16,
  𝒮.TotalDegreeRegularCondition ρ (algebraMap ℚ E ∘ c) n z q t₀ germInProof_16 → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.ValuationIdentityElimCondition (algebraMap ℚ E ∘ c) t₀ germInProof_16 (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.RegularImpl c t ϑ → ∀ b, 𝒮.AevalCoordCondition ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.adjugateEqPerm c t ϑ I ≠ 0 → (∀ I', elimPadicNorm w (𝒮.adjugateEqPerm c t ϑ I') ≤ elimPadicNorm w (𝒮.adjugateEqPerm c t ϑ I)) →
        (∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          elimPadicNorm w (m₀ * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def MvPolynomialCardCondition_41 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.CardNatAbsCondition g → 𝓛.EtalePointTangentFrames x V A →
  let t := fun i => x (.inl (𝓛.e i))
  MvPolynomialAevalCondition_2 (G g) (G g * 𝓛.heightImpl) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : FieldCharZeroCharZeroData γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.CardNatAbsCondition ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.heightImpl) ∧ 𝒮.IsAdmissibleImpl ρ c 𝓛.e ∧ 𝒮.RegularImpl c t ϑ ∧ 𝒮.coordImpl c t ϑ = x ∧
    QuotOfSize (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (germInProof_16 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.RegularImpl (algebraMap ℚ E ∘ c) t₀ germInProof_16 →
      𝒮.ValuationIdentityElimCondition (algebraMap ℚ E ∘ c) t₀ germInProof_16 (fun b k => (z b k : E)) →
        MvPolynomialAevalCondition_2 (G g) (G g * (𝓛.heightImpl + |h|)) t ∨ 𝒮.ValuationIdentityElimCondition c t ϑ fun b k => (z b k : ℚ)

def DenCondition_3 : Prop := PolynomialElimination.InfiniteIsDomainCondition → SizeCalculus.MvPolynomialAlgebraicIndependent_2 →
  ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → CharZeroDenCondition a G'
def DenCondition_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 →
  ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → CharZeroDenCondition a G → CharZeroIsAlgClosedCondition_54 a G'
def HeightTransferCondition_50 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → CardMvPolynomialCondition_11 a G' ∧ CardMvPolynomialCondition_9 a G'
def HeightTransferCondition_2 : Prop := EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.CharZeroPointCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldQuotOfSizeCondition G →
  CharZeroMvPolynomialCondition_4 a G → IsHomogeneousGenCondition_2 a G → PolynomialMvPolynomialCondition_3 G → MvPolynomialCardCondition_41 a G'
def HeightTransferCondition_4 : Prop := PolynomialElimination.HeightTransferImpl → PolynomialElimination.EtaleCoordinatesDerivationCondition_2 → NumberFieldCardCondition_21 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' →
  MvPolynomialCardCondition_41 a G → CharZeroIsAlgClosedCondition_54 a G → CardMvPolynomialCondition_11 a G → CardMvPolynomialCondition_9 a G →
  NumberFieldCardCondition_3 a G' fun g => 2 ^ G' g

end Arithmetic.V.GrowthSteps
