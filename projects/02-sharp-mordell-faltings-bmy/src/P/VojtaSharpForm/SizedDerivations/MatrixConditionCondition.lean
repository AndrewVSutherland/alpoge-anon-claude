module
public import P.VojtaSharpForm.JacobianHeightDescent.GermDerivation

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

structure CharZeroDerivationRankGermData {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  submoduleSpanInProof_26 : ArithmeticCondition_18 (Submodule.span K (Set.range b))
  hSubmoduleGtInl : ArithmeticCondition_18 (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, aevalInProof_2 f g (b (.inl x)) = 0
  ne_zero : aevalInProof_2 f g (b (.inr ())) ≠ 0
  radical : ∀ a x, aevalInProof_2 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  matrixNeZero_3 : (Matrix.of fun a a' => aevalInProof_2 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def RangeCondition_8 (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f

def EtaleCoordinatesDerivationCondition_4 : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.AevalIdentityCondition_2 X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.AevalIdentityCondition_2 X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (ArithmeticCondition_18 (Submodule.span 𝒢.K (Set.range v)) → ArithmeticCondition_18 (Submodule.span 𝒢'.K (Set.range v')))

def GermDerivationCondition_11 : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.IntermediateFieldValMaskMaskData a X L 4 → 𝒢.FieldIdentitySubmatrixCondition a X L f → (∀ i, 𝒢.CoeffEvalCondition X L (g i)) → 𝒢.LeadInlCarrier X L v → ArithmeticCondition_18 W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X (L + dimInProof a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ CharZeroDerivationRankGermData f g b

def PrimesCoeffConditionCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → CoeffCondition_6 w 1 x u → CoeffCondition_6 w 1 x u' → (∀ i, elimPadicNorm w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    elimPadicNorm w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)

def EtaleCoordinatesPrimesCondition_5 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.IntermediateFieldValMaskMaskData a X L 4 → 𝒢.FieldIdentitySubmatrixCondition a X L f → 𝒢.FieldIdentitySubmatrixCondition a X L f₀ → (∀ i, 𝒢.CoeffEvalCondition X L (g₀ i)) → 𝒢.LeadInlCarrier X L b →
  LinearIndependent ℚ (𝒢.mvPolynomialIffEval b f).row → CharZeroDerivationRankGermData f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  PolynomialNatDegreeCondition_2 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (aevalInProof_2 f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, aevalInProof_2 (f ∘ I) γ (b x) = aevalInProof_2 f₀ g₀ (b x)) ∧ RangeCondition_8 R f γ ∧
    ∀ i, 𝒢.CoeffEvalCondition X L (γ i) ∧ (elimPadicNorm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    ComputableFactorialCondition (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval (b ∘ .inl ∘ .inl) f) (𝒢.mvPolynomialIffEval (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)

def GermDerivationCondition_7 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.mvPolynomialIffEval v f
  𝒢.IntermediateFieldValMaskMaskData a X L 4 → R ≤ a → 𝒢.FieldIdentitySubmatrixCondition a X L f → 𝒢.LeadInlCarrier X L v → (∀ i, 𝒢.CoeffEvalCondition X L (g i)) →
  (∀ I, (matrixInProof_80 x V I).det ≠ 0 → logHeight ((matrixInProof_80 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.FieldIdentitySubmatrixCondition (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + dimInProof a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (matrixInProof_80 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (matrixInProof_80 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, aevalInProof_2 (f ∘ I) γ (v i) = g i) ∧ RangeCondition_8 R f' γ

def LiftCondition_16 : Prop := CharZeroGermCondition → GermSizeCondition → EtaleCoordinatesDerivationCondition_4
def ArithmeticCondition_122 : Prop := CharZeroDerivationCondition_3 → CharZeroSubmoduleCondition_3 → CharZeroGermCondition → PrimeCharPCondition_4 → GermDerivationCondition_11
def MatrixConditionCondition_14 : Prop := PlaceDeterminants.NumberFieldPlaceCondition → PrimesMatrixCondition_2 → PrimesCoeffConditionCondition
def LiftBoundConditionCondition_2 : Prop := CharZeroDerivationCondition_3 → PlaceDeterminants.NumberFieldPlaceCondition → MatrixLinearIndependentCondition_4 → MatrixPrimesCondition_2 → CharZeroGermCondition → PrimeCharPCondition_4 →
  PrimesCoeffConditionCondition → EtaleCoordinatesPrimesCondition_5
def MatrixConditionCondition_13 : Prop := CharZeroGermCondition → CharZeroGermCondition_2 → GermDerivationCondition_7
def MatrixConditionCondition_5 : Prop := PlaceDeterminants.NumberFieldPlaceCondition → PrimesMatrixCondition_2 → CharZeroValuationSubringCondition_7 → MatrixCondition_19 → MatrixLinearIndependentCondition_4 → MatrixExpCondition_3 → PrimesPadicValRatCondition →
  CharZeroGermCondition → PrimeCharPCondition_4 → GermSizeCondition → EtaleCoordinatesCardCondition → MatrixDetNumberFieldCondition → CharZeroGermCondition_2 → EtaleCoordinatesDerivationCondition_4 → GermDerivationCondition_11 →
  EtaleCoordinatesPrimesCondition_5 → GermDerivationCondition_7 → GermDerivationCondition_3

end Arithmetic.V.SharpForm
