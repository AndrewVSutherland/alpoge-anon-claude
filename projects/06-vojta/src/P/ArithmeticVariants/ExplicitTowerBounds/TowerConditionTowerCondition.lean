import P.ArithmeticVariants.SharpInequalityAssembly.VariantsConditionCondition
import P.ArithmeticVariants.GrowthSteps.Regular
import P.AbcRelativeForms.EtaleCharts.Height

noncomputable section
namespace Arithmetic.PointsImpl
open MvPolynomial NumberField Module Height Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl MatrixCardCondition_2 FinitePlaceInfinitePlaceCondition)
open AbcStatement (ht tower)
open Fintype (card)

def MvPolynomialCardCondition_4 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), TangentImpl ρ x v →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * sizeMvPolynomial (E g) F

def TowerCondition : Prop := MvPolynomialCardCondition_4 fun g => tower 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def NumberFieldCardCondition_3 (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A → Exceptional (Y g) (x ∘ .inl) ∨
    (MvPolynomialAevalCondition_2 (G g) (Y g * (heightImpl c₀ + cfInProof_2 F)) fun i => x (.inl (𝓛.e i))) ∨
    MatrixCardCondition_2 𝓛 c₀ x A (G g) (Y g * (heightImpl c₀ + cfInProof_2 F))

def NumberFieldCardCondition_27 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ germInProof_16, 𝒮.TotalDegreeRegularCondition ρ (algebraMap F E ∘ c) n z q t₀ germInProof_16 → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + cfInProof_2 F)) ∧
    𝒮.ValuationIdentityElimCondition (algebraMap F E ∘ c) t₀ germInProof_16 (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.RegularImpl c t ϑ → ∀ b, 𝒮.AevalCoordCondition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.adjugateEqPerm c t ϑ I ≠ 0 →
      (∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
          w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
          w (𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + cfInProof_2 F))

def MvPolynomialCardCondition_41 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  MvPolynomialAevalCondition_2 (G g) (G g * heightImpl c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : FieldCharZeroCharZeroData γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.CardNatAbsCondition ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * heightImpl c₀) ∧ 𝒮.IsAdmissibleImpl ρ c 𝓛.e ∧ 𝒮.RegularImpl c t ϑ ∧ 𝒮.coordImpl c t ϑ = x ∧
    QuotOfSize (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (germInProof_16 : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.RegularImpl (algebraMap F E ∘ c) t₀ germInProof_16 →
      𝒮.ValuationIdentityElimCondition (algebraMap F E ∘ c) t₀ germInProof_16 (fun b k => algebraMap F E (z b k)) →
        MvPolynomialAevalCondition_2 (G g) (G g * (heightImpl c₀ + |h|)) t ∨ 𝒮.ValuationIdentityElimCondition c t ϑ z

def NumberFieldCardCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A →
  (MvPolynomialAevalCondition_2 g h fun i => x (.inl (𝓛.e i))) → ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 σ r) (c' : renameInProof_8.γ → F) (A' : _), renameInProof_8.CardNatAbsCondition (G g) ∧
    EtalePointTangentFrames renameInProof_8 c' x V A' ∧ renameInProof_8.s < 𝓛.s ∧ heightImpl c' ≤ heightImpl c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → renameInProof_8.ρ i = rename .inr f

def NumberFieldCardCondition_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * heightImpl c₀

def MvPolynomialBoundedDegreeCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, Bounded g (ρ i)) →
  (∀ l, x l ≠ 0) → TangentImpl ρ x v → ∃ (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.CardNatAbsCondition g ∧
    EtalePointTangentFrames 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ heightImpl c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def PrimeSubmoduleCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A → ∑ i, ht (x i) = H → FinitePlaceInfinitePlaceCondition x V (H / k) → logFinrank (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (heightImpl c₀ + η) ≤ H →
    Exceptional (2 ^ G g) (x ∘ .inl) ∨ ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 σ r) (c' : renameInProof_8.γ → F) (A' : Matrix (Fin renameInProof_8.s) (σ ⊕ Fin r) F),
      renameInProof_8.CardNatAbsCondition (G^[3] g) ∧ EtalePointTangentFrames renameInProof_8 c' x V A' ∧ renameInProof_8.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → renameInProof_8.ρ i = rename .inr f) ∧
      heightImpl c' ≤ heightImpl c₀ + G^[3] g * max (2 ^ G g * (heightImpl c₀ + η)) (H / ((Q : ℝ) + 1))

def NumberFieldMvPolynomialCondition_115 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → TangentImpl ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + logFinrank (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  FinitePlaceInfinitePlaceCondition x (Matrix.of v) ((∑ l, ht (x l)) / k) → Exceptional (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def NumberFieldInfinitePlaceCondition_34 : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, matrixDet_3 x v (a w) ≠ 0) →
  (∀ w, matrixDet_3 x v (b w) ≠ 0) →
    FinitePlaceInfinitePlaceCondition x' (Matrix.of v') (infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def NumberFieldMvPolynomialCondition_61 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, Bounded g (ρ i)) →
  TangentImpl ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded (2 * g) (ρ' i)) ∧
      TangentImpl ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def HeightTransferCondition_3 : Prop := NumberFieldAbcStatementCondition → NumberFieldCardCondition_27
def HeightTransferCondition_2 : Prop := EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.CharZeroPointCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldQuotOfSizeCondition G →
  CharZeroMvPolynomialCondition_4 a G → IsHomogeneousGenCondition_2 a G → PolynomialMvPolynomialCondition_3 G → NumberFieldMvPolynomialCondition_21 a G → MvPolynomialCardCondition_41 a G'
def HeightTransferCondition_4 : Prop := NumberFieldLogFinrankCondition → PolynomialElimination.HeightTransferImpl → PolynomialElimination.EtaleCoordinatesDerivationCondition_2 → NumberFieldCardCondition_27 →
  ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → MvPolynomialCardCondition_41 a G → CharZeroIsAlgClosedCondition_54 a G → CardMvPolynomialCondition_11 a G → CardMvPolynomialCondition_9 a G →
  NumberFieldCardCondition_3 a G' fun g => 2 ^ G' g
def CutOutInWeightLangCondition : Prop := PrimeCharPCondition.CutOutInWeightImpl → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldCardCondition_18 a G'
def LangRelativeFormCondition : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → LangImpl.NumberFieldPolynomialCondition G → CharZeroMvPolynomialCondition_4 a G → NumberFieldCardCondition_24 a G'
def RelativeFormVariantsCondition : Prop := NumberFieldLogFinrankCondition → ∀ a G, MonotoneCondition a G → (NumberFieldCardCondition_3 a G fun g => 2 ^ G g) →
  RelativeForm.NumberFieldCardCondition a G → NumberFieldCardCondition_18 a G → PrimeSubmoduleCondition_4 a G
def VariantsCondition : Prop := NumberFieldLogFinrankCondition → MvPolynomialBoundedDegreeCondition_10 → Variants.Toolkit.PrimeCharPCondition.ArithmeticVariantsCondition_31 → ∀ a G, MonotoneCondition a G →
  PrimeSubmoduleCondition_4 a G → NumberFieldCardCondition_24 a G → NumberFieldMvPolynomialCondition_115 a G
def TowerConditionCondition : Prop := UltrafilterLogDerivatives.mvPolynomialMatrix.AbsoluteValueMatrixCondition_2 → NumberFieldInfinitePlaceCondition_34
def TowerConditionTowerCondition : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → IntermediateFieldSubmoduleMatrixData NumberFieldQuotOfSizeCondition → IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_9 → NumberFieldInfinitePlaceCondition_34 →
  NumberFieldMvPolynomialCondition_61 → SizeDepthCondition_2 → (∀ a, NumberFieldMvPolynomialCondition_115 a (arithmeticInProof a)^[9 ^ 9]) → TowerCondition

end Arithmetic.PointsImpl
