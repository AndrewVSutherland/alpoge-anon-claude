import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

structure submoduleInProof_4 (n : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Fin n → K
  D : Basis (Fin n) K (Derivation ℚ K K)
  basis : IsTranscendenceBasis ℚ τ
  dual : ArithmeticCondition_11 D τ
  fg : (⊤ : IntermediateField ℚ K).FG

attribute [instance] submoduleInProof_4.field submoduleInProof_4.charZero

namespace submoduleInProof_4
variable {n r : ℕ} (X : submoduleInProof_4 n)

def FamImpl (s : ℕ) (e : Fin r → X.K) : Prop := r ≤ s ∧ ∀ i, AlgOfSize s X.τ (e i)
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (eNNReal_2 X.D u) ^ m
def ValuationSubringAlgebraMapCondition_2 (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorialImpl n O → ArithmeticCondition_2 O t → ∃ u, X.Le O m f u
def IsDivisorialValuationCondition (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorialImpl n O → ArithmeticCondition_2 O t → ∃ u, (∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def ValuationConditionCondition (O : ValuationSubring X.K) (e : ℕ) (f : X.K) : Prop :=
  ∀ B, 1 ≤ B → (∀ l, O.valuation (X.τ l) ≤ B) → O.valuation f ≤ B ^ e
def ValuationENNRealCondition (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π, O.valuation π < 1 ∧ π ^ L * eNNReal_2 X.D u ≠ 0 ∧ X.ValuationConditionCondition O (2 * n) (π ^ L * eNNReal_2 X.D u)⁻¹)
def MvPolynomialTotalDegreeCondition_7 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, ValuationFilterCondition_3 s X.τ O ∧ AlgOfSize s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end submoduleInProof_4

structure EtaleCoordinates {n : ℕ} (B : submoduleInProof_4 n) : Type 1 where
  Y : submoduleInProof_4 n
  ι : B.K →+* Y.K
  map : ι ∘ B.τ = Y.τ
  r : ℕ
  t : Fin r → Y.K
  a : Y.K

structure SubmoduleLogEtaleCoordinatesRegData (n : ℕ) : Type 1 where
  B : submoduleInProof_4 n
  N : ℕ
  y : Fin N → B.K
  m : ℕ
  log : Set (EtaleCoordinates B)
  reg : Set (EtaleCoordinates B)
  one : ∃ i, y i = 1
  basis : ∀ l, ∃ i, y i = B.τ l
  sub : reg ⊆ log
  nonempty : reg.Nonempty
  ne : ∀ C ∈ log, C.a ≠ 0
  cover : ∀ O : ValuationSubring B.K, (∀ q : ℚ, (q : B.K) ∈ O) → ∃ C ∈ log, ∃ O', ArithmeticCondition_2 O' C.t ∧ O'.comap C.ι = O

namespace SubmoduleLogEtaleCoordinatesRegData
variable {n : ℕ} (P : SubmoduleLogEtaleCoordinatesRegData n)

def CardNatAbsCondition (s : ℕ) : Prop := IndexMatrixCondition s P.B.τ ∧ P.B.FamImpl s P.y ∧ P.m ≤ s ∧
  ∀ C ∈ P.log, IndexMatrixCondition s C.Y.τ ∧ C.Y.FamImpl s C.t ∧ AlgOfSize s C.Y.τ C.a
def SmoothMatrixMembershipCondition (L : ℕ) (f : P.B.K) : Prop := (∀ C ∈ P.log, C.Y.ValuationSubringAlgebraMapCondition_2 C.t (P.m * L) (C.a ^ L * C.ι f)) ∧
  ∀ C ∈ P.reg, C.Y.IsDivisorialValuationCondition C.t (P.m * L) (C.a ^ L * C.ι f)
def CharZeroIsHomogeneousCondition (L : ℕ) (f : P.B.K) : Prop := ∀ i, (∀ C ∈ P.log, C.Y.ValuationSubringAlgebraMapCondition_2 C.t P.m (C.a * C.ι (P.y i * f))) ∧
  ∀ C ∈ P.reg, ∀ O, ArithmeticCondition_2 O C.t → C.Y.ValuationENNRealCondition O L P.m (C.a * C.ι (P.y i * f))
end SubmoduleLogEtaleCoordinatesRegData

def SubmoduleENNRealCondition : Prop := ∀ (n : ℕ) (Y : submoduleInProof_4 n), (∀ (X : submoduleInProof_4 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ →
    (∀ j a, ι (X.D j a) = Y.D j (ι a)) ∧ (∀ u, ι (eNNReal_2 X.D u) = eNNReal_2 Y.D (ι ∘ u)) ∧
    (∀ s a, AlgOfSize s Y.τ (ι a) ↔ AlgOfSize s X.τ a) ∧ ∀ O, ∃ O' : ValuationSubring Y.K, O'.comap ι = O) ∧
  ∀ K : IntermediateField ℚ Y.K, (∀ l, Y.τ l ∈ K) → ∃ (X : submoduleInProof_4 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K

def SubmoduleValuationSubringCondition_4 : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin n) ℚ, Prime q → ArithmeticCondition_2 O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorialImpl n O ∧ ∀ u, aeval X.τ q * eNNReal_2 X.D u ∈ O) ∧
  (∀ l, UpdateCondition_2 X.τ l O → IsDivisorialImpl n O ∧ ∀ u, eNNReal_2 X.D u ∈ O) ∧
  ∀ π ≠ (0 : X.K), IsDivisorialImpl n O → O.valuation π < 1 →
    ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * eNNReal_2 X.D u) u₀

def LogCondition_38 : Prop := ∀ (n e : ℕ) (P : SubmoduleLogEtaleCoordinatesRegData n) (b Δ : P.B.K), P.CharZeroIsHomogeneousCondition (e + 2 * n * P.m + 1) b →
  (∀ C ∈ P.log, ∀ O, ArithmeticCondition_2 O C.t → C.Y.ValuationConditionCondition O e (C.ι Δ) ∧ C.Y.ValuationConditionCondition O e (C.a * C.ι (Δ * b))) →
    P.SmoothMatrixMembershipCondition (e + 2 * n * P.m + 1) (b ^ (e + 2 * n * P.m + 1) * Δ)

variable (G : ℕ → ℕ)

def CharZeroIntermediateFieldCondition_15 : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n), (∃ s, IndexMatrixCondition s X.τ) ∧ ∀ s, IndexMatrixCondition s X.τ →
  ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧ y 1 = 1 ∧ gen y = ⊤ ∧
    y ∘ T = X.τ ∧ X.FamImpl (2 * s + 2) y

def SubmoduleMvPolynomialCondition_7 : Prop := ∀ (s n : ℕ) (X : submoduleInProof_4 n), IndexMatrixCondition s X.τ →
  (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded (G s) H ∧ ∀ O : ValuationSubring X.K, ArithmeticCondition_2 O X.τ →
    O.valuation (aeval X.τ H) = 1 → ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O) ∧
  (∃ (N : ℕ) (e : Fin N → X.K), X.FamImpl (G s) e ∧
    ∀ x, IsIntegral (ring X.τ) x → (∀ l O, UpdateCondition_2 X.τ l O → x / X.τ l ^ s ∈ O) → x ∈ isUnitGtElim e) ∧
  ∀ (N : ℕ) (w : Fin N → X.K) (O : ValuationSubring X.K), X.FamImpl s w →
    ((∀ i, X.τ i ∈ gen w) → ArithmeticCondition_2 O w → ∀ φ ∉ O, ∃ O', ValuationFilterCondition_3 (G s) X.τ O' ∧ ArithmeticCondition_2 O' w ∧ φ ∉ O') ∧
    (ValuationFilterCondition_3 s X.τ O → (∃ l, w l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
      ∀ c : Fin N → ℚ, ∑ i, c i • w i ∈ O → ∑ i, c i * a i = 0)

def AvoidsCenters : Prop := ∀ s n : ℕ, n ≤ s → ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded (G s) H ∧
  (∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → Bounded s c → ∃ c', Bounded (G s) c' ∧ H = c * c') ∧
    ∀ (X : submoduleInProof_4 n) (O : ValuationSubring X.K) (x : X.K), AlgOfSize s X.τ x → X.ValuationConditionCondition O (G s) (aeval X.τ H * x)

def SubmoduleCondition_78 : Prop :=
  ∀ (s n : ℕ) (X Y : submoduleInProof_4 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ → IndexMatrixCondition s Y.τ → IndexMatrixCondition (G s) X.τ

def FamCondition_7 : Prop := ∀ (s n : ℕ) (P : SubmoduleLogEtaleCoordinatesRegData n), P.CardNatAbsCondition s → ∃ (N : ℕ) (e : Fin N → P.B.K), P.B.FamImpl (G s) e ∧
  ∀ f, P.SmoothMatrixMembershipCondition 1 f → f ∈ isUnitGtElim e

def SubmoduleFamCondition_6 : Prop := ∀ (s n m N r : ℕ) (X : submoduleInProof_4 n) (e : Fin N → X.K) (t : Fin r → X.K), IndexMatrixCondition s X.τ → X.FamImpl s e →
  X.FamImpl s t → m ≤ s → ∀ f ∈ isUnitGtElim e, X.ValuationSubringAlgebraMapCondition_2 t m f → ∀ O, ArithmeticCondition_2 O t → ∃ u, X.FamImpl (G s) u ∧ X.Le O m f u

def SubmoduleFamCondition_5 : Prop := ∀ (s n m N r : ℕ) (X : submoduleInProof_4 n) (e : Fin N → X.K) (t : Fin r → X.K) (b : X.K), IndexMatrixCondition s X.τ →
  X.FamImpl s e → X.FamImpl s t → m ≤ s → ¬ X.ValuationSubringAlgebraMapCondition_2 t m b → X.MvPolynomialTotalDegreeCondition_7 (G s) b {f | f ∈ isUnitGtElim e ∧ X.ValuationSubringAlgebraMapCondition_2 t m f}

def SubmoduleValuationSubringCondition_6 : Prop := ∀ (s n m r : ℕ) (X : submoduleInProof_4 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K)
  (u : Fin n → X.K), IndexMatrixCondition s X.τ → X.FamImpl s t → m ≤ s → AlgOfSize s X.τ b → ArithmeticCondition_2 O t → X.FamImpl s u →
  (∀ i, O.valuation (u i) = 1) → eNNReal_2 X.D u ≠ 0 → X.Le O m b u ∨ (∃ u', X.FamImpl (G s) u' ∧
    (∀ i, O.valuation (u' i) = 1) ∧ O.valuation (eNNReal_2 X.D u) < O.valuation (eNNReal_2 X.D u')) ∨
      X.MvPolynomialTotalDegreeCondition_7 (G s) b {f | X.IsDivisorialValuationCondition t m f}

def SubmoduleValuationSubringCondition_5 : Prop := ∀ (s n L m r : ℕ) (X : submoduleInProof_4 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K),
  IndexMatrixCondition s X.τ → X.FamImpl s t → L ≤ s → m ≤ s → AlgOfSize s X.τ b → ArithmeticCondition_2 O t →
    X.ValuationENNRealCondition O L m b ∨ X.MvPolynomialTotalDegreeCondition_7 (G s) b {f | X.IsDivisorialValuationCondition t m f}

def NumberFieldFinrankCondition_27 : Prop := ∀ (s n L N : ℕ) (P : SubmoduleLogEtaleCoordinatesRegData n) (e : Fin (N + 1) → P.B.K), P.CardNatAbsCondition s → P.B.FamImpl s e → L ≤ s →
  (∃ l, ¬ P.CharZeroIsHomogeneousCondition L (e l)) → ∃ e' : Fin N → P.B.K, P.B.FamImpl (G s) e' ∧ (∀ i, e' i ∈ isUnitGtElim e) ∧
    ∀ f ∈ isUnitGtElim e, (∀ i, P.SmoothMatrixMembershipCondition 1 (P.y i * f)) → f ∈ isUnitGtElim e'

def FamAlgOfSizeCondition_5 : Prop := ∀ (s n L N : ℕ) (P : SubmoduleLogEtaleCoordinatesRegData n) (e : Fin N → P.B.K), P.CardNatAbsCondition s → P.B.FamImpl s e → L ≤ s →
  ∀ f ∈ isUnitGtElim e, f ≠ 0 → (∀ i, P.SmoothMatrixMembershipCondition 1 (P.y i * f)) → ∃ b ∈ isUnitGtElim e, b ≠ 0 ∧ AlgOfSize (G s) P.B.τ b ∧ P.CharZeroIsHomogeneousCondition L b

def AlgOfSizeCondition_2 : Prop := ∀ (s n : ℕ) (P : SubmoduleLogEtaleCoordinatesRegData n) (f : P.B.K), P.CardNatAbsCondition s → f ≠ 0 → (∀ i, P.SmoothMatrixMembershipCondition 1 (P.y i * f)) →
  ∃ (L : ℕ) (F : P.B.K), 0 < L ∧ L ≤ G s ∧ F ≠ 0 ∧ AlgOfSize (G s) P.B.τ F ∧ P.SmoothMatrixMembershipCondition L F

def LogConditionLiftCondition : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → SubmoduleENNRealCondition
def LogConditionLiftCondition_2 : Prop := CharZeroIntermediateFieldCondition_15 → ValuationSubringMvPolynomial_7 → ExpPrimesCondition → SubmoduleValuationSubringCondition_4
def LogConditionLiftCondition_3 : Prop := SubmoduleValuationSubringCondition_4 → LogCondition_38
def LiftCutOutInWeightCondition : Prop := CharZeroIntermediateFieldCondition_15 → ∀ G G', Lift G G' → FamMvPolynomialCondition G → FamIsIntegralCondition G → ValuationSubringFamCondition G → CutOutInWeightImpl G →
  SubmoduleMvPolynomialCondition_7 G'
def AvoidsCentersCondition : Prop := ∀ G G', Lift G G' → AvoidsCenters G'
def LiftSubmoduleConditionCondition : Prop := SubmoduleENNRealCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → IsHomogeneousGenCondition_2 G → SubmoduleCondition_78 G'
def LiftAvoidsCentersCondition_3 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → SubmoduleENNRealCondition → SubmoduleValuationSubringCondition_4 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  SubmoduleMvPolynomialCondition_7 G → AvoidsCenters G → FamCondition_7 G'
def LiftCondition_158 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → SubmoduleMvPolynomialCondition_7 G → SubmoduleFamCondition_6 G → SubmoduleFamCondition_5 G'
def LiftCondition_152 : Prop := EtaleCoordinatesAlgOfSizeCondition → CharZeroValuationSubringCondition_32 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → AppSubMatrixDistribSMulData G → DerivationIntermediateFieldCondition G → SubmoduleValuationSubringCondition_6 G'
def LiftLogConditionCondition : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → SubmoduleValuationSubringCondition_6 G → SubmoduleValuationSubringCondition_5 G'
def ArithmeticFixedDegreeCondition_4 : Prop := SubmoduleENNRealCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SubmoduleMvPolynomialCondition_7 G → SubmoduleFamCondition_5 G → SubmoduleValuationSubringCondition_5 G →
  NumberFieldFinrankCondition_27 G'
def LogConditionLiftCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldFinrankCondition_27 G → FamAlgOfSizeCondition_5 G'
def LogConditionLiftCondition_5 : Prop := SubmoduleENNRealCondition → LogCondition_38 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → AvoidsCenters G → FamCondition_7 G →
  FamAlgOfSizeCondition_5 G → AlgOfSizeCondition_2 G'

end Arithmetic.MilnorWood.Cone
