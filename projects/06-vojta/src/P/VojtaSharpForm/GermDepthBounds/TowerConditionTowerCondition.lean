import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition2
import P.EffectiveVojtaInequality.SizeArithmetic.Germ
import P.AbcPolynomialMethod.AbcStatements.FiveExponentials
import P.VojtaSharpForm.GermDepthBounds.TowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety
open AbcStatement (tower)
open Fintype (card)

def logInProof (N : ℕ+) (S : ℕ) : ℕ+ := (N * factorial (2 ^ S)) ^ S

section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)

def derivationInProof_14 (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j

def rangeDerivation (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = foldrInProof_2 (derivationInProof_14 D (t ∘ I)) L h}

def ValuationSubringValuationCondition_17 (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, ArithmeticCondition_2 O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * matrixDet_2 D u)
end

def Germ.LogNormCondition {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : Place F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ matrixDet_2 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (matrixDet_2 𝒢.D u))) - normNormFinrank w (𝒢.z.val ∘ u) + Real.log (w.bound N)

def NumberFieldGermCondition_3 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.IntermediateFieldValMaskMaskData a 2 L 3 → 2 ^ (L + dimInProof a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.CoeffEvalCondition 2 L u) → Exceptional (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : Place F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.LogNormCondition Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)

def CharZeroGermCondition_5 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.IntermediateFieldValMaskMaskData a X L 3 → (∀ l, 𝒢.CoeffEvalCondition X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, SizedImpl X L 𝒢.T f → 𝒢.CoeffEvalCondition X L f

def CharZeroAlgebraicIndependent : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | AlgOfSize g T f}.Finite ∧ {f | AlgOfSize g T f}.ncard ≤ size (dimInProof g 2)

def CharZeroGermCondition_11 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.IntermediateFieldValMaskMaskData a X L 4 → s ≤ a → (∀ j, 𝒢.CoeffEvalCondition X L (t j)) → 𝒢.CoeffEvalCondition X L h → (rangeDerivation 𝒢.D t h).Finite ∧
    (rangeDerivation 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ rangeDerivation 𝒢.D t h, 𝒢.CoeffEvalCondition X (L + dimInProof a 4) u

def NumberFieldGermCondition : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.CoeffEvalCondition 2 L (y i)) → (∀ j, 𝒢.CoeffEvalCondition 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, ArithmeticCondition_2 O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : Place F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (logInProof N (size (L + dimInProof a 4))) * w.norm (𝒢.z.val (b j))

def NumberFieldGermCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.IntermediateFieldValMaskMaskData a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.CoeffEvalCondition 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, ArithmeticCondition_2 O (t i)) →
    ∀ w : Place F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (logInProof 1 (size (L + dimInProof a 5)))

def NumberFieldGermCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : Place F) (N : ℕ+), 𝒢.IntermediateFieldValMaskMaskData a 2 L 3 → (∀ j, 𝒢.CoeffEvalCondition 2 L (t j)) → 𝒢.CoeffEvalCondition 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * logInProof N (size (L + dimInProof a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.CoeffEvalCondition 2 L u) → ValuationSubringValuationCondition_17 𝒢.D Φ t b →
      𝒢.LogNormCondition Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.logNorm)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, ArithmeticCondition_2 O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * arithmeticEqMvPolynomial 𝒢.D (t ∘ I))) →
      𝒢.LogNormCondition (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))

def NumberFieldGermCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.CoeffEvalCondition 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.CoeffEvalCondition 2 L (f i)) → (∀ l, 𝒢.CoeffEvalCondition 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), ArithmeticCondition_2 O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : Place F → Fin q) (N : ℕ+),
    (∀ (w : Place F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + dimInProof a 3) * ((∑ᶠ w : Place F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (logInProof N (size (L + dimInProof a 5)) : ℕ)))

def NumberFieldPointCondition_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (F : Type) [Field F] [Algebra k F]
  (P : V.Point F), ∃ z : Arithmetic.V.PointImpl V.K F, z.val = P.value ∧ (∀ f, f ∈ z.A ↔ RegAt P.pt f) ∧ EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z ∧
    Subfield.closure (z.A : Set V.K) = ⊤

def NumberFieldBasisCondition_10 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, ArithmeticCondition_2 O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.Divisor) (φ κ : V.K), K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ) → K.EqnCondition_3 (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, ArithmeticCondition_2 O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * arithmeticEqMvPolynomial aevalEqPolynomial (𝒜.t i ∘ I))) ∧
      ∀ (D : V.Divisor) (h : V.K), D.IsClosedPresheafCondition → D.EqnCondition_3 (𝒜.U i) h →
        ValuationSubringValuationCondition_17 aevalEqPolynomial (rangeDerivation aevalEqPolynomial (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.Divisor) (m : ℕ) (f σ : V.K), A.EqnCondition_3 (𝒜.U i) f → A.WittVectorMvPolynomialCondition m σ →
      ∀ O : ValuationSubring V.K, ArithmeticCondition_2 O (𝒜.t i) → σ * f ^ m ∈ O

def dimLog (g j : ℕ) : ℕ := 2 ^ dimInProof g 5 + (Nat.log 2 (j + 1) + 1)

def ErrDimLogCondition : Prop := ∀ e err, MvPolynomialCardCondition_34 e err →
  NumberFieldDimCondition_2 (fun g j d => e g (dimLog g j) d + tower 3 (dimInProof g 3))
    fun g j d L => err g (dimLog g j) d L + (d * tower 4 (dimInProof g 4) : ℕ)

def ErrCondition_4 : Prop := NumberFieldPlaceCondition → CharZeroGermCondition → PrimeCharPCondition_4 → InrInlCarrier → ∀ e err, MvPolynomialCardCondition_34 e err → NumberFieldGermCondition_3 e err
def LangConditionCondition_3 : Prop := CharZeroGermCondition → InrInlCarrier → CharZeroGermCondition_5
def LangCondition_18 : Prop := CharZeroGermCondition → PrimeCharPCondition_4 → CharZeroGermCondition_11
def LangCondition_2 : Prop := NumberFieldPlaceCondition → CharZeroGermCondition → CharZeroIsTranscendenceBasis_3 → NumberFieldGermCondition
def LangCondition_14 : Prop := NumberFieldPlaceCondition → CharZeroGermCondition → NumberFieldGermCondition → NumberFieldGermCondition_7
def LangCondition_3 : Prop := NumberFieldPlaceCondition → CharZeroGermCondition → PrimeCharPCondition_4 → NumberFieldGermCondition → NumberFieldGermCondition_4
def LangErrCondition : Prop := NumberFieldPlaceCondition → MonotoneConditionCondition → MvPolynomialBoundedDegreeCondition → IntermediateFieldSubmoduleMatrixData LangImpl.NumberFieldPolynomialCondition → CharZeroGermCondition → InrInlCarrier →
  NumberFieldGermCondition → NumberFieldGermCondition_2
def ErrCondition_5 : Prop := ValuationSubringAlgebraMapCondition_7 → RankDimCondition → NumberFieldCharZeroCondition → NumberFieldAffineOpensCondition_2 → NumberFieldAffineOpensCondition_3 →
  NumberFieldBasisCondition_10
def ErrCondition_2 : Prop := NumberFieldPlaceCondition → NumberFieldDimCondition → CharZeroGermCondition → NumberFieldPointCondition_3 → NumberFieldBasisCondition_10 → CharZeroGermCondition_5 → CharZeroAlgebraicIndependent →
  CharZeroGermCondition_11 → NumberFieldGermCondition_7 → NumberFieldGermCondition_4 → NumberFieldGermCondition_2 → (∀ e err, MvPolynomialCardCondition_34 e err → NumberFieldGermCondition_3 e err) →
  ErrDimLogCondition
def TowerConditionArithmeticCondition : Prop := NumberFieldPlaceCondition → NumberFieldDimCondition → NumberFieldPointCondition_3 → NumberFieldBasisCondition_10 → NumberFieldGermCondition_7 → NumberFieldPointCondition fiveExponentials
def TowerConditionArithmeticCondition_2 : Prop := ErrDimLogCondition → TowerCondition_5 → NumberFieldPointCondition fiveExponentials → ArithmeticCondition_32 ∧ ArithmeticCondition_137
def TowerConditionTowerCondition : Prop := CharZeroGermCondition → GermSizeCondition → CharZeroGermCondition_4 → InrInlCarrier → TowerCondition_5 →
  EffectiveLogDerivatives.MvPolynomialCardCondition_7 towerInProof_2 towerInProof_2
def TowerConditionTowerCondition_2 : Prop := MvPolynomialBoundedDegreeCondition → TowerCondition_5 → EffectiveLogDerivatives.NumberFieldFinrankCondition_79 towerInProof_2 towerInProof_2

end Arithmetic.V.SharpForm
