module
public import P.AbcPolynomialMethod.AbcStatements.VarietyAtlas
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety

def NumberFieldPlaceCondition : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : Place F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : Place F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.logNorm ∧
    (w.bound N ≠ 1 → w.logNorm ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : Place F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : Place F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : Place F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (x i))

open Classical in
def normNormFinrank {F ι : Type} [Field F] [NumberField F] (w : Place F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.logNorm else 0

def KaehlerDifferentialCondition_2 {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (aevalEqPolynomial : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, ArithmeticCondition_2 O t →
  ∃ u : Fin n → K, (∀ i, AlgOfSize g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => aevalEqPolynomial j (u i) / u i).det)

def PairNumberFieldCondition_3 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  AlgebraicIndependentAlgOfSize g P T → HeightBounds.ArithmeticEffectiveFormCondition P T → ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F),
    AlgOfSizeCondition (e g (finrank ℚ F)) (P.x ∘ T) z → Exceptional (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : Place F → ℝ, ℓ.support.Finite → (∀ w : Place F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧
      P.matrixDet u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) +
        Real.log (w.bound (factorial g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def ArithmeticCondition_139 : Prop := PairNumberFieldCondition_3 (atSum G) fun g d L => L + G (g + d)
def ArithmeticCondition_187 : Prop := PairNumberFieldCondition_3 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def NumberFieldGermCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.FamImpl g a → E.FamImpl g b → (∀ O : ValuationSubring E.K, ArithmeticCondition_2 O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl E.K F) (w : Place F), AlgOfSizeCondition (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (factorial g)) → ∃ j, 1 ≤ w.bound (factorial (G g)) * w.norm (z.val (b j))

def NumberFieldGermCondition_4 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  AlgebraicIndependentAlgOfSize g P T → HeightBounds.ArithmeticEffectiveFormCondition P T → s ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → AlgOfSize g (P.x ∘ T) b →
  KaehlerDifferentialCondition_2 g (P.x ∘ T) P.aevalEqPolynomial t b → ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F),
    AlgOfSizeCondition (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧ P.matrixDet u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.matrixDet u))) + Real.log (w.bound (factorial (G g)))

def PairAlgOfSizeCondition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  AlgebraicIndependentAlgOfSize g P T → HeightBounds.ArithmeticEffectiveFormCondition P T → s ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → AlgOfSize g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, ArithmeticCondition_2 O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * arithmeticEqMvPolynomial P.aevalEqPolynomial (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F),
    AlgOfSizeCondition (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize (G g) (P.x ∘ T) (u i)) ∧ P.matrixDet u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + Real.log (w.bound (factorial (G g)))

def NumberFieldGermCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), AlgebraicIndependentAlgOfSize g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, AlgOfSize g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ AlgOfSize g (P.x ∘ T) (a i)) →
  (∀ l, AlgOfSize g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), ArithmeticCondition_2 O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), AlgOfSizeCondition (G g) (P.x ∘ T) z →
    Exceptional (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : Place F → Fin q,
      (∀ (w : Place F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (factorial g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : Place F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)

def PrimeWittVectorCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∈ (𝒜.U 0).1 → ∃ z : PointImpl V.K F,
    z.val = P.value ∧ ∀ g, 𝒜.CardNatAbsCondition g → Exceptional (G g) (P.value ∘ 𝒜.τ) ∨ AlgOfSizeCondition g 𝒜.τ z

def NumberFieldBasisCondition_9 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.Divisor) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.CardNatAbsCondition g →
  (∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ) →
  K.EqnCondition_3 (𝒜.U i) κ → D.IsClosedPresheafCondition → 𝒜.GroundMvPolynomialMonicDownData g D i h → KaehlerDifferentialCondition_2 (G g) 𝒜.τ aevalEqPolynomial (𝒜.t i) (κ / φ * h)

def NumberFieldDimCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, AlgOfSize g τ f) ∧
    ∃ aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0

def LangCondition_2 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamValuationSubringCondition G → NumberFieldGermCondition G'
def LiftLangConditionCondition : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G →
  (mvPolynomialMatrix.PairCardCondition_2 G → ArithmeticCondition_139 G') ∧ (HeightBounds.PairCardCondition G → ArithmeticCondition_187 G')
def LangCondition_3 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → NumberFieldGermCondition G → NumberFieldGermCondition_4 G'
def LiftLangCondition_3 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → NumberFieldGermCondition G → PairAlgOfSizeCondition G'
def LangErrCondition : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → NumberFieldGermCondition G → LangImpl.PairAlgebraicIndependentCondition_2 G →
  NumberFieldGermCondition_2 G'
def LiftCondition_184 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PrimeWittVectorCondition G'
def LiftCondition_21 : Prop := NumberFieldAffineOpensCondition_3 → RankDimCondition → NumberFieldCharZeroCondition →
  ∀ G G', ClosedConditionDimCondition 1 G G' → SizeCalculus.ModelCondition G → NumberFieldBasisCondition_9 G'
def LiftCondition_24 : Prop := RankDimCondition → NumberFieldCharZeroCondition_9 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → NumberFieldDimCondition
def TowerConditionArithmeticCondition : Prop := NumberFieldPlaceCondition → ValuationSubringAlgebraMapCondition_7 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → NumberFieldGermCondition G →
  PrimeWittVectorCondition G → NumberFieldPointCondition G'
def LiftCondition_4 : Prop := NumberFieldPlaceCondition → NumberFieldDimCondition → RankDimCondition → NumberFieldCharZeroCondition → NumberFieldAffineOpensCondition_2 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PrimeWittVectorCondition G → NumberFieldPointCondition G → NumberFieldBasisCondition_9 G → NumberFieldGermCondition_4 G →
    PairAlgOfSizeCondition G → NumberFieldGermCondition_2 G →
      (ArithmeticCondition_139 G → NumberFieldPointCondition_2 G') ∧ (ArithmeticCondition_187 G → NumberFieldPointCondition_5 G')

end Arithmetic.CompleteVarieties
