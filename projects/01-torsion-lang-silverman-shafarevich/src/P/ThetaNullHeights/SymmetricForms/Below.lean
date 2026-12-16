module
public import P.ThetaNullHeights.SiegelMatrices.LabelLin
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionJumpAckCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype Matrix

def CharZeroMatrixCondition_3 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] [Finite τ] (k : ℕ)
  (B : τ → Matrix (Fin k) (Fin k) F), (∀ t, (B t).IsSymm) → (∀ x, (∀ t, B t *ᵥ x = 0) → x = 0) →
    ∃ N ∈ Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t}), N.det ≠ 0

def addLeCard {E τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] {g : ℕ} (B : τ → Matrix (Fin g) (Fin g) F)
    (H : E → Fin g → F) (q : τ → E × E) : F := (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2).det

def MatrixGtColCondition {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) : Prop :=
  matrixGt N col ≠ 0 ∧ ∀ col' : Fin (k + 1) → κ, matrixGt N col' = 0

variable (G : ℕ → ℕ)

def NumberFieldMatrixCondition_55 : Prop := ∀ (s g : ℕ) (θ E τ F : Type) [Fintype θ] [Fintype E] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (y : θ → F) (v : τ → θ → F) (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F)
  (r : θ × E × E × θ → F), card θ + card τ ≤ s → addLeCard B H ≠ 0 → (∀ a e e', ∑ c, r (a, e, e', c) * y c = 0) →
  (∀ a e e' t, y a ^ 2 * (H e ⬝ᵥ B t *ᵥ H e') = ∑ c, r (a, e, e', c) * v t c) → y ≠ 0 →
    logHeight (addLeCard B H) + (2 * card τ + 1) * logHeight y ≤
      logHeight (algebraicIndependentIdentity y v) + card τ * logHeight r + G s * finrank ℚ F

def NumberFieldMatrixCondition_42 : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [NumberField F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E) (A : ℝ),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  MatrixGtColCondition N col → MvPolynomialIsHomogeneousCondition_10 H ((2 * card τ - 2) * k) A →
    addLeCard B H ≠ 0 ∧ 2 * logHeight (matrixGt N col) + A ≤ k * logHeight (addLeCard B H) + G s * finrank ℚ F

def ConeConditionCondition_4 : Prop := ConeCondition_7 fun N d n => G (N + d + n)

def ArithmeticAbelianHeightsCondition_82 (p : ℕ) {α S : Type} [Field S] (O : ValuationSubring S) (x ξ : α → S) (a : α) : Prop :=
  x a ≠ 0 ∧ ∀ b, x b / x a ∈ O ∧ (x a ^ p * ξ b - x b ^ p * ξ a) / x a ^ (2 * p) ∈ O

def PrimeSubfieldCondition_22 (s ρ b : ℕ) {ι α β γ K : Type} [Field K] [CharZero K] (w : ι → K) (θ : α → ι) (u : β → ι)
    (v : γ → ι) : Prop := ∀ (p : ℕ) [Fact p.Prime], s < p → ∀ (d : ℕ) (z : Fin d → ι → ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
  (∀ j, Specialises w (z j)) → ∃ c : MvPolynomial ι (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p), (∀ j, aeval (z j) c ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S] (O : ValuationSubring S) (x : ι → S) δ a,
      Specialises w x → AevalMvPolynomialCondition p (EffectiveAlgebra.evalEqZero_4 w) x δ → ArithmeticAbelianHeightsCondition_82 p O (x ∘ θ) (fun b => δ (X (θ b))) a →
        ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))

def PrimeCharPCondition_18 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (s ρ b : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.FamImpl s w →
  card α + card β + card γ + ρ + b ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
  PrimeSubfieldCondition_22 s ρ b w θ u v → ∀ (F : Type) [Field F] [NumberField F] (x : ι → F), finrank ℚ F ≤ s →
    Specialises w x → Exceptional (G s) (x ∘ θ ∘ T) ∨ logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

structure FilterCondition (s : ℕ) (E : FieldCharZeroCharZeroQuotData) [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F] (w : ι → E.K) (a₀ : ι)
    (T : E.τ → ι) (aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K) (x : ι → F) (v : E.τ → ι → F) : Prop where
  evalEqZero_3 : E.FamImpl s w
  one : w a₀ = 1
  free : w ∘ T = E.y
  dual : ∀ t t', aevalEqPolynomial t (E.y t') = if t = t' then 1 else 0
  specialisesGtElim : Specialises (Sum.elim w fun q : E.τ × ι => aevalEqPolynomial q.1 (w q.2)) (Sum.elim x fun q => v q.1 q.2)

def DepBoxCondition : Prop := ∀ (s g b k : ℕ) (𝒞 : Cone) (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (E : FieldCharZeroCharZeroQuotData) [DecidableEq E.τ] [Nonempty E.τ]
  (F : Type) [Field F] [NumberField F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) a₀ (T : E.τ → 𝒞.θ) aevalEqPolynomial (x : 𝒞.θ ⊕ 𝒞.η → F) v E₀
  (col : Fin k → E.τ × 𝓗.E), 𝓗.SizedImpl s → 𝓗.ModelCondition → b ≤ s → 𝓗.PrimeSubfieldCondition b s → finrank ℚ F ≤ s →
  FilterCondition s E w (.inl a₀) (.inl ∘ T) aevalEqPolynomial x v → 𝓗.AevalIsUnitCondition w → aeval w (𝓗.D E₀) ≠ 0 → (∃ f, aeval w (𝒞.W f) ≠ 0) →
  MatrixGtColCondition (fun e q => 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial q.1 (w l)) e q.2) col →
  let π := matrixGt (fun e (q : E.τ × 𝓗.E) => 𝓗.conjIdentity x a₀ (v q.1) e q.2) col
  Exceptional (G s) (x ∘ .inl ∘ T) ∨ logHeight (fun E => aeval x (𝓗.D E)) +
    (g - k) * logHeight (fun f => aeval x (𝒞.W f)) ≤ logHeight π + (g - k) * (𝒞.k₁ + 1) * logHeight (x ∘ .inl) +
      (logHeight π + logHeight (x ∘ .inl) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

def NumberFieldFinrankCondition_243 : Prop := ∀ (s : ℕ) (θ : Type) [Fintype θ] (E : FieldCharZeroCharZeroQuotData) [DecidableEq E.τ] (L L' : Type) [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (w : θ → E.K) a₀ T aevalEqPolynomial (y : θ → L) (v : E.τ → θ → L'),
  finrank ℚ L ≤ s → FilterCondition s E w a₀ T aevalEqPolynomial (algebraMap L L' ∘ y) v → Exceptional (G s) (y ∘ T) ∨
    logHeightFinrank_3 L (algebraicIndependentIdentity (algebraMap L L' ∘ y) v) ≤
      (card E.τ + 1 + 1 / (s + 1 : ℝ)) * logHeight y + Real.log |(discr L : ℝ)| + G s

def CharZeroMvPolynomialCondition_62 : Prop := ∀ (s : ℕ) (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (a₀ : ι), card ι ≤ s → (∀ i, Bounded s (ρ i)) → AevalPderivCondition T ρ x → x a₀ = 1 →
  Exceptional (G s) (fun t : T => x t) ∨ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K)
    (h : AlgebraicIndependent ℚ fun t : T => w t) (aevalEqPolynomial : T → Derivation ℚ K K) (v : T → ι → F),
      FilterCondition (G s) (FieldCharZeroCharZeroQuotData.mk K T _ h) w a₀ Subtype.val aevalEqPolynomial x v

def powLeAdd (g n : ℕ) : ℕ := 100 * (g + 1) ^ 2 * (n + 1)

def ArithmeticAbelianHeightsCondition_39 (P : ∀ (_ _ _ : ℕ) (θ η L L' : Type) [Fintype θ] [Fintype η] [Field L] [NumberField L] [Field L'],
    (θ → L) → (θ ⊕ η → L') → Prop) : Prop :=
  ∀ (s g n b : ℕ) (𝒞 : Cone) (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀, 𝓗.SizedImpl s → 𝓗.ModelCondition → b + n ≤ s → 𝓗.PrimeSubfieldCondition b s →
    𝓗.ValuationCondition (powLeAdd g n) s y x a₀ E₀ → P s g n 𝒞.θ 𝒞.η L L' y x

def BelowInProof (g n C : ℕ) {θ L : Type} [Field L] [NumberField L] (y : θ → L) : Prop :=
  2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C

def MatrixTranslateIsSymmPhaseCases : Prop := ArithmeticAbelianHeightsCondition_39 fun s g n θ η _ _ _ _ _ _ _ y x => ∀ s', s ≤ s' → ∀ (T : Finset (θ ⊕ η))
  (ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ), (∀ t ∈ T, t.isLeft) → (∀ i, Bounded s' (ρ i)) → AevalPderivCondition T ρ x →
    Exceptional (G s') (fun t : T => x t) ∨ BelowInProof g n (G s') y

def BelowCondition : Prop := ArithmeticAbelianHeightsCondition_39 fun s g n _ _ _ _ _ _ _ _ _ y _ => BelowInProof g n (G s) y

def BallEtaleSizedIteratesData : Prop := EffectiveAlgebra.PairFilterLogUpdateCommData G ∧ EffectiveAlgebra.CharZeroIntermediateFieldCondition_2 G ∧ EffectiveAlgebra.CharZeroDerivationCondition G ∧ EffectiveAlgebra.FamNatAbsCondition G ∧
  EffectiveAlgebra.FamIsAlgebraicCondition_2 G ∧ EffectiveAlgebra.MvPolynomialCardCondition_30 G

def LiftBelowConditionCondition_2 : Prop := ∀ G G', Lift G G' → NumberFieldMatrixCondition_55 G'
def LiftBelowConditionCondition : Prop := ∀ G G', Lift G G' → BallEtaleSizedIteratesData G → V.EffectiveLogDerivatives.ArithmeticCondition_69 G → NumberFieldFinrankCondition_243 G'
def LiftBelowConditionCondition_3 : Prop := ∀ G G', Lift G G' → BallEtaleSizedIteratesData G → CharZeroMvPolynomialCondition_62 G'
def PairConditionCondition : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → MatrixTranslateIsSymmPhaseCases G → BelowCondition G'

end Arithmetic.AbelianHeights.ThetaNullHeight
