import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters
import P.PointedCurveHeights.RootDifferenceHeights.FinitePlaceDiscr

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic.V.EffectiveForm TupleHeightInequality CoversAndRothBounds

abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place
variable {F : Type} [Field F] [NumberField F]

def norm : Place F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def normFinrank : Place F → ℝ
  | .inl _ => 0
  | .inr v => log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

open Classical in
def normNormFinrank {ι : Type} (w : Place F) (u : ι → F) : ℝ := if ∃ i, w.norm (u i) ≠ 1 then w.normFinrank else 0
end Place

def factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

structure FieldPointAbsoluteValueStrictData (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def FieldPointAbsoluteValueStrictData.val {K F : Type} [Field K] [Field F] (z : FieldPointAbsoluteValueStrictData K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

section
variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]

def IntermediateFieldAdjoinCondition_14 (v : E → ℝ) (T : Set E) : Prop := ∀ a ∈ IntermediateField.adjoin F T, ∃ b : F, v a = v (algebraMap F E b)

def AlgebraMapPlaceCondition [NumberField E] (v : FinitePlace E) (c : ℝ) : Prop :=
  ∃ a ≠ (0 : F), v (algebraMap F E a) < 1 ∧ c ≤ Place.normFinrank (.inr v) + log (v (algebraMap F E a))
end

namespace submoduleInProof_4
variable {n : ℕ} (X : submoduleInProof_4 n) {E : Type} [Field E] (z : FieldPointAbsoluteValueStrictData X.K E)

def FilterCondition (e : ℕ) : Prop := ∀ f, AlgOfSize e X.τ f → f ∈ z.A
def OrthonormalCondition (s : ℕ) (u : Fin n → X.K) : Prop := (∀ l, AlgOfSize s X.τ (u l)) ∧ eNNReal_2 X.D u ≠ 0
def Over (F : Type) [Field F] [Algebra F E] (s : ℕ) : Prop := n ≤ s ∧ (∀ l, z.val (X.τ l) ∈ (algebraMap F E).range) ∧
  ∃ (r : ℕ) (w : Fin r → X.K), X.FamImpl s w ∧ gen w = ⊤ ∧ IntermediateField.adjoin F (Set.range (z.val ∘ w)) = ⊤

variable [NumberField E]

def heightImpl : ℝ := logHeight (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E)
def logNormInProof (w : Place E) (u : Fin n → X.K) : ℝ := log (w.norm (z.val (eNNReal_2 X.D u))) - w.normNormFinrank (z.val ∘ u)
def rangeMemNonunits (w : Place E) (m : ℕ) (b : X.K) : ℝ := log⁺ (w.norm (z.val b)) + 2 * m * ∑ l, log⁺ (w.norm (z.val (X.τ l)))
def HasPlaceIntegralWitness (P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop) (val : X.K → E) (w : Place E) (s m : ℕ) (b : X.K) : Prop :=
  b ≠ 0 ∧ AlgOfSize s X.τ b ∧ ∃ (r : ℕ) (t : Fin r → X.K), X.FamImpl s t ∧ (∀ j, w.norm (val (t j)) ≤ 1) ∧ P t m b
def ElimIntDegreeCondition (F : Type) [Field F] [Algebra F E] (v : FinitePlace E) (s m : ℕ) (b : X.K) : Prop :=
  ∃ (Y : submoduleInProof_4 n) (ι : Y.K →+* X.K) (r : ℕ) (w : Fin r → Y.K) (b' : Y.K), ι ∘ Y.τ = X.τ ∧ Y.FamImpl s w ∧ gen w = ⊤ ∧
    IntermediateFieldAdjoinCondition_14 F v (Set.range (z.val ∘ ι ∘ w)) ∧ ι b' = b ∧ Y.HasPlaceIntegralWitness Y.IsDivisorialValuationCondition (z.val ∘ ι) (.inr v) s m b'
end submoduleInProof_4

def NumberFieldPlaceCondition : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : Place F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : Place F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.normFinrank ∧
    (w.bound N ≠ 1 → w.normFinrank ≤ log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : Place F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : Place F, log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : Place F, log (w.bound N) = 2 * finrank ℚ F * log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : Place F, log (⨆ i, w.norm (x i))

def SubringMatrixCondition_2 : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E),
  (∃ ϖ ≠ (0 : E), v ϖ < 1 ∧ log (v ϖ) = -Place.normFinrank (.inr v) ∧ ∀ x, v x < 1 → v x ≤ v ϖ) ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F E], ∃ (w : FinitePlace F) (k : ℕ), 0 < k ∧ v ∈ aevalEqZero_3 E {w} ∧
    ∀ x, v (algebraMap F E x) = w x ^ k

def NumberFieldFinitePlaceCondition_41 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (v : FinitePlace E)
  (T : Set E) (θ : E) (P : Polynomial E), IntermediateFieldAdjoinCondition_14 F v T → P.Monic →
  (∀ i, P.coeff i ∈ IntermediateField.adjoin F T ∧ v (P.coeff i) ≤ 1) → P.eval θ = 0 → v (P.derivative.eval θ) = 1 →
    IntermediateFieldAdjoinCondition_14 F v (insert θ T)

def FlatCondition : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (S : Set (FinitePlace F)) (N : ℕ), S.Finite → 0 < N → ∃ c : FinitePlace E → ℝ, c.support.Finite ∧
    (∀ v, (v ∈ aevalEqZero_3 E S ∨ v (N : E) ≠ 1 → c v = Place.normFinrank (.inr v)) ∧ (IntermediateFieldAdjoinCondition_14 F v Set.univ → 0 ≤ c v) ∧
      ∀ c', AlgebraMapPlaceCondition F v c' → c' ≤ c v) ∧
    ∑ᶠ v, c v + log |(discr E : ℝ)| ≤
      finrank F E * (primeSum S + log |(discr F : ℝ)|) + finrank ℚ E * (log N + log (finrank F E))

variable (G : ℕ → ℕ)

def SubmoduleGenCondition_2 : Prop := ∀ (s n r : ℕ) (X : submoduleInProof_4 n) (x : Fin (r + 1) → X.K), x 0 = 1 → (∀ b, x b ≠ 0) → gen x = ⊤ →
  (∀ l, ∃ b, x b = X.τ l) → X.FamImpl s x → ∀ (E : Type) [Field E] [NumberField E] (z : FieldPointAbsoluteValueStrictData X.K E),
  X.FilterCondition z (G (s + finrank ℚ E)) → Exceptional (G (s + finrank ℚ E)) (z.val ∘ X.τ) ∨ ∀ ℓ : Place E → ℝ,
    ℓ.support.Finite → (∀ w, ∃ u, X.OrthonormalCondition s u ∧ ℓ w ≤ X.logNormInProof z w u + log (w.bound (factorial s))) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ x) + (log |(discr E : ℝ)| + G (s + finrank ℚ E))

def SubmoduleNumberFieldCondition_4 : Prop := ∀ (s n m : ℕ) (X : submoduleInProof_4 n) (b : X.K) (E : Type) [Field E] [NumberField E] (z : FieldPointAbsoluteValueStrictData X.K E)
  (w : Place E), IndexMatrixCondition s X.τ → m ≤ s → X.FilterCondition z (G s) →
  (X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val w s m b → ∃ u, X.OrthonormalCondition (G s) u ∧
    log (w.norm (z.val b)) ≤ m * (X.logNormInProof z w u + w.normFinrank) + log (w.bound (factorial (G s)))) ∧
  (X.HasPlaceIntegralWitness X.IsDivisorialValuationCondition z.val w s m b → ∃ u, X.OrthonormalCondition (G s) u ∧
    log (w.norm (z.val b)) ≤ m * X.logNormInProof z w u + log (w.bound (factorial (G s))) + X.rangeMemNonunits z w m b / (s + 1))

def DerivationValuationCondition : Prop := ∀ (s n : ℕ) (X : submoduleInProof_4 n) (E : Type) [Field E] (z : FieldPointAbsoluteValueStrictData X.K E), n ≤ s → X.FilterCondition z (G s) →
  ¬ Exceptional s (z.val ∘ X.τ) ∧ (∀ x ≠ (0 : X.K), AlgOfSize s X.τ x → z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → X.K), (∀ i, AlgOfSize s X.τ (w i)) →
    (∀ p : MvPolynomial ι ℤ, z.val (aeval w p) = aeval (z.val ∘ w) p ∧
      (Bounded s p → aeval (z.val ∘ w) p = 0 → aeval w p = 0)) ∧
    (Fintype.card ι ≤ s → ∀ x ∈ gen w, AlgOfSize s X.τ x → z.val x ∈ Subfield.closure (Set.range (z.val ∘ w)))

def SubmoduleNumberFieldCondition_2 : Prop := ∀ (s n : ℕ) (X : submoduleInProof_4 n) (E : Type) [Field E] [NumberField E] (z : FieldPointAbsoluteValueStrictData X.K E), n ≤ s →
  X.FilterCondition z (G s) → ∃ c : Place E → ℝ, c.support.Finite ∧ ∑ᶠ w, c w ≤ G s * (finrank ℚ E + X.heightImpl z) ∧
    ∀ w, 0 ≤ c w ∧ ∀ x, AlgOfSize s X.τ x → log (w.norm (z.val x)) ≤ c w

def SubmoduleNumberFieldCondition_5 : Prop := ∀ (s n : ℕ) (X : submoduleInProof_4 n) (E : Type) [Field E] [NumberField E] (z : FieldPointAbsoluteValueStrictData X.K E) (v : FinitePlace E)
  (u : Fin n → X.K) (x : X.K), IndexMatrixCondition s X.τ → X.FilterCondition z (G s) → v ((G s).factorial : E) = 1 → X.OrthonormalCondition s u →
  (∀ l, v (z.val (u l)) = 1) → AlgOfSize s X.τ x → 1 < v (z.val x) → ∃ u' c, X.OrthonormalCondition (G s) u' ∧ c ∈ gen u ∧
    AlgOfSize (G s) X.τ c ∧ eNNReal_2 X.D u = c * eNNReal_2 X.D u' ∧ v (z.val c) < 1

def SubmoduleNumberFieldCondition_7 : Prop := ∀ (s n : ℕ) (X : submoduleInProof_4 n) (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E]
  (z : FieldPointAbsoluteValueStrictData X.K E) (v : FinitePlace E), X.Over z F s → X.FilterCondition z (G s) →
  (∀ x, AlgOfSize (G s) X.τ x → v (z.val x) ≤ 1) → IntermediateFieldAdjoinCondition_14 F v Set.univ

def SubmoduleNumberFieldCondition_8 : Prop := ∀ (s n m : ℕ) (X : submoduleInProof_4 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : FieldPointAbsoluteValueStrictData X.K E) (v : FinitePlace E), n ≤ s → m ≤ s → X.FilterCondition z (G s) →
  v ((G s).factorial : E) = 1 → X.ElimIntDegreeCondition z F v s m b → ∃ u c, X.OrthonormalCondition (G s) u ∧
    IntermediateFieldAdjoinCondition_14 F v (Set.range (z.val ∘ u)) ∧ (c = 0 ∧ (∀ l, v (z.val (u l)) = 1) ∨ AlgebraMapPlaceCondition F v c) ∧
      log (v (z.val b)) ≤ m * (X.logNormInProof z (.inr v) u + c) + X.rangeMemNonunits z (.inr v) m b / (s + 1)

def SubmoduleNumberFieldCondition : Prop := ∀ (s n m : ℕ) (X : submoduleInProof_4 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : FieldPointAbsoluteValueStrictData X.K E) (v : FinitePlace E), X.Over z F s → m ≤ s → X.FilterCondition z (G s) →
  v ((G s).factorial : E) = 1 → X.ElimIntDegreeCondition z F v s m b → ∃ u c, X.OrthonormalCondition (G s) u ∧
    (c = 0 ∧ IntermediateFieldAdjoinCondition_14 F v Set.univ ∨ AlgebraMapPlaceCondition F v c) ∧
      log (v (z.val b)) ≤ m * (X.logNormInProof z (.inr v) u + c) + X.rangeMemNonunits z (.inr v) m b / (s + 1)

def SubmoduleNumberFieldCondition_6 : Prop := ∀ (s n : ℕ) (X : submoduleInProof_4 n) (E : Type) [Field E] [NumberField E] (z : FieldPointAbsoluteValueStrictData X.K E), IndexMatrixCondition s X.τ →
  finrank ℚ E ≤ s → X.FilterCondition z (G s) → ∀ ℓ : Place E → ℝ, ℓ.support.Finite →
    (∀ w, ∃ u, X.OrthonormalCondition s u ∧ ℓ w ≤ X.logNormInProof z w u + log (w.bound (factorial s))) →
      ∑ᶠ w, ℓ w ≤ X.heightImpl z / (s + 1) + log |(discr E : ℝ)| + G s

def FactorialSubmoduleCondition : Prop := ∀ s : ℕ, ∃ N : ℕ, s.factorial ∣ N ∧ ∀ (n m : ℕ) (X : submoduleInProof_4 n) (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (z : FieldPointAbsoluteValueStrictData X.K E) (S : Set (FinitePlace F))
  (b : Place E → X.K), X.Over z F s → 0 < m → m ≤ s → finrank ℚ E ≤ s → X.FilterCondition z (G s) → S.Finite →
  {w : Place E | w.norm (z.val (b w)) ≠ 1}.Finite → (∀ v, X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val (.inl v) s m (b (.inl v))) →
  (∀ v : FinitePlace E, (v ∈ aevalEqZero_3 E S ∨ v (N : E) ≠ 1 → X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val (.inr v) s m (b (.inr v))) ∧
    (v ∉ aevalEqZero_3 E S → v (N : E) = 1 → X.ElimIntDegreeCondition z F v s m (b (.inr v)))) →
    ∑ᶠ w : Place E, log (w.norm (z.val (b w))) ≤
      m * (finrank F E * (primeSum S + log |(discr F : ℝ)|)) + X.heightImpl z + G s

def CurvesLiftCondition : Prop := NumberFieldFinitePlaceCondition → NumberFieldIsGaloisCondition_22 → CurvesImpl.NumberFieldFinitePlaceCondition_19 → SubringMatrixCondition_2 → FlatCondition
def LiftAvoidsCentersCondition : Prop := SubringMatrixCondition_2 → NumberFieldFinitePlaceCondition_41
def FilterConditionCondition_2 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G'
def LiftAvoidsCentersCondition_2 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → AvoidsCenters G → DerivationValuationCondition G → SubmoduleNumberFieldCondition_2 G'
def LiftCondition_71 : Prop := EtaleCoordinatesAlgOfSizeCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → SubmoduleNumberFieldCondition_5 G'
def LiftCondition_188 : Prop := NumberFieldFinitePlaceCondition_41 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → IsHomogeneousGenCondition_2 G → DerivationValuationCondition G →
  SubmoduleNumberFieldCondition_7 G'
def LiftCondition_133 : Prop := SubmoduleENNRealCondition → SubringMatrixCondition_2 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → SubmoduleNumberFieldCondition_4 G →
  SubmoduleNumberFieldCondition_8 G'
def LiftCondition_148 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → SubmoduleNumberFieldCondition_5 G → SubmoduleNumberFieldCondition_7 G →
  SubmoduleNumberFieldCondition_8 G → SubmoduleNumberFieldCondition G'
def LiftCondition_171 : Prop := NumberFieldPlaceCondition → CharZeroIntermediateFieldCondition_15 → ∀ G G', Lift G G' → DerivationValuationCondition G → SubmoduleNumberFieldCondition_2 G → SubmoduleGenCondition_2 G →
  SubmoduleNumberFieldCondition_6 G'
def LiftCondition_207 : Prop := NumberFieldPlaceCondition → SubmoduleENNRealCondition → FlatCondition → ∀ G G', Lift G G' → SubmoduleNumberFieldCondition_2 G → SubmoduleNumberFieldCondition_4 G →
  SubmoduleNumberFieldCondition G → SubmoduleNumberFieldCondition_6 G → FactorialSubmoduleCondition G'

end Arithmetic.MilnorWood.Cone
