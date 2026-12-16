import P.AbcPolynomialMethod.VanishingRuleSystems.Point

section

noncomputable section

namespace ExplicitBounds.AbcToolkit

open AbcStatement NumberField Height Real Module MvPolynomial

def specIdentity_3 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.Arithmetic.V.PairForm.UniformlyEncardCondition (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  measurableSetLeVolume : ℕ
  algebraMapIff : ℕ
  chartImpl : Fin measurableSetLeVolume → Fin (P.M + 1)
  s : Fin measurableSetLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin measurableSetLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  valuePos_97 : 0 < den
  partition : ∀ b, ∑ t with chartImpl t = b, specIdentity_3 P b (r t * s t) = den
  c : Fin measurableSetLeVolume → Fin N → Fin algebraMapIff → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin measurableSetLeVolume → Fin algebraMapIff → Fin m → Fin P.n → P.K
  expand : ∀ t i, specIdentity_3 P (chartImpl t) (s t) * (f i / P.x (chartImpl t) ^ k) =
    ∑ a, specIdentity_3 P (chartImpl t) (c t i a) * ∏ l, P.matrixDet (u t a l)
  hNeInProof_6 : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      specIdentity_3 P (chartImpl t) (s t * P.g j ^ n) * u t a l i = specIdentity_3 P (chartImpl t) p ∧
      specIdentity_3 P (chartImpl t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = specIdentity_3 P (chartImpl t) p'

def _root_.Arithmetic.V.PairForm.normFinrank {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.Arithmetic.V.PairForm.AevalDegCondition (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.Arithmetic.V.PairForm.NumberFieldFinitePlaceValuationData {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (supportLeLog : FinitePlace F → Prop)
    (valuationSubringInProof_10 : Fin m → InfinitePlace F → B) (finitePlace_19 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (valuationSubringInProof_10 l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (finitePlace_19 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ supportLeLog w → ∀ l i, w (U (finitePlace_19 l w) i) = 1

def NumberFieldFinitePlaceCondition_3 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (supportLeLog : FinitePlace F → Prop) (valuationSubringInProof_10 : Fin m → InfinitePlace F → B)
  (finitePlace_19 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | supportLeLog w}.Finite →
  Arithmetic.V.PairForm.NumberFieldFinitePlaceValuationData k R y x J U supportLeLog valuationSubringInProof_10 finitePlace_19 →
  logHeight y ≤ k * logHeight x + ∑ l, Arithmetic.V.infinitePlaceMult J U (valuationSubringInProof_10 l) (finitePlace_19 l) +
    m * (∑ᶠ (w) (_ : supportLeLog w), Arithmetic.V.PairForm.normFinrank w) + (m + 2) * finrank ℚ F * log R

def PairNumberFieldCondition : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.heightOneSpectrumValuation y = (∑ᶠ (w) (_ : Arithmetic.V.PairForm.AevalDegCondition P y w), Arithmetic.V.PairForm.normFinrank w) /
      finrank ℚ F ∧
    0 ≤ P.heightOneSpectrumValuation y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | Arithmetic.V.PairForm.AevalDegCondition P y w}.Finite)

end ExplicitBounds.AbcToolkit
