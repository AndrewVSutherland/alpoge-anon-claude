import P.BombieriLangHeights.GeneralTypeModels.IsDense

noncomputable section

open Arithmetic.V.SchemeSetting Arithmetic.GeneralTypeModels

namespace Arithmetic.RegularForms

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p m : ℕ}

variable (L) in
def natDegreeIdentity (c : Fin t → K) (y : Fin t → Fin p → K) : ⋀[K]^p Ω[K⁄L] := ∑ a, c a • wedgeD L p (y a)

def AevalConditionMatrixDetCondition (O : ValuationSubring K) (ω : ⋀[K]^p Ω[K⁄L]) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ ω = natDegreeIdentity L (fun a => c a / ∏ i, y a i) y

def PiTensorProductTprodCondition (O : ValuationSubring K) (η : PluriForm L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    η = ∑ a, (c a / ∏ e, ∏ i, y a e i) • (PiTensorProduct.tprod K fun e => wedgeD L p (y a e) : PluriForm L K p m)

def aevalNeIdeal (m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K) : PluriForm L K p m :=
  f • (PiTensorProduct.tprod K fun _ => ω : PluriForm L K p m)

def IndependentRatiosPrimeSpectrum_2 {X : Model L K} (Δ : ModelCountSizeEqnData X) (n m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios L p m (fun i => aevalNeIdeal m ω (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.chartImpl b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), ValuationCondition_15 Δ b q z ι ∧ ElimCardCondition Δ (X.localRingImpl b q) z ι (aevalNeIdeal m ω (f i))

def ModelValuationSubringCondition_5 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (t p : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (Model L K) →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → AevalConditionMatrixDetCondition O (natDegreeIdentity L c y)) →
    ∑ a, wedgeD L (p + 1) (Fin.cons (c a) (y a)) = 0

def ModelValuationSubringCondition_4 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 2) → K), Nonempty (Model L K) → aevalNeIdeal m ω (f 0) ≠ 0 →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → PiTensorProductTprodCondition O (aevalNeIdeal m ω (f i))) →
    ¬ AlgebraicIndependent L fun i : Fin (p + 1) => f i.succ / f 0

def MvPolynomialIsHomogeneousCondition_6 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 1) → K), Nonempty (Model L K) → IndependentRatios L p m (fun i => aevalNeIdeal m ω (f i)) →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → PiTensorProductTprodCondition O (aevalNeIdeal m ω (f i))) →
    ∃ a : K, ω = a • wedgeD L p fun i => f i.succ / f 0

def ModelCondition_5 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (n : ℕ), HasTrdegWeightCondition Δ n →
    (IntermediateFieldCondition_3 Δ ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), IndependentRatiosPrimeSpectrum_2 Δ n m ω f)

def ModelIndependentRatiosCondition : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : Model L K),
  SmoothChartCondition X → (IntermediateFieldCondition_4 L K ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios L p m (fun i => aevalNeIdeal m ω (f i)) ∧ ∀ i b q, IsRegularOn L p m (X.localRingImpl b q) (aevalNeIdeal m ω (f i)))

end Arithmetic.RegularForms
