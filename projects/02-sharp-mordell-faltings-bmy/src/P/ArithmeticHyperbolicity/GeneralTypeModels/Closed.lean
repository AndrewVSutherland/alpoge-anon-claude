import P.ArithmeticHyperbolicity.GeneralTypeModels.ModelIndependentRatiosCondition
import P.ArithmeticHyperbolicity.GeneralTypeModels.IsOpenContDiffOnCondition
import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.GeneralTypeModels

namespace Arithmetic.RegularForms

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p n : ℕ}

def consInProof_2 (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K) : K :=
  ∑ a, c a * adjugateEqPerm D (Fin.cons r (y a))

def srcStrictBound (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) : K :=
  ∑ a, adjugateEqPerm D (Fin.cons (c a) (y a))

def ValuationSubringAlgebraMapCondition_2 (ω : ⋀[K]^p Ω[K⁄L]) : Prop := ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → AevalConditionMatrixDetCondition O ω

def FramesCondition (X : Model L K) (r : K) (y : Fin (X.M + 1) → L) (v : L) : Prop :=
  ∃ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e ∧ H.IsHomogeneous e ∧ aeval y H ≠ 0 ∧
    r = aeval X.x G / aeval X.x H ∧ v = aeval y G / aeval y H

def CharZeroModelCondition_16 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (T : Finset K),
  Nonempty (Model L K) → HasTrdeg L K n → ∃ X : Model L K, SmoothChartCondition X ∧ ∀ b (q : PrimeSpectrum (X.chartImpl b)),
    q.asIdeal.IsMaximal → ∃ z : Fin n → K, (∀ i, z i ∈ X.localRingImpl b q) ∧
      (∀ w ∈ X.localRingImpl b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRingImpl b q) ∧
        KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) ∧
      ∀ O : ValuationSubring K, X.localRingImpl b q ⊆ O → (∀ i, O.valuation (z i) = 1) → ∀ a ∈ T, a ∈ O

def EvalMvPolynomialCondition : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (n : ℕ), HasTrdeg ℂ K n → SmoothChartCondition X →
  ∃ (s r : ℕ) (G : Fin s → MvPolynomial (Fin (X.M + 1)) ℂ), n + 1 + r = X.M + 1 ∧ (∀ j, ∃ e, (G j).IsHomogeneous e) ∧
    (∀ y, AdditiveToMulCondition X y ↔ y ≠ 0 ∧ ∀ j, eval y (G j) = 0) ∧ ∀ y, AdditiveToMulCondition X y → ∃ μ : Fin r → Fin s,
      LinearIndependent ℂ (fun a i => eval y (pderiv i (G (μ a)))) ∧
        ∃ h, eval y h ≠ 0 ∧ ∀ j, h * G j ∈ Ideal.span (Set.range fun a => G (μ a))

def SubalgebraIsFractionRingCondition_3 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ ω : ⋀[K]^p Ω[K⁄L], ∃ (t : ℕ) (c : Fin t → K) (y : _), ω = natDegreeIdentity L c y) ∧ ∀ (t t' : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
    (natDegreeIdentity L c y = natDegreeIdentity L c' y' → ∀ D : Fin p → Derivation L K K, ∑ a, c a * adjugateEqPerm D (y a) = ∑ a, c' a * adjugateEqPerm D (y' a)) ∧
    ∀ (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K), DetIdentityCondition D z → (∀ J : Fin p → Fin n, Function.Injective J →
      ∑ a, c a * adjugateEqPerm (D ∘ J) (y a) = ∑ a, c' a * adjugateEqPerm (D ∘ J) (y' a)) → natDegreeIdentity L c y = natDegreeIdentity L c' y'

def Dual : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (z : Fin n → K),
  (IsTranscendenceBasis L z → ∃ D : Fin n → Derivation L K K, DetIdentityCondition D z) ∧ ∀ (X : Model L K) b
    (q : PrimeSpectrum (X.chartImpl b)), HasTrdeg L K n → (∀ w ∈ X.localRingImpl b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ X.localRingImpl b q) ∧ KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) →
      ∃ D : Fin n → Derivation L K K, DetIdentityCondition D z ∧ ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRingImpl b p, D i w ∈ X.localRingImpl b p

def CharZeroDerivationCondition_35 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ)
  (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K),
  (∀ (t' : ℕ) (c' : Fin t' → K) (y' : _), natDegreeIdentity L c y = natDegreeIdentity L c' y' → consInProof_2 D c y r = consInProof_2 D c' y' r) ∧
  ∀ (D' : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K), DetIdentityCondition D' z →
    consInProof_2 D' c y r = ∑ l, D' l r * consInProof_2 D' c y (z l) ∧ consInProof_2 D c y r = adjugateEqPerm D z * consInProof_2 D' c y r ∧
      srcStrictBound D c y = adjugateEqPerm D z * srcStrictBound D' c y

def DerivationConsCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p t : ℕ) (D : Fin (p + 1) → Derivation L K K)
  (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K), DetIdentityCondition D z →
    ∑ l, D l (consInProof_2 D c y (z l)) = srcStrictBound D c y

def MatrixCondition_5 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (p t t' : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → natDegreeIdentity L c y = natDegreeIdentity L c' y' →
    natDegreeIdentity L' (φ ∘ c) (fun a => φ ∘ y a) = natDegreeIdentity L' (φ ∘ c') fun a => φ ∘ y' a

def SpaceAnalyticAtCondition : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K) (D' : Derivation L' K' K') (w : K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → DetIdentityCondition D z → D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i))

def IntermediateFieldModelCondition : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (Model L K) → Nonempty (E →+* ℂ)

def IsAlgClosedDerivationCondition : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (n : ℕ) (τ : Fin n → K),
  Nonempty (Model L K) → IsTranscendenceBasis L τ → ∃ (K' : Type) (_ : Field K') (_ : Algebra ℂ K') (φ : K →+* K'),
    (∀ a : L, φ (algebraMap L K a) = algebraMap ℂ K' (algebraMap L ℂ a)) ∧ Nonempty (Model ℂ K') ∧
      IsTranscendenceBasis ℂ (φ ∘ τ)

def CharZeroValuationSubringCondition_26 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K) (i : Fin (p + 1)),
  DetIdentityCondition D z → (∀ a, ∀ w ∈ O, D a w ∈ O) → ValuationConditionValuationCondition O (z i) → AevalConditionMatrixDetCondition O (natDegreeIdentity L c y) →
    consInProof_2 D c y (z i) ∈ O ∧ ∀ l, z i * consInProof_2 D c y (z l) ∈ O

def ArithmeticCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (O O' : ValuationSubring K) (π : K)
  (ω : ⋀[K]^(p + 1) Ω[K⁄L]), ValuationConditionValuationCondition O π → AevalConditionMatrixDetCondition O' ω → ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin p → K)
    (g' : Fin t' → K) (u' : Fin t' → Fin (p + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
      (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧ ω = natDegreeIdentity L (fun a => g a / (π * ∏ i, u a i))
        (fun a => Fin.cons π (u a)) + natDegreeIdentity L (fun a => g' a / ∏ i, u' a i) u'

def CharZeroModelCondition_25 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (n : ℕ)
  (O : ValuationSubring K) (D : Fin (n + 1) → Derivation L K K) (z : Fin (n + 1) → O) (i : Fin (n + 1))
  (hD : ∀ a, ∀ w ∈ O, D a w ∈ O), HasTrdeg L K (n + 1) → LocalRingCondition X O → DetIdentityCondition D (fun l => (z l : K)) →
  ValuationCondition_12 O (z i) → ∃ (κ : Type) (_ : Field κ) (_ : Algebra L κ) (φ : O →+* κ) (D' : Fin n → Derivation L κ κ),
    Function.Surjective φ ∧ (∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) ∧
    (∀ (a : L) h, φ ⟨algebraMap L K a, h⟩ = algebraMap L κ a) ∧ Nonempty (Model L κ) ∧ HasTrdeg L κ n ∧
    DetIdentityCondition D' (fun a => φ (z (i.succAbove a))) ∧ ∀ a (w : O), D' a (φ w) = φ ⟨D (i.succAbove a) w, hD _ _ w.2⟩

def DerivationModelCondition_2 (p : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K)
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K), Nonempty (Model ℂ K) → HasTrdeg ℂ K (p + 1) →
    ValuationSubringAlgebraMapCondition_2 (natDegreeIdentity ℂ c y) → DetIdentityCondition D z → srcStrictBound D c y = 0

def DepSubalgebraEndDegreeDepData : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 2) → Derivation ℂ K K) (z : Fin (p + 2) → K) (c : Fin t → K) (y : Fin t → Fin (p + 1) → K)
  (i : Fin (p + 2)), DerivationModelCondition_2 p → HasTrdeg ℂ K (p + 2) → LocalRingCondition X O → DetIdentityCondition D z → (∀ l, z l ∈ O) →
    (∀ a, ∀ w ∈ O, D a w ∈ O) → ValuationCondition_12 O (z i) → ValuationSubringAlgebraMapCondition_2 (natDegreeIdentity ℂ c y) → srcStrictBound D c y ∈ O

def AddSubmonoidTotalDegreeCondition (X : Model L K) (c : Fin t → K) (y : Fin t → Fin p → K) : Prop :=
  ∀ b (q : PrimeSpectrum (X.chartImpl b)), q.asIdeal.IsMaximal → ∃ (z : Fin (p + 1) → K) (D : _), DetIdentityCondition (L := L) D z ∧
    (∀ l, z l ∈ X.localRingImpl b q ∧ ∀ w ∈ X.localRingImpl b q, D l w ∈ X.localRingImpl b q) ∧ srcStrictBound D c y ∈ X.localRingImpl b q ∧
      ∀ l, consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ X.localRingImpl b q

def BoundedDegreeImpl : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (p t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
  (∀ p', p = p' + 1 → DerivationModelCondition_2 p') → Nonempty (Model ℂ K) → HasTrdeg ℂ K (p + 1) → ValuationSubringAlgebraMapCondition_2 (natDegreeIdentity ℂ c y) →
    ∃ X : Model ℂ K, SmoothChartCondition X ∧ AddSubmonoidTotalDegreeCondition X c y

def DerivationValuationCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : Model L K) (y : Fin (X.M + 1) → L) b,
  AdditiveToMulCondition X y → y b ≠ 0 → ∃ (q : PrimeSpectrum (X.chartImpl b)) (ev : detLog q →ₐ[L] L), q.asIdeal.IsMaximal ∧
    ∀ r v, FramesCondition X r y v ↔ ∃ h : r ∈ detLog q, ev ⟨r, h⟩ = v

def UltrafilterTendstoAtTopRepData : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : Model L K) (y : Fin (X.M + 1) → L) (c : L),
  c ≠ 0 → (AdditiveToMulCondition X y → AdditiveToMulCondition X (c • y)) ∧ ∀ r v, FramesCondition X r y v → FramesCondition X r (c • y) v

def ModelMvPolynomialCondition_3 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K),
  (∀ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ), G.IsHomogeneous e → (∀ y, AdditiveToMulCondition X y → aeval y G = 0) →
    aeval X.x G = 0) ∧ ∀ T : Finset K, ∃ y, AdditiveToMulCondition X y ∧ ∀ r ∈ T, ∃ v, FramesCondition X r y v

structure CommGroupTopologicalSpaceOpenData [Algebra ℂ K] (X : Model ℂ K) (b : Fin (X.M + 1)) (D : Fin n → Derivation ℂ K K) (z : Fin n → K)
    (U : Set (Fin n → ℂ)) (W : Set (Fin (X.M + 1) → ℂ)) (ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ) : Prop where
  dual : DetIdentityCondition D z
  isOpen : IsOpen U ∧ IsOpen W
  smooth : ContDiffOn ℂ 1 ψ U
  point : ∀ w ∈ U, AdditiveToMulCondition X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W
  gEqInl : ∀ y ∈ W, AdditiveToMulCondition X y → y b = 1 → ∃ w ∈ U, ψ w = y
  compact : ∀ C ⊆ W, IsCompact C → IsCompact {w ∈ U | ψ w ∈ C}
  value : ∀ w ∈ U, ∀ i, FramesCondition X (z i) (ψ w) (w i)
  deriv : ∀ w ∈ U, ∀ i l, FramesCondition X (D i (X.x l / X.x b)) (ψ w) (fderiv ℂ ψ w (Pi.single i 1) l)

def ArithmeticConditionCondition_2 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (n : ℕ) b (y : Fin (X.M + 1) → ℂ)
  (D : Fin n → Derivation ℂ K K) (z : Fin n → K) (T : Finset K), HasTrdeg ℂ K n → SmoothChartCondition X → AdditiveToMulCondition X y →
  y b = 1 → DetIdentityCondition D z → (∀ i, ∃ v, FramesCondition X (z i) y v) → (∀ i l, ∃ v, FramesCondition X (D i (X.x l / X.x b)) y v) →
  (∀ r ∈ T, ∃ v, FramesCondition X r y v) →
    ∃ U W ψ, CommGroupTopologicalSpaceOpenData X b D z U W ψ ∧ y ∈ W ∧ ∀ r ∈ T, ∀ w ∈ U, ∃ v, FramesCondition X r (ψ w) v

def ModelDerivationCondition_4 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (n : ℕ) b (D : Fin n → Derivation ℂ K K)
  (z : Fin n → K) U W ψ (S : Set (Fin n → ℂ)) (r : K) (g : (Fin n → ℂ) → ℂ), CommGroupTopologicalSpaceOpenData X b D z U W ψ → IsOpen S → S ⊆ U →
  (∀ w ∈ S, FramesCondition X r (ψ w) (g w)) →
    ContDiffOn ℂ 1 g S ∧ ∀ w ∈ S, ∀ i, FramesCondition X (D i r) (ψ w) (fderiv ℂ g w (Pi.single i 1))

def ModelDerivationCondition : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (n : ℕ) b b'
  (D D' : Fin n → Derivation ℂ K K) (z z' : Fin n → K) U U' W W' ψ ψ', CommGroupTopologicalSpaceOpenData X b D z U W ψ →
  CommGroupTopologicalSpaceOpenData X b' D' z' U' W' ψ' → IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} ∧
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, ∀ w ∈ U, ψ w b' ≠ 0 → (ψ w b')⁻¹ • ψ w ∈ W' → T w ∈ U' ∧
      ψ' (T w) = (ψ w b')⁻¹ • ψ w ∧ DifferentiableAt ℂ T w ∧ FramesCondition X (adjugateEqPerm D z') (ψ w) (fderiv ℂ T w).det ∧
        ∀ i l, FramesCondition X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l)

def ModelDerivationCondition_3 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (p t : ℕ) b
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K) U W ψ (c : Fin t → K) (y : Fin t → Fin p → K)
  (h : ℂ) (g : Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ), CommGroupTopologicalSpaceOpenData X b D z U W ψ →
  (∀ l, ∀ w ∈ U, FramesCondition X (consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) (g l w)) → ∀ w ∈ U,
    FramesCondition X (srcStrictBound D c y) (ψ w) h → (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (g l) w (Pi.single l 1) / elimInr_4 l w = h

def ModelDerivationCondition_2 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (p t : ℕ) (P : Fin (X.M + 1) → ℂ)
  (D D' : Fin (p + 1) → Derivation ℂ K K) (z z' : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K)
  (w w' g g' : Fin (p + 1) → ℂ) (h h' δ : ℂ) (A : Fin (p + 1) → Fin (p + 1) → ℂ), AdditiveToMulCondition X P → DetIdentityCondition D z →
  DetIdentityCondition D' z' → (∀ l, FramesCondition X (z l) P (w l) ∧ FramesCondition X (z' l) P (w' l) ∧
    FramesCondition X (consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) P (g l) ∧
    FramesCondition X (consInProof_2 D' c y (z' l) * ∏ i ∈ Finset.univ.erase l, z' i) P (g' l) ∧ ∀ i, FramesCondition X (D i (z' l)) P (A i l)) →
  FramesCondition X (srcStrictBound D c y) P h → FramesCondition X (srcStrictBound D' c y) P h' → FramesCondition X (adjugateEqPerm D z') P δ → h = δ * h' ∧
    ((∀ l, w l ≠ 0 ∧ w' l ≠ 0) → ∀ l, ∑ i, g i / elimInr_4 i w * A i l = δ * (g' l / elimInr_4 l w'))

def ModelDerivationCondition_5 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : Model ℂ K) (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (D : Fin (p + 1) → Derivation ℂ K K), HasTrdeg ℂ K (p + 1) → SmoothChartCondition X → AddSubmonoidTotalDegreeCondition X c y →
    srcStrictBound D c y = 0

def ClosedImpl : Prop := ∀ p, DerivationModelCondition_2 p

def SubmonoidMatrixSubmoduleIdealData : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (ω : ⋀[K]^p Ω[K⁄L]) (f : K), f ≠ 0 → PiTensorProductTprodCondition O (aevalNeIdeal (m + 1) ω f) → ∃ (t : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K), (∀ a, f * c a ^ (m + 1) ∈ O) ∧ ω = natDegreeIdentity L (fun a => c a / ∏ i, y a i) y

def ModelValuationSubringCondition_3 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (f s : K), Nonempty (Model L K) → f ≠ 0 → (∀ O : ValuationSubring K,
    (∀ a : L, algebraMap L K a ∈ O) → PiTensorProductTprodCondition O (aevalNeIdeal m (natDegreeIdentity L c y) f) ∧ PiTensorProductTprodCondition O (aevalNeIdeal m (natDegreeIdentity L c y) (s * f))) →
    natDegreeIdentity L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0

def CharZeroModelCondition_11 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (Model L K) → (∀ s : Fin p → K, AlgebraicIndependent L s →
    (∀ i, natDegreeIdentity L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → ∃ a : K, natDegreeIdentity L c y = a • wedgeD L p s) ∧
  ∀ s : Fin (p + 1) → K, AlgebraicIndependent L s →
    (∀ i, natDegreeIdentity L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → natDegreeIdentity L c y = 0

def ValuationSubringAlgebraMapCondition_10 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K),
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → PiTensorProductTprodCondition O (aevalNeIdeal 0 ω f)) → IsAlgebraic L f

def ValuationSubringPluriFormCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (η : PluriForm L K p m), (IsRegularOn L p m (O : Set K) η → PiTensorProductTprodCondition O η) ∧ ∀ (X : Model L K) (Δ : ModelCountSizeEqnData X),
    (∀ a : L, algebraMap L K a ∈ O) → Δ.RelIndexCondition O η → PiTensorProductTprodCondition O η

end Arithmetic.RegularForms
