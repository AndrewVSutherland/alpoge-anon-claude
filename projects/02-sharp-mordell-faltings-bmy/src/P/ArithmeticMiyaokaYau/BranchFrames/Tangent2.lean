import P.ArithmeticMiyaokaYau.FrameNormalForms.DimDelta

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

set_option linter.unusedVariables false

def UnivEraseCondition : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (L : ℕ) (Λ : Finset ℕ) (p : Polynomial k) (c e : k)
  (t : ℝ), β (L.factorial : k) = 1 → (∀ l ∈ Λ, l ≤ L) → p.natDegree < Λ.card → e ≠ 0 →
    (∀ l ∈ Λ, logHeightLeFinrank_2 β (p.eval (c + l * e)) ≤ t) → algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c (β e) ≤ t

def RegularImpl : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0,
  (∀ w' : ℕ, ∀ ψ ∈ X.R w' 0, φ * ψ ∈ X.R (w + w' : ℕ) 0) ∧
  (∀ ψ ∈ X.R w 0, φ * X.D ψ - ψ * X.D φ ∈ X.R (2 * w + 1 : ℕ) 0) ∧
  (∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → y.oneLeFinrank 0 (φ * endInProof_2 X b ^ w)) ∧
  ∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → y.val X.x ∉ Set.range b → y.oneLeFinrank 0 φ ∧ y.oneLeFinrank 0 (X.D φ)

def FrameConditionValuationCondition_6 : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), asIdealEqP X ≤ N →
  β (N.factorial : k) = 1 → ∀ φ ∈ X.R w 0, (φ ≠ 0 → 0 < matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ) ∧ ∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x →
    y.val X.x ∉ Set.range b → logHeightLeFinrank_2 β (y.val φ) * (⨅ l, logHeightLeFinrank_2 β (y.val X.x - b l)) ^ w ≤ matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ

def FrameConditionValuationCondition_2 : Prop := FrameCondition_7 fun k K _ _ _ X s b => ∀ (β : Valuation k ℝ≥0) (L w : ℕ), 0 < w → AtTopMeasureCondition X s w L →
  β (L.factorial : k) = 1 → ∀ φ ∈ X.R w 0, ∀ t : ℝ, 0 ≤ t →
    (∀ y ∈ normLePow X b L, logHeightLeFinrank_2 β (y.val φ) * (⨅ l, logHeightLeFinrank_2 β (y.val X.x - b l)) ^ w ≤ t) → matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ ≤ t

def FrameConditionCondition_3 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ) (_ : Fin s → k)
    (_ _ M : ℕ) (_ : Fin M → PlaceImpl k K) (r : ℕ), (Fin r → K) → Prop) : Prop :=
  FrameCondition_7 fun k K _ _ _ X s b => ∀ (L w M : ℕ) (Q : Fin M → PlaceImpl k K) (r : ℕ) (f : Fin r → K), 0 < w →
    AtTopMeasureCondition X s w L → Set.range Q = normLePow X b L → (∀ i, f i ∈ X.R w 0) → p k K X s b L w M Q r f

def PointsImpl : Prop := FrameConditionCondition_3 fun k K _ _ _ X s b L w M Q r f =>
  (LinearIndependent k f → LinearIndependent k (valuationBound_9 Q f)) ∧
  (∀ (r' : ℕ) (g : Matrix (Fin r') (Fin r) k), valuationBound_9 Q (fun i => ∑ j, g i j • f j) = g * valuationBound_9 Q f ∧
    valuationBound_9 Q (fun i => X.D (∑ j, g i j • f j)) = g * valuationBound_9 Q fun j => X.D (f j)) ∧
  ∀ v : AbsoluteValue k ℝ, (∀ j, ∃ c, c ≠ 0 ∧ wt v b (fun j => (Q j).val X.x) w j = v c) ∧
    (IsNonarchimedean v → v (L.factorial : k) = 1 → ∀ a,
      matrixInProof_26 v X b w (∑ i, a i • f i) = idealEqLog v (valuationBound_9 Q f) (wt v b (fun j => (Q j).val X.x) w) a)

def OnePointInjInjectiveData : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ L, ∃ (M : ℕ) (Q : Fin M → PlaceImpl k K), Set.range Q = normLePow X b L

def SubMatrixLowRelEqCases : Prop := FrameConditionCondition_3 fun k K _ _ _ X s b L w M Q r f => BijectiveOfRealCondition X w f →
  (∃ (σ : Fin r → Fin M) (f' : Fin r → K), BijectiveOfRealCondition X w f' ∧ (valuationBound_9 Q f').submatrix id σ = 1) ∧
  ∀ (σ : Fin r → Fin M) (f' : Fin r → K), BijectiveOfRealCondition X w f' → (valuationBound_9 Q f').submatrix id σ = 1 →
    ((valuationBound_9 Q f).submatrix id σ).det ≠ 0 ∧ valuationBound_9 Q f = (valuationBound_9 Q f).submatrix id σ * valuationBound_9 Q f' ∧
      ∀ T : Subfield k, (∀ i j, valuationBound_9 Q f i j ∈ T) → ∀ i j, valuationBound_9 Q f' i j ∈ T

def LamDataCondition (p : ∀ (S : DepTauCardDepData) (k K : Type) [Field k] [Field K] [Algebra k K], BaseRedAlgebraMapOnFunData k K S → Prop) : Prop :=
  ∀ (S : DepTauCardDepData) (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (D : BaseRedAlgebraMapOnFunData k K S), D.InjOnSubmoduleCondition → p S k K D

def AbsoluteValueIsNonarchimedean : Prop := LamDataCondition fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ ν : Fin S.g,
  (∀ t, ∃ c, (D.oneLeValuation ν).dimCarrier v ν t = v c) ∧ 0 < submatrixDet v ((D.oneLeValuation ν).matrixDim_2 ν) ((D.oneLeValuation ν).dimCarrier v ν) ∧
    ∀ η, η ∈ mulEqCol v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) ν ↔
      ∃ a, idealEqLog v ((D.oneLeValuation ν).matrixDim_2 ν) ((D.oneLeValuation ν).dimCarrier v ν) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def FinrankFrameCondition : Prop := LamDataCondition fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ ν : Fin S.g, 0 ≤ (D.oneLeValuation ν).delta v (wt v D.b D.ackBound.ξ) ∧ 0 ≤ (D.oneLeValuation ν).aevalIdentity_4 v ν ∧
    MonicCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u ((D.oneLeValuation ν).delta v (wt v D.b D.ackBound.ξ)) ((D.oneLeValuation ν).aevalIdentity_4 v ν) ∧
    ∀ θ, 0 ≤ θ → MonicCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ →
      (D.oneLeValuation ν).delta v (wt v D.b D.ackBound.ξ) = 0 ∧ (D.oneLeValuation ν).aevalIdentity_4 v ν ≤ θ

def SubfieldSubalgebraConditionCondition_2 : Prop := ∀ (S : DepTauCardDepData) (K : Type) [Field K] (A : Subfield K) (z : MatrixDimDimData K S) (ν : ℕ)
  (ω : IsCompactContDiffCondition K → ℕ → Fin S.M → ℝ), z.SubalgebraCondition A → (∀ w j, ProjectiveVarietiesCondition A fun τ => ω τ w j) →
    EvenEvenData A (fun τ => (z.map τ.φ).aevalIdentity_4 τ.v ν) ∧ EvenEvenData A fun τ => (z.map τ.φ).delta τ.v (ω τ)

def SubfieldSubalgebraConditionCondition : Prop := ∀ (K : Type) [Field K] (A : Subfield K),
  (∀ (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K), (∀ i, b i ∈ A) → (∀ j, ξ j ∈ A) → ∀ j,
    ProjectiveVarietiesCondition A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j) ∧
  ∀ (S : DepTauCardDepData) (z : PowBoundAddBoundLamSqLeData K S), z.SubalgebraCondition A → EvenEvenData A (fun τ => (z.map τ.φ).dimInProof τ.v) ∧ EvenEvenData A fun τ => (z.map τ.φ).mvPolynomialInProof_4 τ.v

def TangentImpl : Prop := ∀ (k : Type) [Field k] (s r n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k)
  (u : Fin r → Fin s → k), (LinearIndependentAevalCondition p b u → ∀ d : Derivation ℤ k k, ∃ c : Fin r → k, ∀ i, d (b i) = ∑ a, c a * u a i) ∧
  ∀ (I k' : Type) [Field k'] (U : Filter I) (φ : I → k → k'), FilterNatCastData U (B := fun _ => k') φ →
    ∀ᶠ i in U, LinearIndependentAevalCondition p (fun j => φ i (b j)) (fun a j => φ i (u a j)) ↔ LinearIndependentAevalCondition p b u

def DerivationAlgebraMapCondition_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ ∀ c, d (algebraMap L Ω c) = 0

def ElimConditionValuationCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (s N w M r : ℕ) (b : Fin s → Ω) (Q : Fin M → PlaceImpl Ω F)
  (f : Fin r → F), AnalyticOnNhdSubfieldCondition C.X b → 0 < w → AtTopMeasureCondition C.X s w N → Set.range Q = normLePow C.X b N → BijectiveOfRealCondition C.X w f →
  SubmoduleSpanCondition_2 (C.ν w) (C.X.R w 0) → ∀ ψ : FieldPointAbsoluteValueStrictData L t → ℝ,
    (∀ β, ψ β = Real.log (submatrixDet (avImpl β.1) (valuationBound_9 Q f) (wt (avImpl β.1) b (fun j => (Q j).val C.X.x) w))) →
      SubmoduleColIdentityCondition ψ ∧ eNNRealLeBall ψ = -integralIdentity_2 (C.ν w) (C.X.R w 0)

def MatrixMvPolynomialMatrixZeroLocus : Prop := LamDataCondition fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), ElimInrCondition L t → GenusDimCondition S.g S.n₀ S.n₁ S.A → LinearIndependentAevalCondition p D.b D.u →
    SubmoduleColIdentityCondition (fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.dimInProof (avImpl β.1)) → 0 ≤ eNNRealLeBall fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.mvPolynomialInProof_4 (avImpl β.1)

def PushAckBoundCondition : Prop := FramePlaceCondition_12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (S : DepTauCardDepData) (D : BaseRedAlgebraMapOnFunData k₀ F₀ S), D.X = X₀ →
  D.InjOnSubmoduleCondition → ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (sp i)).InjOnSubmoduleCondition ∧ (D.push (X i) (φ i) (Φ i) (sp i)).ackBound = D.ackBound.map (φ i)

def submonoidAbsoluteValue {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (T : Ext E) (y : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ) : Prop :=
  (Function.support fun v => y (T.fin v)).Finite

def ValuationBoundUltrafilterCarrier : Prop := FilterCharZeroCondition fun I U K _ φ κ _ a => ∀ (S : DepTauCardDepData) (F : Type) [Field F] [Algebra K F] [IrreducibleSubmoduleCondition K F]
  (D : BaseRedAlgebraMapOnFunData K F S) (n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.InjOnSubmoduleCondition →
  GenusDimCondition S.g S.n₀ S.n₁ S.A → LinearIndependentAevalCondition p D.b D.u → D.ackBound.SubalgebraCondition A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, subalgebraInProof E (φ i c)) →
      submonoidAbsoluteValue T (fun v => (D.ackBound.map (φ i)).mvPolynomialInProof_4 v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.disjointUnionImpl fun v => (D.ackBound.map (φ i)).mvPolynomialInProof_4 v

def ExtIsNonarchimedeanCondition : Prop := PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ v, IsNonarchimedean (T.fin v)) ∧
  (∀ y y', submonoidAbsoluteValue T y → submonoidAbsoluteValue T y' → submonoidAbsoluteValue T (fun v => y v + y' v) ∧ T.disjointUnionImpl (fun v => y v + y' v) = T.disjointUnionImpl y + T.disjointUnionImpl y' ∧
    ∀ c : ℝ, (∀ v, y (T.inf v) ≤ y' (T.inf v) + c) → (∀ v, y (T.fin v) ≤ y' (T.fin v)) →
      T.disjointUnionImpl y ≤ T.disjointUnionImpl y' + finrank ℚ E * c) ∧
  (∀ y (c : ℝ), submonoidAbsoluteValue T y → submonoidAbsoluteValue T (fun v => c * y v) ∧ T.disjointUnionImpl (fun v => c * y v) = c * T.disjointUnionImpl y) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ), (∀ i, submonoidAbsoluteValue T (y i)) →
    submonoidAbsoluteValue T (fun v => ∑ i, y i v) ∧ T.disjointUnionImpl (fun v => ∑ i, y i v) = ∑ i, T.disjointUnionImpl (y i)) ∧
  ∀ a, subalgebraInProof E a → submonoidAbsoluteValue T (fun v => Real.log (v a)) ∧ T.disjointUnionImpl (fun v => Real.log (v a)) = 0

def SubTranscendentalCondition : Prop := ∀ (κ : Type) [Fintype κ] (a : κ → AlgebraicClosureCarrier) (h : ℝ), (∀ t, ht ![a t] ≤ h) → ht a ≤ Fintype.card κ * h

def ToMultisetCondition : Prop := ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ (T : Ext E) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier)
  (i j : Fin s) (l : ℕ) (ξ : AlgebraicClosureCarrier), s ≤ N → l ≤ N → (∀ i, subalgebraInProof E (b i)) → ξ = b i + l * (b j - b i) → ξ ∉ Set.range b →
    submonoidAbsoluteValue T (fun v => -Real.log (⨅ l, v (ξ - b l))) ∧
      T.disjointUnionImpl (fun v => -Real.log (⨅ l, v (ξ - b l))) ≤ finrank ℚ E * (A * (ht b + 1))

structure AlgebraMapPlaceCondition {E K : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] (T : Ext E)
    {S : DepTauCardDepData} (D : BaseRedAlgebraMapOnFunData AlgebraicClosureCarrier K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ) : Prop where
  fs : submonoidAbsoluteValue T y ∧ submonoidAbsoluteValue T l
  integralIdentity : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → PlaceImpl AlgebraicClosureCarrier K, (∀ j, (Q j).oneLeFinrank 0 D.X.x) →
    Real.exp (l v) * natDegreeEqDet v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * valuationEqOne_2 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * valuationEqOne_2 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : AlgebraicClosureCarrier) = 1 ∧
    ∃ (ν : Fin S.g) (θ : ℝ), 0 ≤ θ ∧ MonicCondition (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ ∧ (2 * S.g - 2) *
      (θ + valuationEqOne_2 (T.fin v) D.b D.u S.r - valuationEqOne_2 (T.fin v) D.b D.u 1) + 3 * ν * rankLeMinpoly (T.fin v) (D.q ν) ≤ y (T.fin v)

def AbsoluteValuePlaceCondition : Prop := FrameConditionCondition_3 fun k K _ _ _ X s b L w M Q r f => ∀ v : AbsoluteValue k ℝ,
  placeInProof_2 v X b L w f = submatrixDet v (valuationBound_9 Q f) (wt v b (fun j => (Q j).val X.x) w)

def ExtSubalgebraCondition_4 {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) {s g : ℕ} (b : Fin s → AlgebraicClosureCarrier) (L : ℕ) (f : Fin g → K)
    (Z : Finset AlgebraicClosureCarrier) (V : ℝ) : Prop := BijectiveOfRealCondition X 1 f ∧ PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, subalgebraInProof E a) →
  submonoidAbsoluteValue T (fun v => -Real.log (placeInProof_2 v X b L 1 f)) ∧ T.disjointUnionImpl (fun v => -Real.log (placeInProof_2 v X b L 1 f)) = finrank ℚ E * V

def GenElimCondition : Prop := ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) (s g L : ℕ)
  (b : Fin s → AlgebraicClosureCarrier), AnalyticOnNhdSubfieldCondition X b → AtTopMeasureCondition X s 1 L → (genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → ∃ f : Fin g → K, BijectiveOfRealCondition X 1 f) ∧
    ∀ f : Fin g → K, BijectiveOfRealCondition X 1 f → ∃ Z V, ExtSubalgebraCondition_4 X b L f Z V

def FrameCondition_5 : Prop := ∀ g L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
  (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V : ℝ), AnalyticOnNhdSubfieldCondition X b → AtTopMeasureCondition X s 1 L → ConeFintypeDecEqLabelData X b g L V →
    V ≤ A * (ht b + 1)

def NumberFieldFinrankCondition_17 : Prop := PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ (T : Ext E) (S : DepTauCardDepData) (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K]
  [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (D : BaseRedAlgebraMapOnFunData AlgebraicClosureCarrier K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.InjOnSubmoduleCondition →
  S.L ≤ N → BijectiveOfRealCondition D.X S.m f → ExtSubalgebraCondition_4 D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, subalgebraInProof E a) → (∀ i j, subalgebraInProof E (valuationBound_9 D.Q' f i j)) →
  (∀ i j, subalgebraInProof E (valuationBound_9 D.Q₁ f₁ i j)) → AlgebraMapPlaceCondition T D N f y l → submonoidAbsoluteValue T (fun v => D.ackBound.mvPolynomialInProof_4 v) →
    T.disjointUnionImpl (fun v => D.ackBound.mvPolynomialInProof_4 v) + T.disjointUnionImpl l ≤ S.m * (S.m - 1) / 2 * T.disjointUnionImpl y + finrank ℚ E * V

def FinrankCondition_5 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (z : Fin 2 → K),
  adjoin k (Set.range z) = ⊤ → ∃ (j : Fin 2) (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
    X.x = l' + (z j - l)⁻¹ ∧ AnalyticOnNhdSubfieldCondition X b ∧ ValuationSubringMvPolynomial X b ∧ ∀ i, b i ≠ 0

def FrameConditionRangeCondition : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (w : ℕ),
  (J.1 : k) ∉ Set.range b → ∃ μ : K →ₗ[k] k, ∀ φ ∈ X.R w 0, μ φ = schemeSetting X z J φ

def ModelDominatesCondition : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w : ℕ), adjoin k (Set.range z) = ⊤ →
  ∀ φ ∈ X.R w 0, (∀ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b → schemeSetting X z J φ = 0) → φ = 0

def FrameConditionAdjoinCondition : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w r : ℕ) (f : Fin r → K), BijectiveOfRealCondition X w f →
  (adjoin k (Set.range z) = ⊤ → ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) ∧
    (Matrix.of fun i j => schemeSetting X z (J j) (f i)).det ≠ 0) ∧
  ∀ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) → (Matrix.of fun i j => schemeSetting X z (J j) (f i)).det ≠ 0 →
    (∃ e : Fin r → K, BijectiveOfRealCondition X w e ∧ ∀ i j, schemeSetting X z (J j) (e i) = if i = j then 1 else 0) ∧
    (∀ f' : Fin r → K, BijectiveOfRealCondition X w f' → (Matrix.of fun i j => schemeSetting X z (J j) (f' i)).det ≠ 0) ∧
    ∀ φ ∈ X.R w 0, ∀ ψ ∈ X.R w 0, (∀ j, schemeSetting X z (J j) φ = schemeSetting X z (J j) ψ) → φ = ψ

def ForAllDataSubmoduleCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (z : Fin 2 → K) (g n₀ n₁ : ℕ),
  adjoin k (Set.range z) = ⊤ → (Frame k K → genusImpl k K = g) → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N L : ℕ) (X : Frame k K)
    (s : ℕ) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K), ValuationSubringMvPolynomial X b ∧ DistCondition g n₀ n₁ N L z X b e

def SubalgebraValuationSubringCondition : Prop := FramePlaceCondition_12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), DistCondition g n₀ n₁ N L z X₀ b e →
    ∀ᶠ i in U, DistCondition g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) fun w j => Φ i (e w j)

def mvPolynomialInProof_6 : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (X : ∀ i, Frame k (F i)) (e : ∀ i w, Fin (dim g w) → F i),
  (∀ᶠ i in U, DistCondition g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) (e i)) →
    ∃ (X₀ : Frame k₀ F₀) (e₀ : ∀ w, Fin (dim g w) → F₀), DistCondition g n₀ n₁ N L z X₀ b e₀ ∧
      ∀ᶠ i in U, (X i).x = Φ i X₀.x ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, e i w j = Φ i (e₀ w j)

def NumberFieldCondition_6 (n : ℕ) (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K],
    ComputableIrreducibleCondition F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K]
  [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n), p F K C

def AlgOfSizeQuotOfSizeCondition : Prop := ∀ n, NumberFieldCondition_6 n fun F K _ _ _ _ _ C => ∀ (g n₀ n₁ N L : ℕ) (X : Frame AlgebraicClosureCarrier K) (s : ℕ)
  (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K), DistCondition g n₀ n₁ N L C.z X b e → ValuationSubringMvPolynomial X b →
    (∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) i, ∃ j, γ (b i) = b j) ∧ C.RationalPointInProof F X.x ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)

def PrimeAlgebraicNumbersPadicAlgClMul : Prop := FilterCharZeroCondition fun I U' k₀ _ φ κ _ a => ∀ (U : Ultrafilter I) (F₀ : Type) (K : I → Type) [Field F₀]
  [Algebra k₀ F₀] [∀ i, Field (K i)] [∀ i, Algebra AlgebraicClosureCarrier (K i)] [IrreducibleSubmoduleCondition k₀ F₀] [∀ i, IrreducibleSubmoduleCondition AlgebraicClosureCarrier (K i)]
  (Φ : ∀ i, F₀ → K i) (X₀ : Frame k₀ F₀) (X : ∀ i, Frame AlgebraicClosureCarrier (K i)) (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), U' = U → subfieldInProof_3 U φ Φ → (∀ᶠ i in U, (X i).x = Φ i X₀.x) →
  DistCondition g n₀ n₁ N L z X₀ b e → ∃ C : ℝ, ∀ᶠ i in U, PluricanonicalDegree.NumberFieldCondition_2 fun F _ _ _ => (∀ t, subalgebraInProof F (φ i (a t))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧ ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ,
      IsNonarchimedean v → v (L.factorial : AlgebraicClosureCarrier) = 1 → ∀ w ∈ toNNRealIdentity n₀ n₁,
        CondSuccCondition v (X i) (fun j => φ i (b j)) w (fun j => Φ i (e w j)) (-Real.log (v M))

def GenusBoxCondition : Prop := ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
  NumberFieldCondition_6 n fun F K _ _ _ _ _ C => genusImpl AlgebraicClosureCarrier K = g → ∃ (L : ℕ) (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier)
    (e : ∀ w, Fin (dim g w) → K), DistCondition g n₀ n₁ N L C.z X b e ∧ MatrixDerivationCondition C g n₀ n₁ N X b e A

def FrameDimCondition_4 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g _ _ _ s r _ _ _ : ℕ) (_ : Frame k K)
    (_ : Fin s → k) (_ : ∀ w, Fin (dim g w) → K), (Fin r → Fin s → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (g n₀ n₁ m s r N L L' L₁ : ℕ) (z : Fin 2 → K)
    (X : Frame k K) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K) (u : Fin r → Fin s → k),
    DistCondition g n₀ n₁ N L z X b e → 2 ≤ m → AtTopMeasureCondition X s m L' → AtTopMeasureCondition X s 1 L₁ → p k K g n₀ n₁ m s r L L' L₁ X b e u

def CharZeroIsAlgClosedCondition_9 : Prop := FrameDimCondition_4 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (A : ℕ) (q : Fin g → k)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k), (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, (c ν w).det ≠ 0) →
    ∃ M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁, BaseRedAlgebraMapOnFunData.InjOnSubmoduleCondition (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
      ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩

def SupportMonomialCondition : Prop := FrameDimCondition_4 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (f' : Fin (dim g m) → K)
  (f₁' : Fin g → K), BijectiveOfRealCondition X m f' → BijectiveOfRealCondition X 1 f₁' → ∃ Z : Finset k, ∀ T : Subfield k, (∀ a ∈ Z, a ∈ T) →
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k) M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    (∀ ν, q ν ∈ T) → (∀ ν w i j, c ν w i j ∈ T) →
    ∀ D : BaseRedAlgebraMapOnFunData k K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.InjOnSubmoduleCondition →
        D.ackBound.SubalgebraCondition T ∧ (∀ i j, valuationBound_9 Q' f' i j ∈ T) ∧ ∀ i j, valuationBound_9 Q₁ f₁' i j ∈ T

def SubmoduleSubgroupEquivCondition : Prop := ∀ (g n n₀ n₁ A N L₁ m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  GenusDimCondition g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, NumberFieldCondition_6 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame AlgebraicClosureCarrier K)
    (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier) (f₁ : Fin g → K) Z V,
      DistCondition g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → ExtSubalgebraCondition_4 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → IndexMatrixCondition p b u →
        NumberFieldGenusCondition_3 g n₀ n₁ N m X b e u ε (V + ε * (C.H + 1) + A₂)

def AlgebraMapCondition_5 : Prop := OddMvPolynomialCondition

def ValuationConditionRegularCondition : Prop := ValuationCondition_7 → UnivEraseCondition
def LiftRegularCondition : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → RegularImpl
def ValRegularCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → Val.ModelCondition → RegularImpl → FrameConditionValuationCondition_6
def ValRegularCondition : Prop := CardInjectiveSupportMonomialPrimes → Val.ModelCondition → FrameConditionPlaceCondition_2 → UnivEraseCondition → RegularImpl → FrameConditionValuationCondition_2
def PointsSpanCondition : Prop := CardInjectiveSupportMonomialPrimes → AbsoluteValueValuationCondition → RegularImpl → FrameConditionValuationCondition_6 → FrameConditionValuationCondition_2 → PointsImpl
def PointsRegularCondition : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → OnePointInjInjectiveData
def SystemLeadCondition_2 : Prop := TruncCarrier → PointsImpl → SubMatrixLowRelEqCases
def ArithmeticLocCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SpecialisationHeights.ModelCondition → RegularImpl → PointsImpl → AbsoluteValueIsNonarchimedean
def ValCondition_6 : Prop := FrameDerivationCondition_3 → SpecialisationHeights.ModelCondition → PointsImpl → AbsoluteValueIsNonarchimedean → FinrankFrameCondition
def TangentPointsCondition : Prop := SpecialisationHeights.ModelCondition → SubfieldSubalgebraConditionCondition_2
def TangentPointsCondition_2 : Prop := SpecialisationHeights.ModelCondition → SubfieldSubalgebraConditionCondition_2 → SubfieldSubalgebraConditionCondition
def TangentSmoothEtaleChartCondition : Prop := TruncCarrier → TangentImpl
def PointsTangentCondition : Prop := CardInjectiveSupportMonomialPrimes → DerivationAlgebraMapCondition_2
def FamIndepCondition_3 : Prop := NormValuationMeanVData → GenusConditionMatrixCondition → SpecialisationHeights.ModelCondition → PointsImpl → ElimConditionValuationCondition
def TangentDualConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → GenusConditionCondition → FrameDerivationCondition_3 → GenusConditionGenusCondition → MvPolynomialIsHomogeneousCondition_6 → FinrankFrameCondition → TangentImpl → DerivationAlgebraMapCondition_2 → ElimConditionValuationCondition → MatrixMvPolynomialMatrixZeroLocus
def DualConditionTangentCondition : Prop := UnivFilterCondition.ModelCondition → PushAckBoundCondition
def DualCondition_3 : Prop := SpecialisationHeights.ModelCondition → UnivFilterCondition.ModelCondition → SubfieldSubalgebraConditionCondition → TangentImpl → MatrixMvPolynomialMatrixZeroLocus → PushAckBoundCondition → ValuationBoundUltrafilterCarrier
def TruncCarrierModelConditionCondition : Prop := AbsoluteValueValuationCondition → PluricanonicalDegree.NumberFieldPlaceCondition → ExtIsNonarchimedeanCondition
def FamIndepCondition_2 : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → ExtIsNonarchimedeanCondition → SubTranscendentalCondition
def PointsFrameConditionCondition_3 : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → ExtIsNonarchimedeanCondition → ToMultisetCondition
def PointsFrameConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → TruncCarrier → AbsoluteValuePlaceCondition
def AbcStatementRelativeInequalityAt_2 : Prop := SpecialisationHeights.ModelCondition → UnivFilterCondition.ModelCondition → OnePointInjInjectiveData → SubfieldSubalgebraConditionCondition → AbsoluteValuePlaceCondition → GenElimCondition
def PointsFrameConditionCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → TruncCarrier → PointsImpl → OnePointInjInjectiveData → ExtIsNonarchimedeanCondition → ToMultisetCondition → AbsoluteValuePlaceCondition → GenElimCondition → FrameCondition_5
def SchemeCondition : Prop := TruncCarrier → PointsImpl → SubMatrixLowRelEqCases → FinrankFrameCondition → ExtIsNonarchimedeanCondition → AbsoluteValuePlaceCondition → NumberFieldFinrankCondition_17
def FinrankConditionCutOutInWeight_3 : Prop := CardInjectiveSupportMonomialPrimes → NodalReduction.FramePlaceCondition → FinrankCondition_5
def RegularValCondition : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → RegularImpl → FrameConditionRangeCondition
def BirationalLiftConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → Val.ModelCondition → FrameConditionPlaceCondition_2 → RegularImpl → ModelDominatesCondition
def FinrankConditionMvPolynomial : Prop := TruncCarrier → FrameConditionRangeCondition → ModelDominatesCondition → FrameConditionAdjoinCondition
def AppendCondition : Prop := UnivFilterCondition.ModelCondition → FinrankCondition_5 → FrameConditionAdjoinCondition → ForAllDataSubmoduleCondition
def BoundedDegreeCondition_6 : Prop := UnivFilterCondition.ModelCondition → SubalgebraValuationSubringCondition
def MvPolynomialCardCarrierCondition : Prop := CardInjectiveSupportMonomialPrimes → UnivFilterCondition.ModelCondition → FrameConditionAdjoinCondition → mvPolynomialInProof_6
def LiftCountCondition_2 : Prop := UnivFilterCondition.ModelCondition → FrameConditionAdjoinCondition → SubalgebraValuationSubringCondition → AlgOfSizeQuotOfSizeCondition
def FamCondition : Prop := SpecialisationHeights.ModelCondition → UnivFilterCondition.ModelCondition → PointsImpl → OnePointInjInjectiveData → SubfieldSubalgebraConditionCondition → SubalgebraValuationSubringCondition → PrimeAlgebraicNumbersPadicAlgClMul
def InterCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → SpecialisationHeights.ModelCondition → UnivFilterCondition.ModelCondition → ForAllDataSubmoduleCondition → SubalgebraValuationSubringCondition → AlgOfSizeQuotOfSizeCondition → PrimeAlgebraicNumbersPadicAlgClMul → GenusBoxCondition
def DualCondition_4 : Prop := UnivFilterCondition.ModelCondition → OnePointInjInjectiveData → SubMatrixLowRelEqCases → CharZeroIsAlgClosedCondition_9
def DistConditionCondition_2 : Prop := FrameDerivationCondition_3 → UnivFilterCondition.ModelCondition → PointsImpl → OnePointInjInjectiveData → SubMatrixLowRelEqCases → SupportMonomialCondition
def HeightTransferCondition_5 : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → UnivFilterCondition.ModelCondition → TangentImpl → PushAckBoundCondition → ValuationBoundUltrafilterCarrier → SubTranscendentalCondition → NumberFieldFinrankCondition_17 → mvPolynomialInProof_6 → CharZeroIsAlgClosedCondition_9 → SupportMonomialCondition →
  SubmoduleSubgroupEquivCondition
def CoreCondition_3 : Prop := OddGenusConditionCondition → GenElimCondition → GenusBoxCondition → SubmoduleSubgroupEquivCondition → AlgebraMapCondition_5
def FrameConditionCondition_2 : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → FrameCondition_5 → AlgebraMapCondition_5 → DimCondition

end Arithmetic.Parshin.DataImpl
