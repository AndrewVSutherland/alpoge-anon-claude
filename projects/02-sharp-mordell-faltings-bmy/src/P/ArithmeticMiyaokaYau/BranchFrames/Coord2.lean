import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.SlopeInequalities.DimNonunits

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

set_option linter.unusedVariables false

variable {k K : Type} [Field k] [Field K] [Algebra k K] {S : DepTauCardDepData}

namespace MatrixDimDimData

variable (z : MatrixDimDimData k S) (v : k → ℝ) (ν : ℕ) (m : ℕ → ℕ)

def coordImpl (t : FlatComapBoundMemSpanData S) (j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) : k :=
  ((z.E.submatrix id S.σ).updateRow j fun l => z.rangeEqTop ν l t).det / (z.E.submatrix id S.σ).det

def logBound (j : ℕ) : FlatComapBoundMemSpanData S → ℝ := Sum.elim (fun _ => (v z.q ^ m j)⁻¹) (Sum.elim (fun _ => (v z.q)⁻¹) fun _ => 0)

def maximalIdealIdentity : ℝ := Real.log (max 1 (⨆ x : FlatComapBoundMemSpanData S × {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < ν},
  v (z.coordImpl ν x.1 x.2) * z.logBound v m x.2.1 x.1))

end MatrixDimDimData

namespace PowBoundAddBoundLamSqLeData

variable (z : PowBoundAddBoundLamSqLeData k S) (J : ℕ) (v : k → ℝ)

def maxAevalIdentity (x : Fin S.g × IntMetricSpaceMulActionDepClass S.g J) : ℝ :=
  (2 * S.g - 2) * (max ((z.c x.1).aevalIdentity_4 v x.2.ν) (valuationEqOne_2 v z.b z.u 1 - x.2.α * rankLeMinpoly v (z.c x.1).q) +
    valuationEqOne_2 v z.b z.u S.r - valuationEqOne_2 v z.b z.u 1) + 3 * x.2.z * rankLeMinpoly v (z.c x.1).q +
      S.A * ((z.c x.1).delta v (wt v z.b z.ξ) + (z.c x.1).maximalIdealIdentity v x.2.ν x.2.m)

def minInProof_6 : ℝ := min ((2 * S.g - 2) * valuationEqOne_2 v z.b z.u S.r) (⨅ x, z.maxAevalIdentity J v x)

def minIntegralIdentity : ℝ := S.m * (S.m - 1) / 2 * z.minInProof_6 J v + z.integralIdentity v - z.logInProof_44 v

end PowBoundAddBoundLamSqLeData

def BaseRedAlgebraMapOnFunData.gen (D : BaseRedAlgebraMapOnFunData k K S) (ν : Fin S.g) (n : ℕ) : FlatComapBoundMemSpanData S → K :=
  Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) * D.G ν _ t.2.2)
    (Sum.elim (fun t => if n ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)

namespace SubringOrderExponentTestData

def ArithmeticSubmoduleMatrixCondition {K : Type} [Field K] (A : Subfield K) (f : IsCompactContDiffCondition K → ℝ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ EvenEvenData A fun τ => n * f τ

def GenusDimCondition (g n₀ n₁ A : ℕ) : Prop := GenusCondition_2 fun L Ω F _ _ _ _ _ X β s b => genusImpl Ω F = g →
  ∀ (r J : ℕ) (κ : IntMetricSpaceMulActionDepClass g J) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω)
    (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = evalEqZero X b (u a) η) →
    MonicCondition (fun a => β a) X b n₀ n₁ G q κ.ν u δ θ → SecNilIsNilpotentSecData (fun a => β a) X n₀ n₁ G q κ.ν κ.m δ →
      EtaleCoordinatesGenusCondition_2 L X β ξ ((2 * g - 2) * (max θ (valuationEqOne_2 (fun a => β a) b u 1 - κ.α * rankLeMinpoly (fun a => β a) q) +
        valuationEqOne_2 (fun a => β a) b u r - valuationEqOne_2 (fun a => β a) b u 1) + 3 * κ.z * rankLeMinpoly (fun a => β a) q + A * δ)

def AbsoluteValueIsNonarchimedean : Prop := LamDataCondition fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ (ν : Fin S.g) (n : ℕ),
  (∀ t, ∃ c, (D.oneLeValuation ν).dimCarrier v n t = v c) ∧ 0 < submatrixDet v ((D.oneLeValuation ν).matrixDim_2 n) ((D.oneLeValuation ν).dimCarrier v n) ∧
    ∀ η, η ∈ mulEqCol v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n ↔
      ∃ a, idealEqLog v ((D.oneLeValuation ν).matrixDim_2 n) ((D.oneLeValuation ν).dimCarrier v n) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def FinrankFrameCondition : Prop := LamDataCondition fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ (ν : Fin S.g) (n : ℕ), 0 ≤ (D.oneLeValuation ν).delta v (wt v D.b D.ackBound.ξ) ∧
    0 ≤ (D.oneLeValuation ν).aevalIdentity_4 v n ∧ (∀ δ, (D.oneLeValuation ν).delta v (wt v D.b D.ackBound.ξ) ≤ δ →
      MonicCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u δ ((D.oneLeValuation ν).aevalIdentity_4 v n)) ∧
    ∀ θ, 0 ≤ θ → MonicCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u 0 θ →
      (D.oneLeValuation ν).delta v (wt v D.b D.ackBound.ξ) = 0 ∧ (D.oneLeValuation ν).aevalIdentity_4 v n ≤ θ

def AbsoluteValueCondition : Prop := LamDataCondition fun S k K _ _ _ D => ∀ (v : AbsoluteValue k ℝ) (ν : Fin S.g) (n : ℕ) (m : ℕ → ℕ),
  0 ≤ (D.oneLeValuation ν).maximalIdealIdentity v n m ∧ ∀ δ, 0 ≤ δ → ((D.oneLeValuation ν).maximalIdealIdentity v n m ≤ δ ↔ SecNilIsNilpotentSecData v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n m δ)

def SubfieldSubalgebraConditionCondition_3 : Prop := ∀ (K : Type) [Field K] (A : Subfield K) (S : DepTauCardDepData) (z : PowBoundAddBoundLamSqLeData K S) (J : ℕ), z.SubalgebraCondition A →
  ArithmeticSubmoduleMatrixCondition A (fun τ => (z.map τ.φ).minInProof_6 J τ.v) ∧ ArithmeticSubmoduleMatrixCondition A fun τ => (z.map τ.φ).minIntegralIdentity J τ.v

def MatrixMvPolynomialMatrixZeroLocus : Prop := LamDataCondition fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (J n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), ElimInrCondition L t → GenusDimCondition S.g S.n₀ S.n₁ S.A → LinearIndependentAevalCondition p D.b D.u →
    SubmoduleColIdentityCondition (fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.minInProof_6 J (avImpl β.1)) → 0 ≤ eNNRealLeBall fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.minIntegralIdentity J (avImpl β.1)

def ValuationBoundUltrafilterCarrier : Prop := FilterCharZeroCondition fun I U K _ φ κ _ a => ∀ (S : DepTauCardDepData) (F : Type) [Field F] [Algebra K F] [IrreducibleSubmoduleCondition K F]
  (D : BaseRedAlgebraMapOnFunData K F S) (J n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.InjOnSubmoduleCondition →
  GenusDimCondition S.g S.n₀ S.n₁ S.A → LinearIndependentAevalCondition p D.b D.u → D.ackBound.SubalgebraCondition A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, subalgebraInProof E (φ i c)) →
      submonoidAbsoluteValue T (fun v => (D.ackBound.map (φ i)).minIntegralIdentity J v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.disjointUnionImpl fun v => (D.ackBound.map (φ i)).minIntegralIdentity J v

structure AlgebraMapPlaceCondition {E K : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] (T : Ext E)
    {S : DepTauCardDepData} (D : BaseRedAlgebraMapOnFunData AlgebraicClosureCarrier K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ) : Prop where
  fs : submonoidAbsoluteValue T y ∧ submonoidAbsoluteValue T l
  integralIdentity : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → PlaceImpl AlgebraicClosureCarrier K, (∀ j, (Q j).oneLeFinrank 0 D.X.x) →
    Real.exp (l v) * natDegreeEqDet v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * valuationEqOne_2 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * valuationEqOne_2 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : AlgebraicClosureCarrier) = 1 ∧
    ∃ ν : Fin S.g, MonicConditionMaxCondition (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) J D.u (y (T.fin v))

def NumberFieldFinrankCondition_17 : Prop := PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ (T : Ext E) (S : DepTauCardDepData) (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K]
  [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (D : BaseRedAlgebraMapOnFunData AlgebraicClosureCarrier K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.InjOnSubmoduleCondition →
  S.L ≤ N → BijectiveOfRealCondition D.X S.m f → ExtSubalgebraCondition_4 D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, subalgebraInProof E a) → (∀ i j, subalgebraInProof E (valuationBound_9 D.Q' f i j)) →
  (∀ i j, subalgebraInProof E (valuationBound_9 D.Q₁ f₁ i j)) → AlgebraMapPlaceCondition T D N J f y l → submonoidAbsoluteValue T (fun v => D.ackBound.minIntegralIdentity J v) →
    T.disjointUnionImpl (fun v => D.ackBound.minIntegralIdentity J v) + T.disjointUnionImpl l ≤ S.m * (S.m - 1) / 2 * T.disjointUnionImpl y + finrank ℚ E * V

def SubmoduleSubgroupEquivCondition : Prop := ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  GenusDimCondition g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, NumberFieldCondition_6 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame AlgebraicClosureCarrier K)
    (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier) (f₁ : Fin g → K) Z V,
      DistCondition g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → ExtSubalgebraCondition_4 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → IndexMatrixCondition p b u →
        DimSubmoduleCondition_2 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end SubringOrderExponentTestData

end Arithmetic.Parshin.DataImpl
