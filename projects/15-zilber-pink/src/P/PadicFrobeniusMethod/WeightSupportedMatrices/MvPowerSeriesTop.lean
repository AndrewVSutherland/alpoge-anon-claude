import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesMvPowerSeries
import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open Matrix PureShimura.PadicFrobenius Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof)
open W (PowLePowRightOneLeTwoCondition)

def Tn (s : submoduleInProof_7) (Λ : ChevalleyGroups.LtImpl s.l) (a : MatrixMvPolynomialCondition s.s.N ℂ) : Prop := ∀ Z, SubmoduleCondition s.H s.μ Λ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-Z) *ᵥ a) i ≠ 0 → s.H.wt i ∈ Λ
def GeneralPositionSubalgebraCondition : Prop := LieRingLieAlgebraCondition fun D s E y => ∀ U t, GeneralPositionImpl D U t y → ∃ q ∈ ChevalleyGroups.G s.H ⊤ ⊤, AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q ∧ ∃ Λ, GeneralPositionMatrixCondition_2 s U t y Λ (q * E)
def FrameSubmoduleCondition_2 : Prop := ∀ (D : Dt) s U t y Λ (E : frameInProof s D), GeneralPositionMatrixCondition_2 s U t y Λ E → ∀ a, a ∈ continuousLinearMapProj_3 s Λ ↔
  ad s.H.L ℂ (E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ∧ Tn s Λ a
def SubmoduleLieCondition : Prop := ∀ (s : submoduleInProof_7) Λ q (T : Set (MatrixMvPolynomialCondition s.s.N ℂ)), Lie.IsUnitCondition s.H.L q → (∀ Z ∈ T, SubmoduleCondition s.H s.μ Λ Z ∧ ∃ Z', SubmoduleCondition s.H s.μ Λ Z' ∧
    AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z') * q * ex s.H Z)) → (∀ P : MvPolynomial _ ℂ, (∀ Z ∈ T, MvPolynomial.eval Z P = 0) →
    ∀ Z, SubmoduleCondition s.H s.μ Λ Z → MvPolynomial.eval Z P = 0) → ∀ a, q *ᵥ a ∈ continuousLinearMapProj_3 s Λ → Tn s Λ a

def PrimeSubgroupZModCondition_4 : Prop := ∀ (D : Dt) (p : ℕ), p.Prime → ∀ y ∈ D.X, ∀ t : MatrixMvPolynomialCondition D.n ℤ, AdelicGaloisAction.HdImpl D y (zeroLocusGt t) → ∃ θ N, Nat.Coprime N p ∧ matrixInProof_3.DenEqvCondition D D N θ ∧
  θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt t)} ∧ ∀ m : ℕ, 0 < m → ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0
def SubgroupZModCondition_5 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ (P : Pt e) b γ η j (t : MatrixMvPolynomialCondition D.n ℤ), BsImpl P b γ → PpImpl P γ η j → AdelicGaloisAction.HdImpl D P.y (zeroLocusGt t) →
  η *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def NontriviallyNormedFieldComplete : Prop := ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
  (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) G' (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ), 0 < r → HasStrictFDerivAt (𝕜 := 𝕜) G G' 0 →
  Function.Injective G' → Tendsto ε atTop (𝓝 0) → (∀ n, LipschitzOnWith (ε n) (φ n) (Metric.ball 0 r) ∧ ‖φ n 0‖ ≤ ε n) →
  (∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ Metric.ball 0 r,
    MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) → ∃ n n', n ≠ n' ∧ ∃ z ∈ Metric.ball 0 r, φ n =ᶠ[𝓝 z] φ n'
def CardConditionSubmonoidEndCondition_2 : Prop := SubgroupTopCondition_2 fun {_ C p _} e _ => ∀ (P : Pt e) h, KInProof P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    ElimInrCondition_2 P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → subsemiringMvPolynomial 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i y a = (ev (G a)).1
def FCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ U t Λ (P : Pt e) b γ η j, GeneralPositionImpl D U t P.y → MvPolynomialTotalDegreeCondition_22 U t Λ P → BsImpl P b γ → PpImpl P γ η j →
  η *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) → (∀ a ∈ U, η *ᵥ isAdicCompleteIdeal_2 p a ∈ Submodule.span (expAevalIdentity p) (isAdicCompleteIdeal_2 p '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ → Tn e.tosubmoduleInProof_7 Λ a
def FConditionSubalgebraCondition : Prop := AddSubgroupMatrixCondition → MvPolynomialAnalyticOnNhdCondition → SubringFinrankIdentityCondition → ValuationConditionInlCondition → MatrixLieCondition_2 → FrameSubmoduleSubmoduleCondition → MvPolynomialTotalDegreeCondition_11 → LocMvPowerSeriesCondition → MatrixPosDefCondition_3 → ElimIsHomogeneousCondition → CardConditionSubmonoidEndCondition_2 → NontriviallyNormedFieldComplete → SubmoduleLieCondition → FCondition
def NumberFieldMvPolynomialCondition_2 : Prop := CharZeroCondition_3 fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ) → e.DimFinrankCondition ⊤ ϱ →
  e.DetTopCondition ϱ b → e.DetTopCondition ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ → a ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ) →
  (∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ) ∧ ∃ realInProof_38, e.DimFinrankCondition Λ realInProof_38 ∧ ∀ g, e.DetTopCondition ϱ g → e.DetTopCondition realInProof_38 g
def SubalgebraFConditionCondition : Prop := ChevalleyGroups.MvPolynomialCardCondition → MatrixPosDefCondition_3 → FrameSubmoduleCondition_2 → SubgroupZModCondition_5 → FCondition → NumberFieldMvPolynomialCondition_2 → GeneralPositionSubmoduleCondition

def TrdegGeneralTypeCondition (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d ∧ PowLePowRightOneLeTwoCondition B (d * x)
def ColIdentityCardCondition : Prop := ∀ D, Top.CastAddCondition D → Lie.SubmoduleColIdentityCondition D.L → InvariantKernel.PlaceValuationIdentityCondition D
def SubmoduleMatrixCondition_9 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : submoduleInProof_7) K N (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) x y E (σ : ℂ ≃+* ℂ) u M S Z w w', Top.CastAddCondition D → 0 < M →
  3 ∣ M → g.subringInProof_3 x y E → (∀ r, σ (x r) = x r) → σ (C.ζ 3) = C.ζ 3 → C.SrcTgtCoreConditionToRData σ y y u → AdelicGaloisAction.submoduleResidueField D M S →
  addSubgroupInProof s E Z w → addSubgroupInProof s E (σ ∘ Z) w' →
  (∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S) → ∀ᶠ z in 𝓝 (0 : ℂ), w' z ∈ SiegelModularVarieties.F.evalDistinct (C.CoreConditionGeneralPosition σ u M) S
def SubgroupTopCondition_5 (S : EvenAevalIdentityValuationData) : Prop := ∀ D (g : subgroupInProof_12 D (S.C D)), Top.CastAddCondition D → ∀ a ∈ g.𝒢, ∀ x y E U t (σ : ℂ ≃+* ℂ), a.subringInProof_3 x y E → GeneralPositionImpl D U t y →
  (∀ r, σ (x r) = x r) → ∀ z ∈ E.mulVec '' subInProof_11 D U t y, σ ∘ z ∈ E.mulVec '' subInProof_11 D U t y
def MatrixConditionSubringCondition : Prop := ∀ d J : ℕ, ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, PowLePowRightOneLeTwoCondition X (P.coeff μ)) → (∀ i, TrdegGeneralTypeCondition X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → TrdegGeneralTypeCondition (X ^ c) (φ.coeff ν)
structure BaseIntNotPairCases {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (s : submoduleInProof_7) {K N} (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) (x : g.R →+* ℂ) {d : ℕ}
    (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin d) ℂ)) : Prop where
  pt : (∀ r, (ψ r).constantCoeff = x r) ∧ ∀ a, ψ (g.o a) = .C (x (g.o a))
  low : SubmoduleCondition s.H s.μ ⊤ W ∧ ∀ i, (W i).constantCoeff = 0
  expIdentity_11 : ∃ Y : FlipCondition s.s.N (MvPowerSeries (Fin d) ℂ), Y.map MvPowerSeries.constantCoeff = 1 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * ex s.H W) ∧
    ∀ δ : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
def SubmoduleMatrixCondition_7 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : submoduleInProof_7) K N (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) x y E Λ (q c : FlipCondition s.s.N ℂ) n δ, g.subringInProof_3 x y E → Lie.IsUnitCondition s.H.L q →
  AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q → matrixInProof_3.DenEqvCondition D D n δ → matrixInProof_3.algebraicIndependentEqZero δ y = y → E * matrixInProof_3.idealEqFinrank δ = c * E → ∃ (I : Fin (matrixIdentity_10 s Λ) → _) (ψ ψ' : _)
    (W W' Z : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin (matrixIdentity_10 s Λ)) ℂ)),
    BaseIntNotPairCases s g x ψ W ∧ BaseIntNotPairCases s g x ψ' W' ∧ (∀ i, ψ (g.f (I i)) = .C (x (g.f (I i))) + .X i) ∧ SubmoduleCondition s.H s.μ Λ Z ∧
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec ∧
    AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
    ∀ R : MvPolynomial (Fin (C.r 3) ⊕ Fin (C.r 3)) ℂ, subalgebraInProof_8 s Λ (q * E) {z | MvPolynomial.eval (Sum.elim (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) g.i z)
      (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) g.i (matrixInProof_3.algebraicIndependentEqZero δ z))) R = 0} → MvPolynomial.aeval (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)) R = 0
def MvPowerSeriesDegreeCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : submoduleInProof_7) K N (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ,
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → BaseIntNotPairCases (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → TrdegGeneralTypeCondition X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → TrdegGeneralTypeCondition (X ^ c) ((W i).coeff ν)
def SubmoduleMvPowerSeriesCondition : Prop := ∀ s : submoduleInProof_7, (∀ a : MatrixMvPolynomialCondition s.s.N ℂ, (∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  ∃ c : ℕ, ∀ (X : ℝ) Λ (q : FlipCondition s.s.N ℂ) (W Z : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin (matrixIdentity_10 s Λ)) ℂ)), 2 ≤ X → Lie.IsUnitCondition s.H.L q → SubmoduleCondition s.H s.μ ⊤ W →
    SubmoduleCondition s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition X ((W i).coeff ν)) →
    (∃ L : FlipCondition s.s.N ℂ, (∀ i j, TrdegGeneralTypeCondition (X ^ c) (L i j)) ∧ ∀ a, Tn s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition X ((Z i).coeff ν)) → ∀ i j, TrdegGeneralTypeCondition (X ^ c) (q i j))
def ContainsSpecialLinearCardCondition_5 (S : EvenAevalIdentityValuationData) : Prop := ∀ D (g : subgroupInProof_12 D (S.C D)), Top.CastAddCondition D → InvariantKernel.PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.subringInProof_3 x y E →
  (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → GeneralPositionImpl D U t y → D.MatrixSubmoduleCondition U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → FlipCondition g.s.N ℂ,
    (∀ l i j, TrdegGeneralTypeCondition ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' subInProof_11 D U t y ↔ ∀ l, L l *ᵥ z = 0
def MvPolynomialFiniteDimensional : Prop := ∀ S, SpecialClosureComplexity.PlaceGenusCondition S → SpecialClosureComplexity.subalgebraInProof_28 → IntermediateFieldPrimesCondition → MatrixLieCondition_2 → FrameSubmoduleSubmoduleCondition → GeneralPositionSubalgebraCondition → FrameSubmoduleCondition_2 → MatrixConditionSubringCondition → SubmoduleMatrixCondition_7 → MvPowerSeriesDegreeCondition → SubmoduleMvPowerSeriesCondition → ContainsSpecialLinearCardCondition_5 S
def NumberFieldCardCondition_11 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ∃ c : ℕ, ∀ (x : κ → ℂ) (k : H.snocLast) (X : ℝ),
  FiniteDimensional ℚ k → 2 ≤ X → (∀ i, x i ∈ k ∧ TrdegGeneralTypeCondition X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.snocLast), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ TrdegGeneralTypeCondition ((Module.finrank ℚ k + X) ^ c) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def NumberFieldValuationSubringCondition : Prop := ∀ s : submoduleInProof_7, ∃ c r : ℕ, ∀ (k : H.snocLast) (X : ℝ) (L : Fin 2 → FlipCondition s.s.N ℂ) Λ, ∀ q ∈ ChevalleyGroups.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, TrdegGeneralTypeCondition X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q → (∀ z, q *ᵥ z ∈ continuousLinearMapProj_3 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.snocLast) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ TrdegGeneralTypeCondition ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ ChevalleyGroups.G s.H ⊤ (Subring.closure (Set.range b)), AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ continuousLinearMapProj_3 s Λ ↔ ∀ l, L l *ᵥ z = 0
def FiniteDimensionalNumberField_2 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (k : H.snocLast) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ TrdegGeneralTypeCondition X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def TopSubalgebraCondition : Prop := ∀ S, Top.IdealMvPolynomialCondition_3 → ChevalleyGroups.MvPolynomialCardCondition → SubringCountableCondition → MatrixLiftCondition_2 → MvPolynomialSubringCondition_2 → PadicFrobenius.SubmoduleIsHomogeneousCondition → SubringFinrankIdentityCondition → RelativeInequalityAtSubringCondition → ColIdentityCardCondition → GeneralPositionSubalgebraCondition → SubgroupTopCondition_5 S → ContainsSpecialLinearCardCondition_5 S → NumberFieldValuationSubringCondition → FiniteDimensionalNumberField_2 → SubgroupCondition_2 S
def YUConditionCondition_4 : Prop := ∀ S, InvariantKernel.EtaleCoordinatesCondition S → H.PtsTailGtCondition → YUCondition → ColIdentityCardCondition → MvPolynomialTotalDegreeCondition_11 → AffineHeightSubfieldCondition S

end PureShimura.PowerSeriesExpansions
