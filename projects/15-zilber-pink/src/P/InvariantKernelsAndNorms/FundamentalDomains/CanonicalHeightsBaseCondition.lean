import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
import P.InvariantKernelsAndNorms.FundamentalDomains.RangeIdentity
import P.PureShimuraVarieties.LieLattices.Ext
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SingleMemSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open MeasureTheory Filter Topology RealInnerProductSpace

structure InlCondition (G : Type) [Group G] where
  H : Type
  [nm : NormedAddCommGroup H]
  [matrixInProof : InnerProductSpace ℝ H]
  [cp : CompleteSpace H]
  π : G →* (H ≃ₗᵢ[ℝ] H)
attribute [instance] InlCondition.nm InlCondition.matrixInProof InlCondition.cp
def InlCondition.submoduleMatrix_2 {G : Type} [Group G] (R : InlCondition G) (A : Set G) (v : R.H) : Prop := ∀ g ∈ A, R.π g v = v
def SubmoduleCharZeroCondition (P : ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [MeasurableSpace 𝒢], Measure 𝒢 → Subgroup 𝒢 → Prop) : Prop :=
  ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢]
    [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (ν : Measure 𝒢) [ν.IsHaarMeasure] (Γ : Subgroup 𝒢)
    [DiscreteTopology Γ], P 𝒢 ν Γ
def IsFundamentalDomainMeasurableSet : Prop := SubmoduleCharZeroCondition fun 𝒢 _ _ _ ν Γ => ∃ F, IsFundamentalDomain Γ F ν ∧ ∀ (B B' : ℕ → Set 𝒢) (m : ℕ → ℕ),
  (∀ i, MeasurableSet (B' i)) → (∀ g, ∃ γ ∈ Γ, ∃ i, 0 < m i ∧ γ * g ∈ B i) → (∀ i, ∀ g ∈ B i, m i ≤ {γ ∈ Γ | γ * g ∈ B' i}.encard) →
    ν F ≤ ∑' i, ν (B' i) / m i
def PrimrecSubringCondition : Prop := SubmoduleCharZeroCondition fun 𝒢 _ _ _ ν Γ => ∀ (Δ : Subgroup 𝒢) (Λ : ℕ → Subgroup 𝒢) F (κ : 𝒢 → ℝ), Γ ≤ Δ → Λ 0 = Γ → Antitone Λ →
  (∀ j, (Λ j).relIndex Γ ≠ 0 ∧ ∀ α ∈ Δ, ∃ i, ∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → IsFundamentalDomain Γ F ν → ν F < ⊤ → Continuous κ →
  HasCompactSupport κ → (∀ g, 0 ≤ κ g ∧ κ g ≤ 1) → ∃ (R : InlCondition Δ) (k : 𝒢 → R.H) (e : R.H),
    Dense {v | ∃ j, R.submoduleMatrix_2 {α | α.1 ∈ Λ j} v} ∧ R.submoduleMatrix_2 Set.univ e ∧ ‖e‖ = 1 ∧ ∀ g, R.submoduleMatrix_2 {α | α.1 ∈ Γ} (k g) ∧
      ⟪k g, e⟫ * ν.real F = ∫ x, κ x ∂ν ∧ ((∀ γ ∈ Γ, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1) → ‖k g‖ ^ 2 ≤ ⟪k g, e⟫) ∧
      ∀ g', (∀ α, ⟪R.π α (k g), k g'⟫ ≠ 0 → ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ x, κ x ≠ 0 ∧ κ (g'⁻¹ * (γ' * α * γ) * g * x) ≠ 0) ∧
        ∀ v j, R.submoduleMatrix_2 {α | α.1 ∈ Λ j} v → Dense (Subtype.val '' {α | R.π α v = v}) → ⟪v, k g⟫ = ⟪v, k g'⟫
def ValuationSubringCondition_2 : Prop := ∀ (Δ G : Type) [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : Δ →* G) (R : InlCondition Δ),
  DenseRange p → Dense {v | ∃ O ∈ 𝓝 (1 : G), R.submoduleMatrix_2 (p ⁻¹' O) v} → ∃ π : G →* (R.H ≃ₗᵢ[ℝ] R.H), (∀ α, π (p α) = R.π α) ∧
    ∀ v, Continuous (π · v) ∧ ∀ O, IsOpen O → R.submoduleMatrix_2 (p ⁻¹' O) v → ∀ g ∈ O, π g v = v
def OrderIntermediateFieldCondition : Prop := ∀ (G : Type) [Group G] (R : InlCondition G) (x z : Fin 3 → G) (r j : ℕ) (u v u₀ : R.H), r.Prime → 16 ≤ r →
  (∀ i, x i * x (i + 1) = x (i + 1) * x i * z i ∧ Commute (z i) (x i) ∧ Commute (z i) (x (i + 1)) ∧
    Dense {w | ∃ m, R.π (z i ^ r ^ m) w = w}) → R.submoduleMatrix_2 (Set.range x) u₀ → (∀ w, R.submoduleMatrix_2 (Set.range x) w → ⟪u - u₀, w⟫ = 0) →
  ‖u‖ * ‖v‖ < 2 ^ j * |⟪u₀, v⟫| → ∃ s : List (G × G), s.length = j + 1 ∧
    (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) ∧ ⟪R.π (s.map fun p => p.1 * p.2).prod u, v⟫ ≠ 0
def SubfieldSubringCondition : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) [Fact r.Prime],
  (∀ (x : Fin 3 → Fin 3 → ℚ_[r] → G) (S : Subgroup G), IsClosed (S : Set G) → (∀ i j, i ≠ j → Continuous (x i j) ∧ ∀ a b,
    x i j (a + b) = x i j a * x i j b ∧ ∀ k, k ≠ i → k ≠ j → x i j a * x j k b * (x i j a)⁻¹ * (x j k b)⁻¹ = x i k (a * b)) → x 0 1 1 ∈ S → x 1 2 1 ∈ S →
    x 2 0 (r : ℚ_[r])⁻¹ ∈ S → ∀ i j a, i ≠ j → x i j a ∈ S) ∧ ∀ (R : InlCondition G) v a g, Continuous (R.π · v) → R.π a v = v →
      Tendsto (fun m : ℕ => a ^ m * g * (a ^ m)⁻¹) atTop (𝓝 1) → R.π g v = v
def CharZeroIsNilpotentCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] n (E F H : FlipCondition n K), IsNilpotent E → IsNilpotent F → E * F - F * E = H →
  let x := fun A : FlipCondition n K => IsNilpotent.exp A
  (Commute H E → Commute H F → IsNilpotent H ∧ x E * x F = x F * x E * x H) ∧ (H * E - E * H = (2 : K) • E →
    H * F - F * H = -((2 : K) • F) → ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ ∧ ∀ (t : K) (m : ℤ) v, t ≠ 0 →
      H *ᵥ v = (m : K) • v → (x (t • E) * x (-t⁻¹ • F) * x (t • E) * (x (-E) * x F * x (-E))) *ᵥ v = t ^ m • v)
section
variable (D : Dt) {r : ℕ} [Fact r.Prime]
def totalDegreeGt (Z : MatrixMvPolynomialCondition D.n ℚ_[r]) : FlipCondition D.n ℚ_[r] := IsNilpotent.exp (ad D.L ℚ_[r] Z)
structure NumberFieldIndepConditionCondition (Z : Fin 3 → Fin 3 → MatrixMvPolynomialCondition D.n ℚ_[r]) (a : MatrixMvPolynomialCondition D.n ℚ_[r]) : Prop where
  rel : ∀ i j, i ≠ j → ad D.L _ (Z i j) ^ 3 = 0 ∧ ad D.L _ (Z i j) ^ 2 *ᵥ Z j i = -((2 : ℚ_[r]) • Z i j) ∧ ∀ k, k ≠ i → k ≠ j →
    ad D.L _ (Z i j) *ᵥ Z j k = Z i k ∧ ad D.L _ (Z i j) *ᵥ Z i k = 0 ∧ ad D.L _ (Z i j) *ᵥ Z k j = 0
  all : ∀ W : Submodule ℚ_[r] (MatrixMvPolynomialCondition D.n ℚ_[r]), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤
  aevalIff_3 : (minpoly ℚ_[r] (ad D.L _ a)).Separable ∧ ad D.L _ a *ᵥ ad D.L _ (Z 0 1) *ᵥ Z 1 0 = 0 ∧
    ∀ b b', ad D.L _ a *ᵥ b = 0 → ad D.L _ a *ᵥ b' = 0 → ad D.L _ b *ᵥ b' = 0
end
def PrimeAdjoinCondition : Prop := ∀ D₀, IsStarProjectionCondition D₀ → MatrixLieCondition_3 D₀ → ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∀ n, ∃ c : ℕ, ∀ D ι X, IsStarProjectionCondition D → D.n ≤ n →
  PrimeMatrixCondition D₀ D ι X X → ∃ Z a, NumberFieldIndepConditionCondition D (r := r) Z a ∧ ∀ g ∈ Algebra.adjoin ℤ_[r] (Set.range fun p : Fin 3 × Fin 3 => ad D.L ℚ_[r] (Z p.1 p.2)),
    ∀ i j, ‖g i j‖ ≤ (X + 2) ^ c
def CharZeroIsAlgClosedCondition_5 : Prop := ∀ (D : Dt) (r : ℕ) [Fact r.Prime] (S : Submonoid (FlipCondition D.n ℚ_[r])) (N : Set (MatrixMvPolynomialCondition D.n ℚ_[r])),
  (∀ Z ∈ N, IsNilpotent (ad D.L _ Z) ∧ ∀ t : ℚ_[r], totalDegreeGt D (t • Z) ∈ S) → (∀ W, Lie.Sub D.L W → (∀ Z ∈ N, Z ∈ W) → W = ⊤) →
    ∃ ε > 0, ∀ g, Lie.IsUnitCondition D.L g → E.subringInProof_13 ε g 1 → g ∈ closure (S : Set (FlipCondition D.n ℚ_[r]))
def SubmoduleMeasureCondition : Prop := ∀ (D : Dt) (M : ℕ) (τ : FlipCondition D.n ℚ), IsStarProjectionCondition D → 0 < M → D.subsemiringDep D τ → (∃ x ∈ D.X, aevalIff_2 τ x = x) → ¬ IsOfFinOrder τ →
  subgroupInProof_4 D ⊆ closure (matrixInProof_6 '' Submonoid.closure (insert τ (isAlgebraicIff '' D.subMembership M)))
def SubalgebraPrimeCondition_4 : Prop := IsHomogeneousAevalCondition → ChevalleyGroups.CharZeroSubmoduleCondition_2 → SubmoduleMeasureCondition
def BoxSubmoduleCondition_2 : Prop := ∀ (D : Dt) (r : ℕ) [Fact r.Prime] Z a (S : Subgroup (GL (Fin D.n) ℚ_[r])), IsStarProjectionCondition D → 3 < r → NumberFieldIndepConditionCondition D Z a →
  IsClosed (S : Set (GL (Fin D.n) ℚ_[r])) → (∀ i j (t : ℚ_[r]) g, i ≠ j → g.1 = totalDegreeGt D (t • Z i j) → g ∈ S) →
  (∀ s ∈ S, ∀ Y g, IsNilpotent (ad D.L _ Y) → g.1 = totalDegreeGt D Y → Tendsto (fun m : ℕ => s ^ m * g * (s ^ m)⁻¹) atTop (𝓝 1) → g ∈ S) →
    (∃ j, ∀ γ ∈ D.subMembership (3 * r ^ j), ∃ g ∈ S, g.1 = E.canonicalHeights_3 (isAlgebraicIff γ)) ∧
      subgroupInProof_4 D ⊆ closure (matrixInProof_6 '' {α ∈ E.subfieldInProof_2 D r 3 | ∃ g ∈ S, g.1 = E.canonicalHeights_3 α})
def SubMembershipArithmeticAction_13 : Prop := CharZeroIsNilpotentCondition → CharZeroIsAlgClosedCondition_5 → E.ContinuousUncurryCondition → SubmoduleMeasureCondition → BoxSubmoduleCondition_2
def ValuationSubringContainsSpecial : Prop := ValuationSubringIsTranscendenc fun c D X => ∃ (p : ℕ → MatrixMvPolynomialCondition D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ i, 0 < m i ∧ submoduleResidueField D 1 (arithmeticAction γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, submoduleResidueField D 1 y (p i) → m i ≤ {γ ∈ D.subMembership 3 | submoduleResidueField D c (arithmeticAction γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
def DerivationConditionCondition_9 : Prop := ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → PosDefCardCondition → MemPtsSubMembershipCondition → SubsemiringDepCoprimeCondition → IsFundamentalDomainMeasurableSet → PrimrecSubringCondition → ValuationSubringCondition_2 → OrderIntermediateFieldCondition → SubfieldSubringCondition → CharZeroIsNilpotentCondition → PrimeAdjoinCondition → E.DerivationCondition → BoxSubmoduleCondition_2 → ValuationSubringContainsSpecial → SubmoduleMatrixAlgebraicCondition

structure subgroupInProof_3 (D : Dt) (J : MatrixMvPolynomialCondition D.n ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (e f : ι → MatrixMvPolynomialCondition D.n ℂ) : Prop where
  det : A.det ≠ 0 ∧ J ∈ D.X
  rel : ∀ i j, ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ f i = -(A i j • f i) ∧
    (i ≠ j → ad D.L ℂ (e i) *ᵥ f j = 0)
  existsValuationSubringAlgebraMap : ∀ i, e i ≠ 0 ∧ ∃ c : ℂ, (N.polynomialMvPolynomial D J).map ofReal *ᵥ star (e i) = c • f i
  gen : ∀ W, Lie.Sub D.L W → (∀ i, e i ∈ W ∧ f i ∈ W) → W = ⊤
def SubgroupComapIdentityCondition : Prop := ∀ D J m (A : FlipCondition m ℤ) e f, subgroupInProof_3 D J A e f → ∃ e' f', subgroupInProof_3 D J A e' f' ∧
  ∀ i, ad D.L ℂ (comapIdentity J) *ᵥ e' i = 0 ∨ ad D.L ℂ (comapIdentity J) *ᵥ e' i = I • e' i
def SubmoduleSubgroupCondition_2 (D : Dt) (g : FlipCondition D.n ℝ) : Prop := ∀ (m : ℕ) (W : Submodule ℂ ((Fin m → Fin D.n) → ℂ)),
  (∀ h ∈ subgroupInProof_4 D, ∀ w ∈ W, AutomorphicForms.G.matrixZMod (Fin m) (h.map ofReal) *ᵥ w ∈ W) → ∀ w ∈ W, AutomorphicForms.G.matrixZMod (Fin m) (g.map ofReal) *ᵥ w ∈ W
def ElimInrGroundCondition : Prop := ∀ (D : Dt) (α : FlipCondition D.n ℚ) (q : ℕ), D.subsemiringDep D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → SubmoduleSubgroupCondition_2 D (matrixInProof_6 α)
def UniformBoundsGeneralPosition : Prop := ∀ D J m (A : FlipCondition m ℤ) e f, subgroupInProof_3 D J A e f → ∀ g, StarCastGtCondition D g → SubmoduleSubgroupCondition_2 D g → g ∈ subgroupInProof_4 D
def IsTopologicalGroupCondition : Prop := IsHomogeneousAevalCondition → ElimInrGroundCondition
def CanonicalHeightsBaseCondition : Prop := IsHomogeneousAevalCondition → SubgroupComapIdentityCondition → UniformBoundsGeneralPosition

end PureShimura.InvariantKernel
