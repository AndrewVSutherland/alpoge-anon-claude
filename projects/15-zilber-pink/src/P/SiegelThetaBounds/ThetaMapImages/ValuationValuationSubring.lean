import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition
import P.PureShimuraVarieties.LieLattices.UniformBounds
import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition
import P.SiegelThetaBounds.IntegralClosureBounds.MatrixZMod

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology Metric
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 IC MonicNatDegreeCondition_2)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.N (intermediateFieldInProof subalgebraInProof)
open scoped IntermediateField

abbrev fractionRingAlgebraMap {n : ℕ} (l : ℕ) (A : FlipCondition n ℤ) : FlipCondition n (ZMod l) := A.map Int.cast
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
def IsIntegralSubgroupCondition (ζ : ℂ) : Prop := IsIntegral ℤ ζ ∧ C.ζ 3 ∈ ℚ⟮ζ⟯
structure Ls (ζ : ℂ) (m l Y : ℕ) where
  k : ℕ
  j : ℕ
  G : Subgroup (Equiv.Perm (Fin k))
  red : G →* FlipCondition D.n (ZMod l)
  ι : D.subMembership 3 →* G
  b : MatrixMvPolynomialCondition D.n ℝ → Fin m × Fin k → ℂ
  card : k ≤ Y ∧ Nat.card G ≤ Y
  differentiableAtGtTop : ∀ a, (fun x => b x a) ∈ D.castGtDet
  subMembership : ∀ γ, red (ι γ) = fractionRingAlgebraMap l γ.1.1
  matrixEqExp : ∀ γ, ∀ x ∈ D.X, ∀ a ω i,
    b (arithmeticAction γ.1 x) (a, (ι γ).1 ω) * C.θ 3 x i ^ j = b x (a, ω) * C.θ 3 (arithmeticAction γ.1 x) i ^ j
  overSpec : ∀ σ x x' u, σ ζ = ζ → C.SrcTgtCoreConditionToRData σ x x' u → ∃ g : G, red g = fractionRingAlgebraMap l (u l) ∧ ∀ i a ω,
    σ (b x (a, ω) / C.θ 3 x i ^ j) = b x' (a, g.1 ω) / C.θ 3 x' i ^ j
  small : ∀ i, ∃ p, MonicNatDegreeCondition_2 p Y ∧ ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (mvPolynomialInProof_8 (totalDegreeEqAeval (C.θ 3) i x)) (b x a / C.θ 3 x i ^ j) = 0
  sep : ∀ x ∈ D.X, ∀ ω ω', (∀ a, b x (a, ω) = b x (a, ω')) → ω = ω'
variable {C}
def Ls.U {ζ m l Y} (Λ : Ls C ζ m l Y) (c₀ : Fin (C.r 3)) (x : MatrixMvPolynomialCondition D.n ℝ) (a : Fin m × Fin Λ.k) : ℂ := Λ.b x a / C.θ 3 x c₀ ^ Λ.j
def Ls.mapDomainEqDegree {ζ m l Y} (Λ : Ls C ζ m l Y) {F : Type} (g : Λ.G) (U : Fin m × Fin Λ.k → F) (a : Fin m × Fin Λ.k) : F := U (a.1, g.1 a.2)
variable (C)
def CanonicalHeightsCondition_2 (ζ : ℂ) (m : ℕ) : Prop := ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ l : ℕ, l.Prime ∧ Z < l ∧ l ≤ Z ^ c ∧ ¬ l ∣ N ∧ Nonempty (Ls C ζ m l (Z ^ c))
def SubmoduleSubringCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ ζ m, IsIntegralSubgroupCondition (S.C D) ζ ∧ CanonicalHeightsCondition_2 (S.C D) ζ m

def IsAlgebraicCondition_9 : Prop := ∀ (P ι κ : Type) [Fintype ι] [Fintype κ] (e : ι → P → ℂ) (f : κ → P → ℂ) (r : ι → ℂ) (s : κ → ℂ),
  (∀ p, (∀ i, IsAlgebraic ℚ (e i p)) ∧ (∀ i, IsAlgebraic ℚ (f i p)) ∧ (∑ i, r i * e i p) * (∑ i, s i * f i p) ≠ 0 ∧
    IsAlgebraic ℚ ((∑ i, r i * e i p) * ∑ i, s i * f i p)) →
  (∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (b i)) →
    (∀ p, (∑ i, a i * e i p) * ∑ i, b i * f i p = 0) → a = 0 ∨ b = 0) → ∀ i j, IsAlgebraic ℚ (r i * s j)
def BasisIntermediateFieldCondition : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (φ : κ → MvPowerSeries (Fin n) ℂ),
  (∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) → ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ,
    ((c * P.totalDegree : ℕ) : ℕ∞) < (aeval φ P).order → aeval φ P = 0
def evalGtIdentity (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (a : ℂ) : FlipCondition D.n ℂ := a • D.natDegreeNeEval_2 y + a⁻¹ • D.pm y + (1 - D.natDegreeNeEval_2 y - D.pm y)
def TorsionPointsIsOfFinAddOrder : Prop := ∀ (D : Dt) y, D.FiniteDimensionalStarCondition y → ∃ (K : snocLast) (s : List (ℂ ≃+* ℂ)), FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
  (∀ i j, D.natDegreeNeEval_2 y i j ∈ K ∧ D.pm y i j ∈ K) ∧ (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧
  (∀ (σ : ℂ ≃+* ℂ) a b, Commute ((evalGtIdentity D y a).map σ) (evalGtIdentity D y b)) ∧
  ∀ a ∈ K, a ≠ 0 → ∃ g, D.subsemiringDep D g ∧ valuationStrictBound D g y = y ∧ g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod
def SubringPullCondition : Prop := ∀ (D : Dt), ∀ y ∈ D.X, (∀ i j, IsAlgebraic ℚ (D.natDegreeNeEval_2 y i j)) → ∃ (N₀ : ℕ) (Δ : Finset (D.subMembership 3)), 0 < N₀ ∧
  ∀ (O : ValuationSubring ℂ) (w : FlipCondition D.n ℤ), O.valuation (N₀ : ℂ) = 1 → O.valuation (w.det : ℂ) = 1 →
    (∀ a i j, O.valuation ((w * ad D.L ℤ a - ad D.L ℤ (w *ᵥ a) * w) i j : ℂ) < 1) →
    (∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0) → ∀ i, O.valuation ((w *ᵥ a - a) i : ℂ) < 1) →
    (∀ δ ∈ Δ, ∀ (σ : ℂ ≃+* ℂ) i j, O.valuation (((1 - (D.natDegreeNeEval_2 (arithmeticAction δ.1 y)).map σ) * w.map (Int.cast : ℤ → ℂ) *
      (D.natDegreeNeEval_2 (arithmeticAction δ.1 y)).map σ : FlipCondition D.n ℂ) i j) < 1) → ∀ i j, O.valuation ((w - 1) i j : ℂ) < 1
def SubmoduleSizeNumberFieldCondition : Prop := Lie.PtsBijOnCondition → Lie.TailGtPolynomialCondition → N.EqvSymCondition → N.SubfieldCountableCondition → BaseConditionMvPolynomialCondition → SubringPullCondition
def CompleteSpaceCondition : Prop := MonodromyFramework.BasisDifferentiableCondition → MonodromyFramework.CharZeroCardCondition → MonodromyFramework.SubringMatrixCondition → F.MvPolynomialAlgebraicNumbers → YUCondition → IsDomainFiniteTypeCondition → IsAlgebraicCondition_9 → PtsTailGtCondition
def CanonicalHeightsSubringCondition_5 : Prop := F.CanonicalHeightsImpl → F.LieClosureCondition → F.MvPolynomialAlgebraicNumbers → MonodromyFramework.BasisDifferentiableCondition → MonodromyFramework.CharZeroCardCondition → MonodromyFramework.SubringMatrixCondition → AutomorphicForms.SubalgebraCastGtCondition → AutomorphicForms.BasisAevalIdentityCondition → LieValuationPrimesCondition_2 → YUCondition → PtsTailGtCondition → PolynomialMonicCondition_5 → TorsionPointsIsOfFinAddOrder → SubringPullCondition → BasisIntermediateFieldCondition →
  N.CardCondition_2 → N.SubringExtCastGtCondition → ∀ S, SubmoduleSubringCondition S

def ValuationSubringVolumeCondition : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, HsImpl T (x i) Y (2 ^ Y)) →
  Module.finrank (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x)) ≤ Y → (∀ φ : subringInProof_12 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ 𝔪 : Ideal (subringInProof_15 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : subringInProof_15 T) ∈ 𝔪
def CharZeroIsAlgClosedCondition_17 : Prop := ∀ (σ L F : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] [Field F] (T : σ → L)
  (E : IntermediateField (submoduleMatrix_5 T) L) (φ ψ : subringInProof_15 T →+* F), IsTranscendenceBasis ℚ T → (∀ a : subringInProof_15 T, (a : L) ∈ E → φ a = ψ a) →
    ∃ ρ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a ∈ E, ρ a = a) ∧ ∀ a ∈ subringInProof_15 T, val φ (ρ a) = val ψ a
def ValuationSubringIdealCondition {σ L : Type} [Field L] [CharZero L] (T : σ → L) (V : ValuationSubring L) (a : L) : Prop :=
  ∀ O, intermediateFieldInProof (mvPolynomialInProof_8 T) V O → a ∈ O ∧ ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, subalgebraInProof (mvPolynomialInProof_8 T) O g → g a = a
def ForAllDataValuationSubringCondition : Prop := PureShimura.N.ForAllDataInProof fun σ L _ _ _ T => ∀ (V : ValuationSubring L) (g : L ≃ₐ[submoduleMatrix_5 T] L) η (Q : Polynomial (MvPolynomial σ ℤ))
  (ν : σ →₀ ℕ), (∀ i, T i ∈ V) → subalgebraInProof (mvPolynomialInProof_8 T) V g → ValuationSubringIdealCondition T V η → Q.eval₂ (mvPolynomialInProof_8 T) (g η - η) = 0 → ν.degree = (Q.coeff 0).totalDegree →
    V.valuation (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : L) < 1
def ForAllDataValuationSubringCondition_5 : Prop := PureShimura.N.ForAllDataInProof fun _ L _ _ _ T => ∀ i₀ (V : ValuationSubring L) (φ : L) (A : ℕ), (∀ i, T i ∈ V) → φ ≠ 0 →
  V.valuation (A.factorial : L) = 1 → ValuationSubringIdealCondition T V φ → (∀ O, intermediateFieldInProof (mvPolynomialInProof_8 T) V O → T i₀ ^ A / φ ∈ O) →
    ∃ a ≤ A, ∀ O, intermediateFieldInProof (mvPolynomialInProof_8 T) V O → O.valuation φ = O.valuation (T i₀) ^ a
def DepCondition {n : ℕ} {K : Type} [Field K] [CharZero K] (Ψ : Finset K) (N e : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ Ψ) ∧ (∀ ψ ∈ Ψ, N * ψ ∈ subringInProof_15 t) ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (j : K →+* L),
    (∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → (∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ) ∧ ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∨
      ∃ ψ ∈ Ψ, ∃ ψ' ∈ Ψ, ∃ b ∈ subringInProof_15 t, (ι (j ψ) - j ψ) * j b = N * j ψ')) ∧
    ∀ (σ : Type) [Fintype σ] (T : σ → L) (i₀ : σ) (f : Fin n ↪ σ) (W : ValuationSubring ℂ) (q : subringInProof_15 T →+* ℂ)
      (V : ValuationSubring L) (A E : ℕ), IsTranscendenceBasis ℚ T → 0 < E →
      (∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i)) → 
      (∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) →
      val q (T i₀) ≠ 0 → W.valuation (val q (T i₀)) < 1 → W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1 →
      (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) →
      ∀ O, intermediateFieldInProof (mvPolynomialInProof_8 T) V O → ∀ ψ ∈ Ψ, O.valuation (j ψ) = O.valuation (T i₀) ^ (e * E * a ψ)
def CharZeroIsAlgClosedCondition_32 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K),
  AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ subringInProof_15 x) → ∃ (Ψ : Finset K) (N e : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ subringInProof_15 x) ∧ ∀ a, ∃ t : Fin n → K, DepCondition Ψ N e a t
def NumberFieldValuationSubringCondition_8 : Prop := N.ValueGroupValuationSubringCondition → ForAllDataValuationSubringCondition_5 → SiegelModularVarieties.IntegralClosureBounds.MvPolynomialTotalDegreeCondition_17 → CharZeroIsAlgClosedCondition_32
def ForAllDataIsLocalRingCondition : Prop := ∀ (k : snocLast) [NumberField k] (O : ValuationSubring ℂ) (z π t : ℂ) (l E j : ℕ), l.Prime → 0 < E → z ∈ k → π ∈ k →
  π ≠ 0 → O.valuation π < 1 → (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ j →
  ¬ l ∣ j → O.valuation (E : ℂ) = 1 → t ^ E = z → ∃ σ, SiegelModularVarieties.GaloisOrbitLemmas.IsAlgebraicValuationCondition O σ ∧ (∀ x ∈ k, σ x = x) ∧
    ∀ (ε : ℂ) (i : ℕ), ε ^ E = 1 → ε ^ l ^ i = 1 → ∃ r : ℕ, ε = (σ t / t) ^ r
def CardAlgebraicIndependentCondition : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (h : Ideal R → R), (∀ P : Ideal R, P.IsPrime → h P ∉ P) →
  ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ ∀ Q : Ideal R, Q.IsPrime → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q
def SubmonoidEndCondition (P : ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData), ℂ → Prop) : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) ζ, IsIntegralSubgroupCondition C ζ → P D C ζ
def subalgebraMvPolynomial {F : Type} [CommRing F] (u : Fin (C.r 3) → F) : Prop := ∃ T ∈ C.𝒯 3, ∏ c ∈ T, u c ≠ 0
def SubringMvPolynomialCondition_3 : Prop := SubmonoidEndCondition fun D C ζ => ∀ c₀, ∃ 𝓔 : Finset (MvPolynomial (Option (Fin (C.r 3))) ℤ), ∀ u, subalgebraMvPolynomial C u →
  ((∀ f ∈ 𝓔, aeval (fun o : Option _ => o.elim ζ u) f = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ totalDegreeEqAeval (C.θ 3) c₀ x = u)
def MvPolynomialAevalCondition_10 : Prop := SubmonoidEndCondition fun D C ζ => ∀ m l Y (Λ : Ls C ζ m l Y) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, ∀ U', C.θ 3 x c₀ ≠ 0 → C.θ 3 x' c₀ ≠ 0 →
  (∀ f : MvPolynomial (Option (Fin (C.r 3)) ⊕ Fin m × Fin Λ.k) ℤ,
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ x)) (Λ.U c₀ x)) f = 0 →
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ x')) U') f = 0) → ∃ g, U' = Λ.mapDomainEqDegree g (Λ.U c₀ x')
def RangeGenCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ m, ∃ c : ℕ, ∀ l Y (Λ : Ls C ζ m l Y), 2 ≤ Y → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ x ∈ D.X, ∀ c₀ (O : ValuationSubring ℂ), C.θ 3 x c₀ ≠ 0 → O.valuation (N : ℂ) = 1 → (∀ c, totalDegreeEqAeval (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def ValuationCondition_20 : Prop := SubringMvPolynomialCondition_3 → MvPolynomialAevalCondition_10 → ValuationSubringVolumeCondition → RangeGenCondition
end PureShimura.H
