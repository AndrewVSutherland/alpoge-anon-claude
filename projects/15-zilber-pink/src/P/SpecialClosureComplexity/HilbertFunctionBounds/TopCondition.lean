import P.PureShimuraVarieties.LieLattices.ExtMulVecLin
import P.SpecialClosureComplexity.HilbertFunctionBounds.JIsTotallyReal

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Complex MvPolynomial
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition RankMatrixCondition PowLePowRightOneLeTwoCondition CardCondition)
open InvariantKernel (PlaceValuationIdentityCondition matrixInProof_8)
open E (snocLast CoreConditionGeneralPosition IntermediateFieldMatrixSubmoduleData IsAlgClosedCondition_2)
open AdelicGaloisAction (SubmoduleSpanCondition)
variable (S : EvenAevalIdentityValuationData)
def finiteDimensionalAdjoin (D : Dt) (Γ : Subgroup (memPts D.n)) (k : ℕ) : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ) := {f | ArithmeticActionCastGtCondition D Γ k f}
def endInProof_3 (D : Dt) (Γ : Subgroup (memPts D.n)) (U : CoeffConstantZeroCondition D.n) (x : MatrixMvPolynomialCondition D.n ℝ) (d : ℕ) : Prop := matrixInProof_16 (finiteDimensionalAdjoin D Γ) (D.submoduleSubmodule U x) (D.minpolyIdentity U x) d
def linearMapKer {n : ℕ} {ι : Type} (δ : ι → FlipCondition n ℚ) : CoeffConstantZeroCondition n := ⨅ j, LinearMap.ker (δ j - 1).mulVecLin

def SubmoduleCompletionBaseCondition : Prop := ∀ D : Dt, (∀ Γ, submoduleCompletion (finiteDimensionalAdjoin D Γ)) ∧ (∀ M (κ : Type) [Fintype κ] θ 𝒯, D.Base M (κ := κ) θ 𝒯 →
    ∃ k₀, SubmoduleCompletionMinpolyIdentity D.X θ 𝒯 (finiteDimensionalAdjoin D (D.subMembership M)) k₀) ∧ ∀ α Γ Γ' k f, D.subsemiringDep D α → Γ ≤ D.subMembership 1 → Γ' ≤ D.subMembership 1 →
    (∀ γ ∈ Γ', ∃ γ' ∈ Γ, isAlgebraicIff γ'.1 * α = α * isAlgebraicIff γ.1) → f ∈ finiteDimensionalAdjoin D Γ k → (fun x => f (aevalIff_2 α x) / D.castGt (matrixInProof_8 α) x ^ k) ∈ finiteDimensionalAdjoin D Γ' k
def FinrankAddSubgroupCondition : Prop := ∀ (D : Dt) Γ Γ' M B Z y₀ (s : Finset (memPts D.n)), MatrixZModCondition D Γ M → MatrixZModCondition D Γ' M → Γ ≤ Γ' → B ⊆ D.X → MvPolynomialIsHomogeneousCondition_14 (finiteDimensionalAdjoin D (D.subMembership M)) B →
  y₀ ∈ B → AdelicGaloisAction.submoduleResidueField D M Z → fixedFieldMemIcc Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ arithmeticAction a y₀ ∉ Z) → y₀ ∉ Z →
  (∀ γ ∈ Γ', arithmeticAction γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, heightLeFinrank_4 (finiteDimensionalAdjoin D Γ' (k + C)) B m → heightLeFinrank_4 (finiteDimensionalAdjoin D Γ k) B (s.card * m)
def BallAlgebraicIndependentCondition : Prop := ∀ (D : Dt) M w r (z : _ → Fin r → ℂ) Δ U x, RankMatrixCondition D M w z Δ → D.SubSubmoduleCondition U x →
  ∃ I : Fin (D.minpolyIdentity U x + 1) → Fin r, MvPolynomialIsHomogeneousCondition_19 (D.submoduleSubmodule U x) fun y => z y ∘ I
def MemPtsSubMembershipCondition_2 : Prop := ∀ (D : Dt) w r (z : _ → Fin r → ℂ) Δ Γ M U x d (s : Finset (memPts D.n)), RankMatrixCondition D 3 w z Δ → MatrixZModCondition D Γ M → D.SubSubmoduleCondition U x →
  endInProof_3 D (D.subMembership 3) U x d → (∀ γ ∈ D.subMembership 3, arithmeticAction γ '' D.submoduleSubmodule U x = D.submoduleSubmodule U x → ∃ a ∈ s, γ * a⁻¹ ∈ Γ) →
  endInProof_3 D Γ U x ((Δ + D.n) ^ (2 * D.n) * s.card * d)
def MatrixDepGtCondition : Prop := ∀ n s, ∃ c : ℕ, ∀ (D : Dt) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → FlipCondition D.n ℚ),
  D.n ≤ n → RankMatrixCondition D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ MvPolynomialIsHomogeneousCondition_2 N (δ i j) ∧ aevalIff_2 (δ i j) (x i) = x i) →
  (Function.Injective fun i => fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule (linearMapKer (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.IntegralIdentityLogCondition (linearMapKer (δ i)) (x i) ∧ endInProof_3 D (D.subMembership M) (linearMapKer (δ i)) (x i) (d i)
def BaseVarSubMembershipCondition : Prop := ∀ (D : Dt) w r (z : _ → Fin r → ℂ) Δ M V y y₁ d, RankMatrixCondition D 3 w z Δ → 0 < M → 3 ∣ M → D.SubSubmoduleCondition V y →
  y₁ ∈ D.submoduleSubmodule (D.cenImpl V) y → endInProof_3 D (D.subMembership M) V y₁ d → endInProof_3 D (D.subMembership M) V y ((Δ + D.n) ^ (4 * D.n) * d)
def PolynomialMonicCondition_11 : Prop := ∀ n, ∃ c : ℕ, ∀ (f : Polynomial ℤ) (B : ℕ), f.Monic → f.natDegree ≤ n → (∀ a ∈ f.rootSet ℂ, ‖a‖ ≤ B) →
  ∃ (P : MvPolynomial (Fin 2) ℤ) (q : Polynomial ℤ) (m z₀ : ℕ), P.totalDegree ≤ c ∧ q.natDegree ≤ c ∧
    (∀ μ, |P.coeff μ| ≤ (B + 2) ^ c) ∧ (∀ i, |q.coeff i| ≤ (B + 2) ^ c) ∧ 0 < m ∧ m + z₀ ≤ (B + 2) ^ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0 ∧
    Set.InjOn (fun a => aeval ![(z₀ : ℂ), a] P) (f.rootSet ℂ) ∧ ∀ a ∈ f.rootSet ℂ,
      HasDerivAt (fun z : ℂ => aeval ![z, a] P / Polynomial.aeval z q) (m * a) 0 ∧ ∀ z : ℂ,
        (a = 0 ∨ z = 0 → aeval ![z, a] P = Polynomial.aeval z q) ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
          aeval ![z, a + b] P * Polynomial.aeval z q = aeval ![z, a] P * aeval ![z, b] P
structure AlgebraMapCondition_12 (D : Dt) (a : MatrixMvPolynomialCondition D.n ℤ) (Y : ℕ) (G : FlipCondition D.n (Polynomial ℤ)) (q : Polynomial ℤ) (m : ℕ) : Prop where
  sz : 0 < m ∧ q.eval 0 ≠ 0 ∧ ∀ p ∈ insert q (Set.range fun i : _ × _ => G i.1 i.2), p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y
  supportMemIdeal : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (m * q.coeff 0) • ad D.L ℤ a
  aut : ∀ z : ℚ, Polynomial.aeval z q ≠ 0 → let α := (Polynomial.aeval z q)⁻¹ • G.map (Polynomial.aeval z)
    D.subsemiringDep D α ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)} ∧ ∀ b, ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0 → α *ᵥ b = b
def topInProof_5 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), AdelicGaloisAction.HdImpl D x (zeroLocusGt a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, AlgebraMapCondition_12 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ MvPolynomialIsHomogeneousCondition_2 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0)
def ContainsSpecialLinearSubmodule_2 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ V y (B κ : ℕ) (P : MvPolynomial (Fin D.n) ℚ), D.SubSubmoduleCondition V y → SubmoduleSpanCondition V B → P.totalDegree ≤ κ →
  (∃ a ∈ V, eval a P ≠ 0) → ∃ t : MatrixMvPolynomialCondition D.n ℤ, ∃ x ∈ D.submoduleSubmodule V y, IntermediateFieldMatrixSubmoduleData D V t x ∧ eval (zeroLocusGt t) P ≠ 0 ∧ ∀ i, |t i| ≤ (B + κ + 2) ^ c
def ContainsSpecialLinearAlgCondition : Prop := ∀ D, PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U B → CoreConditionGeneralPosition D U → 0 < M → 3 ∣ M →
  endInProof_3 D (D.subMembership M) (D.cenImpl U) y ((B + M + 2) ^ c)
def subalgebraInProof_28 : Prop := ∀ D, PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.IntegralIdentityLogCondition U y → D.MatrixSubmoduleCondition U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → endInProof_3 D (D.subMembership M) U y ((B + M + 2) ^ c)
def CardConditionLogCondition : Prop := ∀ D, PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ y ∈ D.X, ∀ (η : ℝ) α (N : ℕ), 0 ≤ η → CardCondition η ((S.C D).θ 3 y) → D.Hom D α → MvPolynomialIsHomogeneousCondition_2 N α →
  CardCondition ((η + Real.log N + 2) ^ c) ((S.C D).θ 3 (aevalIff_2 α y))
def ExistsSingleSubringCondition_2 : Prop := ∀ (D : Dt) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.KillingFormToSubmoduleCondition P c₀ y → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  ‖y‖ ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ Real.exp (-(Module.finrank ℚ k + η + 2) ^ c) ≤ ‖(S.C D).θ 3 y‖
def SubsemiringDepFderivCondition : Prop := ∀ (D : Dt) (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.KillingFormToSubmoduleCondition P c₀ y → (S.C D).subalgebraInProof k y →
  (S.C D).DerivationMvPolynomialCondition k y η → let ρ := Real.exp (-(Module.finrank ℚ k + η + 2) ^ c)
  ∃ i₀, let F := fun v => SiegelModularVarieties.F.totalDegreeEqAeval ((S.C D).θ 3) i₀ (ch.pt v)
    Metric.ball (ch.cd y) ρ ⊆ ch.Ω ∧ DifferentiableOn ℂ F (Metric.ball (ch.cd y) ρ) ∧ (∀ v ∈ Metric.ball (ch.cd y) ρ,
      (S.C D).θ 3 (ch.pt v) i₀ ≠ 0 ∧ ρ * ‖F v‖ ≤ 1) ∧ ∀ v, ρ * ‖v‖ ≤ ‖fderiv ℂ F (ch.cd y) v‖
def SubringRelativeInequalityAtCondition : Prop := ∀ (D : Dt) (ch : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D), ∃ c : ℕ, ∀ V y (B : ℕ), D.SubSubmoduleCondition V y → SubmoduleSpanCondition V B → ‖y‖ ≤ B →
  let ρ := Real.exp (-(B + 2) ^ c)
  ∃ (T : Matrix (Fin ch.N) (Fin (D.minpolyIdentity V y)) ℂ), (∀ v, ρ * ‖v‖ ≤ ‖T *ᵥ v‖ ∧ ρ * ‖T *ᵥ v‖ ≤ ‖v‖) ∧
    ∀ (ν : Fin (D.minpolyIdentity V y) → ℤ) (Q : ℕ), ‖ν‖ < ρ * Q → ∃ α N, D.Hom D α ∧ MvPolynomialIsHomogeneousCondition_2 N α ∧ Real.log N ≤ (B + Real.log Q + 2) ^ c ∧
      aevalIff_2 α y ∈ D.submoduleSubmodule V y ∧ ρ * ‖ch.cd (aevalIff_2 α y) - ch.cd y - T *ᵥ fun i => (ν i : ℂ) / Q‖ ≤ (‖ν‖ / Q) ^ 2
def IsCompactNNRealCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k η V (B : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → D.SubSubmoduleCondition V y → D.MatrixSubmoduleCondition V B →
  ∃ I : Fin (D.minpolyIdentity V y + 1) → _, ∀ j (Φ : MvPolynomial _ ℂ), Φ.IsHomogeneous j → (∀ α N, D.Hom D α → MvPolynomialIsHomogeneousCondition_2 N α →
    Real.log N ≤ (Module.finrank ℚ k + η + B + j + 2) ^ c → aevalIff_2 α y ∈ D.submoduleSubmodule V y → eval ((S.C D).θ 3 (aevalIff_2 α y) ∘ I) Φ = 0) → Φ = 0
def PlaceGenusCondition : Prop := ∀ D, PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.minpolyIdentity V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  D.SubSubmoduleCondition V y → D.MatrixSubmoduleCondition V B' → D.Hom D δ → MvPolynomialIsHomogeneousCondition_2 N δ → endInProof_3 D (D.subMembership (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, PowLePowRightOneLeTwoCondition X (P.coeff μ)) ∧ ∀ x ∈ D.submoduleSubmodule V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (aevalIff_2 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (SiegelModularVarieties.F.totalDegreeEqAeval ((S.C D).θ 3) i₀ x)
      (SiegelModularVarieties.F.totalDegreeEqAeval ((S.C D).θ 3) i₁ (aevalIff_2 δ x))) (q i)) P = 0
def CoprimeSubalgebraConditionCondition : Prop := BaseCondition fun D _ _ _ θ => ∀ V x δ i₀, D.SubSubmoduleCondition V x → D.subsemiringDep D δ → aevalIff_2 δ x = x → V.map δ.mulVecLin = V →
  (∀ a ∈ V, δ *ᵥ a = a → AdelicGaloisAction.HdImpl D x a) → θ x i₀ ≠ 0 → ∃ I : Fin (D.minpolyIdentity V x) → _, nhds 0 ≤ (nhdsWithin x (D.submoduleSubmodule V x)).map
    fun y i => SiegelModularVarieties.F.totalDegreeEqAeval θ i₀ y (I i) - SiegelModularVarieties.F.totalDegreeEqAeval θ i₀ (aevalIff_2 δ y) (I i)
def SubringSubgroupCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k U t x (B : ℕ), (S.C D).subalgebraInProof k y → D.valuationPrimes U y → D.MatrixSubmoduleCondition U B → x ∈ D.submoduleSubmodule (D.cenImpl U) y →
  IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x → |t ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ t| ≤ B → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ (Module.finrank ℚ k + B + 2) ^ c ∧
    (S.C D).subalgebraInProof k' x ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u → (S.C D).SrcTgtCoreConditionToRData σ x x u' →
      ∀ N : ℕ, 0 < N → ∀ a, zeroLocusGt a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i
def TopSubalgebraCondition_2 : Prop := InvariantKernel.EtaleCoordinatesCondition S → ContainsSpecialLinearSubmodule_2 → topInProof_5 → MatrixDepGtCondition → BaseVarSubMembershipCondition → ContainsSpecialLinearAlgCondition
def SubalgebraSpanConditionCondition : Prop := InvariantKernel.EtaleCoordinatesCondition S → InvariantKernel.ForAllDataIdealCondition → IsAlgClosedCondition_2 → ContainsSpecialLinearSubmodule_2 → SubmoduleCompletionBaseCondition → CutOutInWeightRowCondition → subalgebraInProof_28
def SpanConditionTopCondition : Prop := InvariantKernel.EtaleCoordinatesCondition S → InvariantKernel.SpanCondition → CardConditionLogCondition S
def CanonicalHeightsSubringCondition_3 : Prop := IsCompactNNRealCondition S → SubmoduleCompletionMatrixCondition → CardConditionLogCondition S → W.RangeFinrankCondition → SubmoduleCompletionBaseCondition → PlaceGenusCondition S
def TopCondition_3 : Prop := ContainsSpecialLinearAlgCondition → topInProof_5 → PlaceGenusCondition S → CoprimeSubalgebraConditionCondition → SubringSubCondition_3 → IntermediateFieldFiniteDimensional_8 → SubringSubgroupCondition S → SubalgebraValuationPrimesCondition S
end PureShimura.SpecialClosureComplexity
