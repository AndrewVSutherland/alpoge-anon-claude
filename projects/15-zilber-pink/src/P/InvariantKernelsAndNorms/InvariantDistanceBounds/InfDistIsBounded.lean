import P.InvariantKernelsAndNorms.FundamentalDomains.CanonicalHeightsBaseCondition
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open Metric Filter Topology

def cardIdentity_2 {n : ℕ} (v : MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n ℝ := isAdicCompleteIdeal (zeroLocusGt v)
def ContainsSpecialLinearCardCondition_4 : Prop := ∀ n, ∃ c : ℕ, ∀ (B : ℕ) (R : Set (MatrixMvPolynomialCondition n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → MatrixMvPolynomialCondition n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : MatrixMvPolynomialCondition n ℝ, (∀ r ∈ R, cardIdentity_2 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => cardIdentity_2 (v j))) ∧ ∀ K : FlipCondition n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : MatrixMvPolynomialCondition n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
def CharZeroFamCondition_2 : Prop := MatrixCondition_15 fun c D => ∀ x ∈ D.X, ∀ v, c * derivLogDeriv D x v ≤ 1 → ∃ x' ∈ D.X, derivLogDeriv D x x' ≤ c * derivLogDeriv D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
def InfDistCondition_5 : Prop := PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → ContainsSpecialLinearCardCondition_4 → CharZeroFamCondition_2 → SubsemiringDepAevalIffCondition_2
def InfDistCondition : Prop := PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → BinaryPolynomialTopCondition

def InfDistCondition_3 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
def Wf {n : ℕ} (P : memPts n) (a : Fin n → ℤ) (b : ℤ) : CoeffConstantZeroCondition n := Submodule.span ℚ ((fun i => zeroLocusGt (P.1ᵀ i)) '' {i | b ≤ a i})
structure subringMvPolynomial (D : Dt) (T C : ℕ) (y y₁ h : MatrixMvPolynomialCondition D.n ℝ) : Prop where
  pt : 2 ≤ T ∧ SecNilIsNilpotentSecData D T y₁ ∧ h ∈ D.pp y₁ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁
  linearMapIff : ∃ (P : memPts D.n) (a : Fin D.n → ℤ) (ψ : ℤ → ℝ), N.filterPadicAlgCl D (Wf P a) ∧ (∀ i, instValuationSubringMax D y₁ (cardIdentity_2 (P.1ᵀ i)) ≤ T ∧
    ad D.L ℝ h *ᵥ cardIdentity_2 (P.1ᵀ i) - ψ (a i) • cardIdentity_2 (P.1ᵀ i) ∈ submoduleInProof_2 (Wf P a (a i + 1))) ∧ ψ 0 = 0 ∧
    ∀ b ∈ insert 0 (Set.range a), ∀ c ∈ insert 0 (Set.range a), c < b → C * Real.log T ≤ ψ b - ψ c
def CardMatrixConditionCondition : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, ValuationSubringIsTranscendenc fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, subringMvPolynomial D T C y y₁ h
def MatrixConditionMatrixCondition_3 : Prop := PrimrecPrimrecRelCondition_2 → InfDistCondition_3 → CardMatrixConditionCondition
def MatrixConditionMatrixCondition_2 : Prop := MatrixCondition_15 fun c D => ∀ T C y y₁ h t, c ≤ C → subringMvPolynomial D T C y y₁ h → StarCastGtCondition D (matrixInProof_6 t) → DenMatrixCondition T t → aevalIff_2 t y = y → aevalIff_2 t h = h
def MatrixConditionLieCondition : Prop := MatrixCondition_15 fun c D => ∀ T C y y₁ h s τ κ, 0 < C → subringMvPolynomial D T C y y₁ h → Lie.subringInProof_4 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (MatrixMvPolynomialCondition D.n ℤ), (∀ v ∈ S, instValuationSubringMax D y₁ (cardIdentity_2 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (cardIdentity_2 '' S)) ∧
  (∃ b : D.IsCompactIndLinearIndependentYData, AutomorphicForms.MemTriSubalgebraGtAtTopData b y₁ (∑ j, κ j) ∧ ∀ j, instValuationSubringMax D y₁ (cardIdentity_2 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → StarCastGtCondition D (matrixInProof_6 t) → t * t = 1 → DenMatrixCondition T t →
    aevalIff_2 t y₁ = y₁ → aevalIff_2 t h = h → ∃ (a : D.IsCompactIndLinearIndependentYData) (j : Fin a.m), aevalIff_2 t (cardIdentity_2 (a.N j)) = cardIdentity_2 (a.N j) ∧ T ^ C * instValuationSubringMax D y (cardIdentity_2 (a.N j)) ≤ T ^ c
def FilterSubsemiringDepCondition : Prop := PrimrecPrimrecRelCondition_2 → ContainsSpecialLinearCardCondition_4 → MatrixConditionLieCondition
def FilterSubsemiringDepCondition_2 : Prop := CardMatrixConditionCondition → MatrixConditionMatrixCondition_2 → MatrixConditionLieCondition → filterInProof_6
def ValuationSubringMatrixCondition_3 : Prop := PrimrecPrimrecRelCondition_2 → PosDefCardCondition → CardMatrixConditionCondition → ValuationSubringContainsSpecial
def SubsemiringDepMatrixCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ B l y, D.subsemiringDep D l → DenMatrixCondition B l → y ∈ subgroupRingAut D (matrixInProof_6 l) → ∃ y₁ ∈ subgroupRingAut D (matrixInProof_6 l),
  SecNilIsNilpotentSecData D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, SecNilIsNilpotentSecData D Z y → derivLogDeriv D y₁ y ≤ (X + B + Z + 2) ^ c
def InfDistCondition_2 : Prop := PrimrecPrimrecRelCondition_2 → CardMatrixConditionCondition → MatrixConditionMatrixCondition_2 → SubsemiringDepMatrixCondition

def DifferentiableOnTendstoCondition : Prop := ∀ (F : ℂ → ℂ) (s p M : ℝ), 0 < s → 0 < p → DifferentiableOn ℂ F {z | -2 * s < z.im} →
  (∀ z, -2 * s < z.im → F (z + p) = F z) → (∀ z : ℂ, z.im = -s → ‖F z‖ ≤ M) → Tendsto F (comap im atTop) (𝓝 0) →
    ‖F 0‖ ≤ M * Real.exp (-(2 * Real.pi * s / p))
def ContainsSpecialLinearElimCard_2 : Prop := MatrixCondition_15 fun c D => ∀ (a : D.IsCompactIndLinearIndependentYData) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * instValuationSubringMax D y (cardIdentity_2 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.OpensDifferentiableAtToMulData f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.subringInProof_7 (a.subringExt (Pi.single j z)) y (β z) ∧ cardEqT D (β z) * ‖D.castGt (D.e2 (a.subringExt (Pi.single j z))) y‖ ^ 2 = p z.im * cardEqT D y
def InfDistCondition_6 : Prop := ModelClosedConditionCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → ContainsSpecialLinearElimCard_2
def InfDistCondition_4 : Prop := FlipClosedCondition → CardMatrixConditionCondition → MatrixConditionMatrixCondition_2 → MatrixConditionLieCondition → DifferentiableOnTendstoCondition → ContainsSpecialLinearElimCard_2 → MatrixLieCondition

def MatrixConditionSubringCondition : Prop := MatrixCondition_15 fun c D => ∀ T y y₁ h M, subringMvPolynomial D T c y y₁ h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.subringInProof_4 M c E ∧
  1 ≤ idealEqLog D c E y * √(matrixZMod D y y₁ ^ c) ∧ ∀ Z x, SecNilIsNilpotentSecData D Z x → idealEqLog D c E x ≤ (T + Z) ^ c ^ 2
def SubmoduleLieCondition_2 : Prop := ∀ (D : Dt) y h s τ κ (m : ℕ) (W : Submodule ℝ ((Fin m → Fin D.n) → ℝ)) (χ : ℝ), y ∈ D.X →
  Lie.subringInProof_4 D.L y h (s := s) τ κ → (∀ w ∈ W, AutomorphicForms.G.matrixInProof_258 (Fin m) (ad D.L ℝ h) *ᵥ w = χ • w ∧ ∀ (ν : ℝ) x, 0 ≤ ν →
    ad D.L ℝ (∑ j, κ j) *ᵥ x = ν • x → AutomorphicForms.G.matrixInProof_258 (Fin m) (ad D.L ℝ x) *ᵥ w ∈ W) → ∃ V ≥ W,
    (∀ γ ∈ D.subMembership 3, ∀ v ∈ V, AutomorphicForms.G.matrixZMod (Fin m) (matrixInProof_6 (isAlgebraicIff γ)) *ᵥ v ∈ V) ∧ ∀ v ∈ V, v ⬝ᵥ AutomorphicForms.G.matrixZMod (Fin m) (D.summableGtExp y) *ᵥ v ≤
      Real.exp (2 * χ) * (v ⬝ᵥ AutomorphicForms.G.matrixZMod (Fin m) (D.summableGtExp (NormedSpace.exp (ad D.L ℝ h) *ᵥ y)) *ᵥ v)
def SubringMatrixZModCondition : Prop := IsHomogeneousAevalCondition → ElimInrGroundCondition → SubmoduleLieCondition_2
def SubringMatrixZModCondition_2 : Prop := ModelClosedConditionCondition → PrimrecPrimrecRelCondition_2 → PosDefCardCondition → ContainsSpecialLinearCardCondition_4 → MatrixConditionLieCondition → SubmoduleLieCondition_2 → MatrixConditionSubringCondition
def FinrankAddSubgroupCondition : Prop := ∀ (D : Dt) (T M k : ℕ) f, 0 < M → D.subringInProof_4 M k f → ∃ C : ℝ, ∀ y y₁ h, subringMvPolynomial D T 1 y y₁ h →
  idealEqLog D k f y * √(matrixZMod D y y₁ ^ k) ≤ C
def DetCardCondition : Prop := ∀ (r : ℕ) (G : Type) [Fintype G] (A : G → FlipCondition r ℂ), (∀ g, (A g).det ≠ 0) → ∃ (s : Finset (MatrixMvPolynomialCondition r ℂ)) (C : ℝ),
  ∀ x : MatrixMvPolynomialCondition r ℂ, ‖x‖ ^ Fintype.card G ≤ C * ∑ b ∈ s, ‖∏ g, b ⬝ᵥ A g *ᵥ x‖
def InfDistCondition_7 : Prop := PrimrecPrimrecRelCondition_2 → CardMatrixConditionCondition → MatrixConditionSubringCondition → FinrankAddSubgroupCondition → DetCardCondition → SubmoduleSubmoduleSubringCondition

def submoduleCompletion {e : ℕ} (Ω : Set (Fin e → ℂ)) (a : ℕ) (f : (Fin e → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C
def IsOpenConvexCondition_3 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a f, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → 0 ∈ Ω → 0 < a → submoduleCompletion Ω a f →
  ∃ g : Fin e → _, (∀ j, submoduleCompletion Ω a (g j)) ∧ ∀ z ∈ Ω, f z = f 0 + ∑ j, z j * g j z
def IsOpenConvexCondition_4 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a m μ (l : Fin m → (Fin e → ℂ) → ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  0 ∈ Ω → 0 < a → (∀ i, submoduleCompletion Ω a (l i)) → (∀ j, ∃ b : Fin m → (Fin e → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z) → ∃ G, submoduleCompletion Ω (m * a) G ∧ G 0 ≠ 0 ∧ ∀ z ∈ Ω, z ≠ 0 → (∀ i, l i z = 0) → G z = 0
def MatrixConditionSubringCondition_4 : Prop := IsOpenConvexCondition_3 → IsOpenConvexCondition_4
def ForAllDataMatrixCondition_2 : Prop := MatrixCondition_15 fun c D => (∀ M k f, 0 < M → D.subringInProof_4 M k f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (c * k)) ∧
  ∀ β, BsImpl D β → ∃ C : ℝ, ∀ y ∈ D.X, ∀ z : Fin (existsFderivContDiff D) → ℂ, D.co D.y₀ y = ∑ i, z i • β i → 0 < existsFderivContDiff D →
    let d := infDist z {w | ∑ i, w i • β i ∉ D.co D.y₀ '' D.X}
    (1 + ‖y‖) * d ≤ C ∧ 1 ≤ C * (1 + ‖y‖) * d
def MatrixConditionSubringCondition_3 : Prop := MatrixCondition_15 fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.OpensDifferentiableAtToMulData h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.subringInProof_4 M k (mvPolynomialInProof_2.powerSeriesEqTeichmuller D (D.subMembership M) k h) ∧ Bd D k (mvPolynomialInProof_2.powerSeriesEqTeichmuller D (D.subMembership M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.subMembership M => pderivEqTotalDegree D v (AutomorphicForms.idealInProof D γ.1 k h) y) (pderivEqTotalDegree D v (mvPolynomialInProof_2.powerSeriesEqTeichmuller D (D.subMembership M) k h) y)
def MatrixConditionCondition_29 : Prop := ModelClosedConditionCondition → PrimrecPrimrecRelCondition_2 → matrixCondition_8 → MatrixConditionSubringCondition_3
def InfDistCondition_9 : Prop := SubringBaseCondition → IsOpenConvexCondition_4 → ForAllDataMatrixCondition_2 → MatrixConditionSubringCondition_3 → MvPolynomialSpanBoundCondition

def ContainsSpecialLinearSubMembership_2 : Prop := ∀ (D : Dt) (a : D.IsCompactIndLinearIndependentYData) (j : Fin a.m), IsStarProjectionCondition D → ContainsSpecialLinearImpl D → ∀ φ : FlipCondition D.n ℚ →ₗ[ℚ] ℚ, φ 1 < 0 → ∀ m : ℚ,
  ∃ γ ∈ D.subMembership 3, ∃ ε ∈ TrdegOverCondition_2 D, φ ε < m ∧ ∀ ω ∈ TrdegOverCondition_2 D, isAlgebraicIff γ *ᵥ ω *ᵥ zeroLocusGt (a.N j) = (ε * ω) *ᵥ zeroLocusGt (a.N j)
def SubalgebraContainsSpecialLinear_2 : Prop := ChevalleyGroups.MorGtSubringCondition → IsFieldAdjoinCondition → ContainsSpecialLinearSubMembership_2
def ContainsSpecialLinearMvPolynomial_8 : Prop := ∀ (D : Dt) (a : D.IsCompactIndLinearIndependentYData) (j : Fin a.m) k φ (m : ℕ), IsStarProjectionCondition D → ContainsSpecialLinearImpl D → D.OpensDifferentiableAtToMulData φ → mvPolynomialInProof_2.matrixInProof_18 D (D.subMembership 3) k φ →
  let c := fun (r : ℤ) x => ∫ t in (0 : ℝ)..1, SiegelModularVarieties.ex (-(r * t)) * φ (NormedSpace.exp (ad D.L ℝ ((6 * t) • cardIdentity_2 (a.N j))) *ᵥ x) /
    mvPolynomialInProof_22 D (NormedSpace.exp (ad D.L ℝ ((6 * t) • cardIdentity_2 (a.N j)))) x ^ k
  (∀ r < -(m : ℤ), ∀ x ∈ D.X, c r x = 0) → ∀ r < 0, ∀ x ∈ D.X, c r x = 0
def MatrixSubmoduleCondition_19 : Prop := FlipClosedCondition → IsFieldAdjoinCondition → ContainsSpecialLinearSubMembership_2 → ContainsSpecialLinearMvPolynomial_8
def MatrixSubmoduleCondition_18 : Prop := ContainsSpecialLinearMvPolynomial_8 → ContainsSpecialLinearCondition_2
def SubmoduleMatrixAlgebraicCondition_2 : Prop := ∀ D₀ D ι D' ι' N X N' X', IsStarProjectionCondition D₀ → IsStarProjectionCondition D → IsStarProjectionCondition D' → PrimeMatrixCondition D₀ D ι N X → PrimeMatrixCondition D₀ D' ι' N' X' → D.n = D'.n →
  ∃ g, idealMvPolynomial_8 D D' g ∧ g * matrixInProof_4 ι = matrixInProof_4 ι' ∧ ∀ ω ∈ TrdegOverCondition_2 D, ∃ ω' ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D'), g * matrixInProof_6 ω = ω' * g
def SubringLinearIndependentCondition_2 : Prop := ∀ D₀, IsStarProjectionCondition D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X k j (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
  (∀ i, D.subringInProof_4 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * existsFderivContDiff D + 1)
def ConeConditionSubringCondition : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → SubmoduleMatrixAlgebraicCondition_2 → SubsemiringDepMatrixCondition → MatrixLieCondition → PolynomialEvalCondition → ConeCondition → BinaryPolynomialTopCondition → SubringLinearIndependentCondition_2
def AtTopSubmonoidCondition : Prop := ∀ (D : Dt) M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.subringInProof_4 M w (z · i)) →
  (∀ k f, D.subringInProof_4 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → Dense {A : Matrix (Fin (existsFderivContDiff D + 1)) (Fin r) ℂ |
    AlgebraicIndependentIntermediate D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x}
def SubmoduleFieldSubringCondition : Prop := SubringBaseCondition → SubmoduleSubmoduleSubringCondition → AtTopSubmonoidCondition → MvPolynomialSpanBoundCondition → SubringLinearIndependentCondition_2 → E.submoduleField → LieCardCondition
def ClosureRangeCondition : Prop := ∀ (D : Dt) M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) β J, 0 < M → 3 ∣ M → (∀ i, D.subringInProof_4 M w (z · i)) → BsImpl D β →
  D.subringInProof_4 M (w * (existsFderivContDiff D + 1) + 1) (pderivDivisibility D β fun x => z x ∘ J) ∧ Bd D (w * (existsFderivContDiff D + 1) + 1) (pderivDivisibility D β fun x => z x ∘ J) ∧
    ∀ C : ℝ, 0 < w → (∀ k f, D.subringInProof_4 M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k) → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ fixedFieldMemIcc (D.subMembership M) K, C ≤ ‖z y‖ * √(cardEqT D y ^ w)
def InfDistCondition_8 : Prop := SubmoduleSubmoduleSubringCondition → AtTopSubmonoidCondition → MvPolynomialSpanBoundCondition → ContainsSpecialLinearCondition_2 → LieCardCondition → ClosureRangeCondition → IsAlgClosedAlgCondition

end PureShimura.InvariantKernel
