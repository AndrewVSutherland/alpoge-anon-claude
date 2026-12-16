import P.SiegelModularVarieties.BoundedRealizations.Hscalar
import P.PureShimuraVarieties.LieLattices.AtTopIsCompact
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra
import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear
set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework
open Matrix Complex Filter Topology Metric SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
open PureShimura.AutomorphicForms (adjoinEqA)

structure MatrixSubmodulePosIsConnectedData (g : MatrixMvPolynomialMatrixZeroLocus) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : submoduleAddSubmonoid g →* Matrix p p ℤ
  K : submoduleInProof_9 g → Matrix p p ℝ
  H : submoduleInProof_9 g → Matrix p p ℝ
  analyticAtGtPolynomial : AnalyticOnNhdMatrixCondition ℝ K g.X ∧ AnalyticOnNhdMatrixCondition ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, matrixInProof_35 ℝ H v w = H v * matrixInProof_35 ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (cardIdentity_2 (ρ γ))ᵀ * H (submoduleInProof_13 γ v) * cardIdentity_2 (ρ γ) = H v
  matrixEqFinitePlace : ∀ β, AnalyticOnNhd ℂ β HsInProof → Set.MapsTo β HsInProof g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ HsInProof, ∀ i j,
    |H (β u) i j| ≤ C * zilberPinkHeightsIdentity u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * zilberPinkHeightsIdentity u ^ c
structure MatrixIsOpenConvexIsConnectedData (D : Dt) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → MatrixMvPolynomialCondition D.n ℝ
  cd : MatrixMvPolynomialCondition D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  analyticAtGtPolynomial : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  differentiableAtGtTop : ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (arithmeticAction γ (pt v))) Ω
def ArithmeticActionMvPolynomial {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) (M : ℕ) (a : D.subMembership M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.subMembership M →* FlipCondition D.n ℤ)
    (TotalDegreeValuationSubringCondition matrixInProof_24 : FlipCondition D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (arithmeticAction γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, TotalDegreeValuationSubringCondition.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ matrixInProof_24.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def SubmoduleCharZeroCondition (P : ∀ (D : Dt) (M : ℕ) (g : MatrixMvPolynomialMatrixZeroLocus), (submoduleInProof_9 g → MatrixMvPolynomialCondition D.n ℝ) → (submoduleAddSubmonoid g → D.subMembership M) → (FlipCondition D.n ℂ → matrixSymplecticGroup g ℂ) → Prop) : Prop :=
  ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D) (M : ℕ) a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂, ArithmeticActionMvPolynomial c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 →
    P D M ⟨Fin c.N, Fin D.n, D.subMembership M, c.Ω, a, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, D.natDegreeNeEval_2 D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure ProjectiveVarietiesCondition (D : Dt) (B : Set (MatrixMvPolynomialCondition D.n ℝ)) (Γ : Set (memPts D.n)) (U : CoeffConstantZeroCondition D.n) : Prop where
  valuationPrimesMulVecLin : ∀ y ∈ B, D.valuationPrimes U y ∧ B ⊆ D.submoduleSubmodule U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → memPts D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : FlipCondition D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def BasisDifferentiableCondition : Prop := ∀ D : Dt, ∃ c : MatrixIsOpenConvexIsConnectedData D, ∀ M, ∃ a ρ TotalDegreeValuationSubringCondition matrixInProof_24, ArithmeticActionMvPolynomial c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ matrixInProof_24 * TotalDegreeValuationSubringCondition = 1 ∧ D.natDegreeNeEval_2 D.y₀ * D.natDegreeNeEval_2 D.y₀ = D.natDegreeNeEval_2 D.y₀
def ThmCondition : Prop := U1Impl → Lie.PtsBijOnCondition → Lie.TailGtPolynomialCondition → BasisDifferentiableCondition
def hImageDisjoint : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e)) Γ,
  MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : MatrixSubmodulePosIsConnectedData g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def HImageDisjointSubfieldCondition : Prop := U1Impl → submoduleMatrix_9 → NormedAddCommGroupNormedSpace_3 → MvPolynomialSubgroupCondition_9 → MvPolynomialSubgroupCondition_6 → hImageDisjoint
def MvPolynomialIsConnectedCondition_2 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e)) Γ,
  MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : MatrixSubmodulePosIsConnectedData g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (submoduleAddSubmonoid g)) (c : submoduleAddSubmonoid g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (cardIdentity_2 (R.ρ γ) * b * cardIdentity_2 (R.ρ γ⁻¹) - b)
def HImageDisjointSubringCondition : Prop := U1Impl → U2Impl → hImageDisjoint → MvPolynomialIsConnectedCondition_2
def SubringSubmoduleConditionCondition : Prop := SubmoduleCharZeroCondition fun D _ g pt π _ => ∃ R : MatrixSubmodulePosIsConnectedData g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def SubringSubmoduleConditionCondition_2 : Prop := AutomorphicForms.MapsToAnalyticOnNhdCondition → SubringSubmoduleConditionCondition
def SubmoduleCondition_7 : Prop := SubmoduleCharZeroCondition fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) Γ, MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∃ U, ProjectiveVarietiesCondition D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def SubmoduleConditionSubgroupCondition : Prop := MvPolynomialSubgroupCondition_6 → MvPolynomialIsConnectedCondition_2 → SubringSubmoduleConditionCondition → SubmoduleCondition_7
def HImageDisjointAckConditionCondition : Prop := SubmoduleCharZeroCondition fun D _ g pt π ι => ∀ B (Γ : Subgroup (submoduleAddSubmonoid g)) U 𝔥 (E : Submodule ℂ (matrixSymplecticGroup g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  ProjectiveVarietiesCondition D B ((fun γ => (π γ).1) '' Γ) U → SubmoduleSubmonoidMatrixCondition_5 𝔥 → (∀ γ ∈ Γ, NotInPrimeSubalgebraCondition 𝔥 (castMatrixMatrix ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.minpolyIdentity U (pt v) ≤ Module.finrank ℂ E
def BallSubmoduleSubmoduleCondition : Prop := ∀ (D : Dt) U y t₀, D.MetricBallCondition y → t₀ ∈ ball (0 : ℂ) 1 → D.SubSubmoduleCondition U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.submoduleSubmodule U (y t₀)) →
  D.SubSubmoduleCondition U (y 0) ∧ D.minpolyIdentity U (y 0) = D.minpolyIdentity U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.submoduleSubmodule U (y 0)
def CharZeroCardCondition : Prop := ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.castGtDet) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.OpensDifferentiableAtToMulData f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def submoduleMatrix_65 : Prop := IsOpenDifferentiableOnCondition_2 → Lie.PtsBijOnCondition → AutomorphicForms.BasisAevalIdentityCondition → CharZeroCardCondition
def SubringMatrixCondition : Prop := ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D) (M k : ℕ) (f : Fin (c.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.subringInProof_4 M k (f i)) →
  D.subringInProof_4 M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def CanonicalHeightsSubringCondition_4 : Prop := N.EqvSymCondition → N.SubfieldCountableCondition → N.NumberFieldSubmoduleCondition → F.CanonicalHeightsImpl → AutomorphicForms.BasisAevalIdentityCondition → CharZeroCardCondition → SubringMatrixCondition
def UniformBoundsImpl : Prop := SubmoduleCharZeroCondition fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : IooCarrierCondition g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' elimCard_4 D.X θ 𝒰 ∧
    (U.x = fun v => elimCard_2 θ c₀ 𝒰 (pt v)) ∧ SubmoduleLiftCondition U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, IsPrimeMvPolynomialCondition_2 U P) ∧
    ∀ v ∈ U.Ω, ∃ f : matrixInProof_34 g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def UniformBoundsMatrixCondition : Prop := IsOpenConvexCondition_2 → MvPolynomialElimCardCondition → CharZeroCardCondition → UniformBoundsImpl
def MatrixOptCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m : Type) [Fintype m] (U : IooCarrierCondition g m) P (f : matrixInProof_34 g → m), IsPrimeMvPolynomialCondition_2 U P →
  ∀ j, PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def MatrixBaseCondition_4 : Prop := IdealMvPolynomialCondition_16 → PolynomialDifferentiableCondition → MatrixOptCondition
def ClosureIsPreconnectedCondition : Prop := SubmoduleCharZeroCondition fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯 (U : IooCarrierCondition g (Option κ)) P c₀
  (f : matrixInProof_34 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → IsPrimeMvPolynomialCondition_2 U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : submonoidMatrix U v1, C.f = fun p => some (f p)
def InlInrSubringCondition : Prop := U1Impl → U2Impl → inlInr_2 → N.EqvSymCondition → N.SubfieldCountableCondition → AutomorphicForms.AtTopDetCondition → CharZeroCardCondition → SubringMatrixCondition → MatrixOptCondition → ClosureIsPreconnectedCondition
def SubmoduleConditionUniformBounds_2 : Prop := BasisDifferentiableCondition → SubmoduleSubmonoidMatrixCondition → SubmoduleSubmonoidMatrixCondition_2 → SubmoduleSubmonoidMatrixCondition_3 → SubringPullCondition → SubmoduleCondition_7 → HImageDisjointAckConditionCondition → BallSubmoduleSubmoduleCondition → UniformBoundsImpl → ClosureIsPreconnectedCondition → SequenceOfBlowupsCondition
def SubmoduleConditionUniformBounds : Prop := BasisDifferentiableCondition → CharZeroCardCondition → MvPolynomialElimCardCondition → MvPolynomialSubgroupCondition_15 → IdealMvPolynomialCondition_16 → SubmoduleCondition_7 → UniformBoundsImpl → TorCondition
def CanonicalHeightsSubringCondition : Prop := F.CanonicalHeightsImpl → AutomorphicForms.submoduleInProof_10 → CharZeroFamCondition_2

end PureShimura.MonodromyFramework
