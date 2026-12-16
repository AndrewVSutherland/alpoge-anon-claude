import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatrixConditionCondition
import P.PureShimuraVarieties.LieLattices.SubComapBoundInfLeDepData
import P.PureShimuraVarieties.LieLattices.UniformBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura.G
open Matrix MvPolynomial Filter Topology PureShimura.MonodromyFramework
open SiegelModularVarieties (MvPolynomialMetricCondition existsNeZeroInjective)
variable (D : Dt)

def CorollariesLogCotangentCarrier (y : MatrixMvPolynomialCondition D.n ℝ) (Q : FlipCondition D.n ℂ) : Prop := (1 - D.natDegreeNeEval_2 y) * Q = 0 ∧ ∃ u, Q * u = D.natDegreeNeEval_2 y
def fderivGt {n m : ℕ} (c : Option (Fin m) × Option (Fin m) → FlipCondition n ℂ) (η : Fin m → ℂ) : FlipCondition n ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
def polynomialInProof_15 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (h : MvPolynomial κ ℂ) (y : A) (o : Option κ) : ℂ :=
  o.elim (eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ y) h)⁻¹ (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ y)
def submoduleInProof_61 (M : ℕ) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∃ U y, D.SubSubmoduleCondition U y ∧ S = fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)

def ValuationConditionInlCondition : Prop := BaseCondition fun D _ κ _ θ => ∀ c : MatrixIsOpenConvexIsConnectedData D, ∀ y₁ ∈ D.X, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ)
  (H : (Fin c.N → ℂ) → FlipCondition D.n ℂ) (X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ) (a : Fin c.N → Option κ → MvPolynomial (Option κ) ℂ)
  (B : Fin c.N → FlipCondition D.n (MvPolynomial (Option κ) ℂ)), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
  (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧
  (∀ z, (∀ f, (∀ y ∈ D.X, eval (θ y) h ≠ 0 → eval (polynomialInProof_15 θ c₀ h y) f = 0) → eval z f = 0) →
    ∃ y ∈ D.X, eval (θ y) h ≠ 0 ∧ polynomialInProof_15 θ c₀ h y = z) ∧
  ∀ v ∈ c.Ω, eval (θ (c.pt v)) h ≠ 0 → θ (c.pt v) c₀ ≠ 0 ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
    D.natDegreeNeEval_2 D.y₀ * H v * D.natDegreeNeEval_2 (c.pt v) = H v * D.natDegreeNeEval_2 (c.pt v) ∧ D.natDegreeNeEval_2 (c.pt v) * (H v)⁻¹ * D.natDegreeNeEval_2 D.y₀ = (H v)⁻¹ * D.natDegreeNeEval_2 D.y₀ ∧
    (∀ z, ∃ r : Fin c.N → ℂ, z = ∑ k, r k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => polynomialInProof_15 θ c₀ h (c.pt v) o) v (X k v) = eval (polynomialInProof_15 θ c₀ h (c.pt v)) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((B k).map (eval (polynomialInProof_15 θ c₀ h (c.pt v))) * H v) p q
def ValuationConditionSubCondition : Prop := BaseCondition fun D M κ _ θ => ∀ (c : MatrixIsOpenConvexIsConnectedData D) W W' (c₀ : κ) U y, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W →
  SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W' → ¬ W ⊆ W' → (∀ x ∈ D.X, x ∉ W' → θ x c₀ ≠ 0) → D.SubSubmoduleCondition U y →
  W ⊆ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) → ∃ γ ∈ D.subMembership M, ∃ (j : Fin (SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W) → κ)
    (s : (Fin (SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W) → ℂ) → Fin c.N → ℂ), AnalyticAt ℂ s 0 ∧ s 0 ∈ c.Ω ∧ c.pt (s 0) ∉ W' ∧
    ∀ᶠ τ in 𝓝 0, c.pt (s τ) ∈ W ∩ arithmeticAction γ '' D.submoduleSubmodule U y ∧
      ∀ i, SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt (s τ)) (j i) = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt (s 0)) (j i) + τ i
def MinpolyIdentityFderivGtCondition : Prop := ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D) U y₁, D.SubSubmoduleCondition U y₁ → ∃ (q : _ → FlipCondition D.n ℂ) (η : (Fin c.N → ℂ) → Fin (D.minpolyIdentity U y₁) → ℂ)
  (R : (Fin c.N → ℂ) → FlipCondition D.n ℂ), (∀ y ∈ D.X, ∀ z, CorollariesLogCotangentCarrier D y (fderivGt q z) → y ∈ D.submoduleSubmodule U y₁) ∧ ∀ v ∈ c.Ω, AnalyticAt ℂ η v ∧
    (∀ i i', AnalyticAt ℂ (fun v => R v i i') v) ∧ (c.pt v ∈ D.submoduleSubmodule U y₁ → (1 - D.natDegreeNeEval_2 (c.pt v)) * fderivGt q (η v) = 0 ∧
      fderivGt q (η v) * R v * D.natDegreeNeEval_2 (c.pt v) = D.natDegreeNeEval_2 (c.pt v))
def MetricBallCondition_2 : Prop := ∀ (D : Dt) (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (Q : ℂ → FlipCondition D.n ℂ) (a : ℕ), D.MetricBallCondition y → SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective Q) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, CorollariesLogCotangentCarrier D (y t) (Q t)) → MvPolynomialMetricCondition a (existsNeZeroInjective Q) → MvPolynomialMetricCondition a fun t => D.co D.y₀ (y t)
def MvPolynomialCardCondition : Prop := BaseCondition fun D M κ _ θ => ∀ U, ∃ (𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ)) (m : ℕ),
  (∀ y, D.SubSubmoduleCondition U y → D.minpolyIdentity U y = m) ∧ ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ q)) f = 0) ↔
      ∃ y, D.SubSubmoduleCondition U y ∧ p ∈ fixedFieldMemIcc (D.subMembership M) {y} ∧ q ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y))
def BaseConditionSubmoduleCondition : Prop := BaseCondition fun D M _ _ θ => SiegelModularVarieties.F.ClosedConditionIsLeastCondition D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (submoduleInProof_61 D M) ∧
  ∀ W (𝒞 : Set (Set (MatrixMvPolynomialCondition D.n ℝ))), SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W → 𝒞.Countable →
    (∀ Z ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def IdealMvPolynomialCondition_8 : Prop := BaseCondition fun D M _ _ θ => ∀ V, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V → ∃ 𝒰 : Set (CoeffConstantZeroCondition D.n), 𝒰.Finite ∧
  ∀ W, SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (submoduleInProof_61 D M) V W → ∃ U ∈ 𝒰, ∃ y, D.SubSubmoduleCondition U y ∧
    IsLeast {S | submoduleInProof_61 D M S ∧ W ⊆ S} (fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y))
def UniqCondition : Prop := MatrixCondition_13 → BasisDifferentiableCondition → ValuationConditionInlCondition → ValuationConditionSubCondition → MinpolyIdentityFderivGtCondition → MetricBallCondition_2 → MvPolynomialCardCondition → BaseConditionSubmoduleCondition → SequenceOfBlowupsCondition → CharZeroFamCondition → F.CanonicalHeightsImpl → F.SymplecticGroupSubDepCondition → IdealMvPolynomialCondition_8
def ForAllDataOverCondition : Prop := SubringBaseCondition → SequenceOfBlowupsCondition → CharZeroFamCondition → CharZeroFamCondition_2 → MetricBallCondition_2 → BaseConditionSubmoduleCondition → IdealMvPolynomialCondition_8 → SubComapBoundInfLeDepData

end PureShimura.G
