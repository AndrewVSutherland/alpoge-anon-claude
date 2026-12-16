import P.TranscendenceValuations.ErgodicHeights.DifferentiableIsConnected
import P.TranscendenceValuations.ErgodicHeights.ThmCone
import P.TranscendenceValuations.ErgodicHeights.SubmoduleSublatticeSubCondition

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.T
open MvPolynomial MeasureTheory Filter Topology Classical DynamicalSetting ErgodicHeights.A IntermediateField Metric
open ValuationHeightToolkit (colLeSpan algebraicIndependentEqZero totalDegreeEqAeval)
open Complex (exp I)
open Module (finrank)
open Function (Injective)
open scoped ComplexOrder Matrix

abbrev isUnitComap {α β γ : Type} (x : α × β → γ) : α → β → γ := Function.curry x
def arithmeticEqMvPolynomial {κ : Type} [Fintype κ] [DecidableEq κ] {g : ℕ} (v : (κ → ℂ) → Fin g → ℂ) (z : κ → ℂ) : Matrix κ (Fin g) ℂ := fun a i => fderiv ℂ v z (Pi.single a 1) i
section
variable {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : HomogeneousImpl θ B)
def castInProof_2 : Set (Fin (M + 1) → ℂ) := {x | ∃ z, ∃ c : ℂ, x = c • differentiableOnIdentity H z}
def inlGtInr {R : Type} [Zero R] (J : Finset (Fin H.t)) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if ∀ j ∉ J, H.χ i j = 0 then x i else 0
def finrankEqSubmodule {R : Type} [Zero R] (m : Fin H.t → ℤ) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if H.χ i = m then x i else 0
def logLeNatAbs (j : Fin H.t) (x : Fin (M + 1) → ℂ) : ℝ := Real.log ‖finrankEqSubmodule H (Pi.single j 1) x‖ - Real.log ‖finrankEqSubmodule H 0 x‖
def IsAlgebraicCondition_2 (L : Submodule ℂ (V.V H)) : Prop := L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ weierstrassPIdentity H)
def SubmoduleIdealCondition (e : V.V H →ₗ[ℂ] V.V H) : Prop := ∀ l ∈ weierstrassPIdentity H, e l ∈ weierstrassPIdentity H
def submoduleInProof_25 (p : Ideal (valuationSubringInProof (Fin (M + 1)))) (r : ℕ) : Prop := elimInr p r ∧ ∃ i, ∀ x ∈ idealMvPolynomial_9 p, x ∈ castInProof_2 H ∧ x i = 1
def DsImpl (o : V.V H) (p : Ideal (valuationSubringInProof (Fin (M + 1)))) (k : Fin (M + 1)) : Set (Fin 3 × Fin (M + 1) → ℂ) :=
  {x | isUnitComap x ∈ aevalDistinct H o ∧ isUnitComap x 0 ∈ idealMvPolynomial_9 p ∧ isUnitComap x 1 ∈ idealMvPolynomial_9 p ∧ x (2, k) = 1}
def KInProof {κ : Type} [Fintype κ] (U : Set (κ → ℂ)) (γ : (κ → ℂ) → Fin (M + 1) → ℂ) (v : (κ → ℂ) → V.V H) (a : (κ → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ v U ∧ AnalyticOnNhd ℂ a U ∧ ∀ z ∈ U, a z ≠ 0 ∧ γ z = a z • differentiableOnIdentity H (v z)
structure matrixInProof_2 (A : NumberFieldFinrankCondition_4) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (x : Fin (M + 1) → Ω) (o : Fin (M + 1)) (e : Fin H.t → Fin (M + 1)) : Prop where
  ho : H.χ o = 0 ∧ x o = 1
  he : ∀ j, H.χ (e j) = Pi.single j 1 ∧ x (e j) ≠ 0
  sub : ∀ y ∈ idealMvPolynomial_9 (colLeSpan ℂ x), y ∈ B ∧ ((∀ j, y (e j) ≠ 0) → ∃ p, ∃ c : ℂ, y = c • H.Φ p)
  small : ∀ ε > 0, ∃ᶠ y in gen (colLeSpan ℂ x), prodMemF A (distBound_5 θ) y < ε
end
abbrev intermediateFieldBound (A : NumberFieldFinrankCondition_4) {M D : ℕ} (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D) {ι : Type} (p : Ideal (valuationSubringInProof ι)) (s : Fin (M + 1) → valuationSubringInProof ι) := smImpl A p (fun _ : Unit => distBound_5 θ) fun _ => s
def ValuationSubringIsTranscendenc (P : ∀ {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, HomogeneousImpl θ B → Prop) : Prop := HomogeneousIntermediateField fun H => Std H → P H
def MatrixCondition_15 (P : ∀ {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : HomogeneousImpl θ B), NumberFieldFinrankCondition_4 → ∀ {Ω : Type} [Field Ω] [Algebra ℂ Ω],
    (Fin (M + 1) → Ω) → (Fin H.t → Fin (M + 1)) → Prop) : Prop :=
  ValuationSubringIsTranscendenc fun H => ∀ A (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : _ → Ω) o e, matrixInProof_2 H A x o e → P H A x e

def DifferentiableSingleCondition : Prop := ValuationSubringIsTranscendenc fun H => Differentiable ℂ (differentiableOnIdentity H) ∧ (∀ z u, finrankEqSubmodule H 0 (H.Φ (z, u)) = differentiableOnIdentity H z ∧ ∀ j, finrankEqSubmodule H (Pi.single j 1) (H.Φ (z, u)) ≠ 0) ∧
  (∀ l ∈ weierstrassPIdentity H, ∃ b : V.V H →ᵃ[ℂ] ℂ, ∀ z, differentiableOnIdentity H (z + l) = exp (b z) • differentiableOnIdentity H z) ∧ (∀ z z' u (c : ℂ), differentiableOnIdentity H z' = c • differentiableOnIdentity H z → ∃ u', H.Φ (z', u') = c • H.Φ (z, u)) ∧
  (∃ Γ : Set ((V.V H × V.U H) →ᵃ[ℂ] V.V H × V.U H), Γ.Countable ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ Γ, p' = γ p) ∧
  IsAlgebraicCondition_2 H ⊤ ∧ ∀ L, IsAlgebraicCondition_2 H L → ∃ K ⊆ (L : Set _), IsCompact K ∧ ∀ v ∈ L, ∃ l ∈ weierstrassPIdentity H, v - l ∈ K
def DistBoundCondition_2 : Prop := V.BasisAevalIdentityCondition → DifferentiableSingleCondition
def DistBoundIsOfFCondition : Prop := ValuationSubringIsTranscendenc fun {_ D θ _} H => (∀ z, ∃ c : ℂ, c ≠ 0 ∧ θ.eNNRealIdentity (differentiableOnIdentity H z) = c • differentiableOnIdentity H (H.φ z)) ∧ ∀ A, let η := prodMemF A (distBound_5 θ)
  (∀ J p, inlGtInr H J (H.Φ p) ≠ 0 ∧ η (inlGtInr H J (H.Φ p)) ≤ η (H.Φ p)) ∧ (∀ z, η (differentiableOnIdentity H (H.φ z)) = D * η (differentiableOnIdentity H z)) ∧ ∀ z u, η (differentiableOnIdentity H z) ≤ η (H.Φ (z, u)) ∧
    ∀ u', ((∀ j, IsOfFinOrder (exp (u j - u' j))) → η (H.Φ (z, u)) = η (H.Φ (z, u'))) ∧ ∀ j, A.h ![1, exp (u j - u' j)] ≤ η (H.Φ (z, u)) + η (H.Φ (z, u'))
def YPairConditionFderivCondition : Prop := IntegrableLogCondition → YPairCondition → V.BasisAevalIdentityCondition → DistBoundIsOfFCondition
def FderivBornologyCondition : Prop := ValuationSubringIsTranscendenc fun {_ D θ _} H => ∃ q, arithmeticAbelianHeights_3 q ∧ (∀ z, grImpl θ.F D (differentiableOnIdentity H z) = q z) ∧ (∀ v ≠ 0, 0 < fderivInProof q v) ∧
  ∀ v, Bornology.IsBounded (Set.range (H.φ^[·] v)) → v = 0
def LinearCondition : Prop := ValuationSubringIsHomogeneous → SubmoduleFinrankCondition_4 → V.ContinuousFderivCondition → DifferentiableSingleCondition → FderivBornologyCondition
def LinearCondition_2 : Prop := ValuationSubringIsTranscendenc fun {_ D _ _} H => ∃ (κ : V.V H → Fin H.t → ℝ) (c : ℝ), (∀ j, arithmeticAbelianHeights_3 (κ · j)) ∧ ∀ z, κ (H.φ z) = (D : ℝ) • κ z ∧ κ (I • z) = κ z ∧
  ∀ u j, |logLeNatAbs H j (H.Φ (z, u)) - ((u j).re - κ z j)| ≤ c
def LinearConditionCondition : Prop := ValuationSubringIsHomogeneous → SubmoduleFinrankCondition_4 → V.ContinuousFderivCondition → V.BasisAevalIdentityCondition → DifferentiableSingleCondition → LinearCondition_2
def DifferentiableContinuousCondition : Prop := ValuationSubringIsTranscendenc fun H => ∃ ω : V.V H →ₗ[ℝ] V.V H →ₗ[ℝ] ℝ, (∀ v w, ω (I • v) (I • w) = ω v w) ∧ (∀ v ≠ 0, ω v (I • v) ≠ 0) ∧ ∀ l ∈ weierstrassPIdentity H, ∀ l' ∈ weierstrassPIdentity H, ∃ n : ℤ, ω l l' = n
def SubmoduleSpanCondition_43 : Prop := ValuationSubringIsHomogeneous → DifferentiableSingleCondition → FderivBornologyCondition → DifferentiableContinuousCondition
def SubmoduleSpanCondition_50 : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => ∀ r n (ψ : Fin n → (Fin r → ℂ) →ᵃ[ℂ] V.V H) (Λ : Set (Fin r → ℂ)), Submodule.span ℝ Λ = ⊤ → (∀ i, ∀ l ∈ Λ, (ψ i).linear l ∈ weierstrassPIdentity H) →
  (∀ v, (∀ i, (ψ i).linear v = 0) → v = 0) → Closed Set.univ {x : Fin n × Fin (M + 1) → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * differentiableOnIdentity H (ψ i z) j}
def ClosedUnivCondition : Prop := BasisDifferentiableCondition → V.DifferentiableDimCondition → DifferentiableSingleCondition → SubmoduleSpanCondition_50
def ValuationSubringCondition_2 : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => (∀ z₀ L, IsAlgebraicCondition_2 H L → Closed Set.univ {x | ∃ v ∈ L, ∃ c : ℂ, x = c • differentiableOnIdentity H (z₀ + v)}) ∧ Closed Set.univ (castInProof_2 H) ∧ ∀ e e', SubmoduleIdealCondition H e → SubmoduleIdealCondition H e' →
  Closed Set.univ {x : Fin 3 × Fin (M + 1) → ℂ | ∃ (z z' : _) (c : Fin 3 → ℂ), isUnitComap x = ![c 0 • differentiableOnIdentity H z, c 1 • differentiableOnIdentity H z', c 2 • differentiableOnIdentity H (e z - e' z')]}
def SubgroupHomogeneousCondition_2 : Prop := DifferentiableSingleCondition → SubmoduleSpanCondition_50 → ValuationSubringCondition_2
def SubgroupHomogeneousCondition : Prop := V.BasisAevalIdentityCondition → NormedAddCommGroupNormedSpace_26 → DifferentiableSingleCondition → DistBoundIsOfFCondition → FderivBornologyCondition → ValuationSubringCondition_2 → StdHomogeneousCondition
def SubgroupHomogeneousCondition_3 : Prop := ValuationSubringIsTranscendenc fun {M D θ B} H => subgroupInProof H → ∀ τ : IsUnitCondition, ∃ (θ' : MvPolynomialIsHomogeneousAlgebraic ℂ M D) (H' : HomogeneousImpl θ' ((τ ∘ ·) '' B)) (o : _), θ'.F = mapDomainEqDegree τ θ.F ∧ Std H' ∧ castInProof_2 H' = (τ ∘ ·) '' castInProof_2 H ∧
  ∀ k, (differentiableOnIdentity H 0 k ≠ 0 → differentiableOnIdentity H' o k ≠ 0) ∧ ∀ p, p.IsPrime → DsImpl H' o (idealValuationSubring_3 τ p) k = (τ ∘ ·) '' DsImpl H 0 p k
def AnalyticAtCastCondition : Prop := ElimInrValuationSubringCondition → IsHomogeneousAevalCondition → DifferentiableSingleCondition → StdHomogeneousCondition → SubgroupHomogeneousCondition_3
def IdealValuationSubringCondition : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => ∀ k (γ : (Fin k → ℂ) → Fin (M + 1) → ℂ) s, AnalyticAt ℂ γ s → γ s ≠ 0 → (∀ᶠ z in 𝓝 s, γ z ∈ castInProof_2 H) → ∃ v a, ∃ U ∈ 𝓝 s, KInProof H U γ v a
def DistBoundSubmoduleCondition_3 : Prop := V.DifferentiableAnalyticOnNhdCondition → DifferentiableSingleCondition → IdealValuationSubringCondition
def DistBoundSubmoduleCondition_4 : Prop := ValuationSubringIsTranscendenc fun {_ _ θ _} H => ∀ A, let η := fun z => prodMemF A (distBound_5 θ) (differentiableOnIdentity H z)
  (∃ c ≥ (0 : ℝ), ∀ z z', η (z - z') ≤ c * (η z + η z')) ∧ ∀ e, SubmoduleIdealCondition H e → ∃ c ≥ (0 : ℝ), ∀ z, η (e z) ≤ c * η z + c
def SubmoduleYPairConditionCondition_4 : Prop := IntegrableLogCondition → submoduleInProof_44 → YPairCondition → IsDomainIsIntegrallyClosedCondition → DifferentiableSingleCondition → DistBoundIsOfFCondition → ValuationSubringCondition_2 → DistBoundSubmoduleCondition_4

def MatrixPosDefCondition : Prop := ValuationSubringIsTranscendenc fun {M D θ _} H => ∃ h : Matrix (Fin H.g) (Fin H.g) ℂ, h.PosDef ∧ Z.ElimInrCondition_3 fun {ι _} k Y => ∀ (J : Type) [Fintype J] [Nonempty J] (s : J → Fin (M + 1) → valuationSubringInProof ι)
  (U : Set (Fin k → ℂ)) γ (v : J → _) (a : J → _), let u := fun i z => grImpl θ.F D (ev (s i) z); (∀ i, Z.submoduleInProof_23 Y (u i) ∧ KInProof H U (ev (s i) ∘ γ) (v i) (a i)) → Z.HasDerivAtCondition Y U γ →
    let ρ := fun z => K.normLeBoundedContinuousFunction fun _ => ∑ i, arithmeticEqMvPolynomial (v i) z * h * (arithmeticEqMvPolynomial (v i) z)ᴴ; ContinuousOn ρ U ∧ (∀ z, 0 ≤ ρ z) ∧
      ∀ T ⊆ U, MeasurableSet T → (Z.tendstoGtAtTop_2 Y fun (_ : Fin k) z => ∑ i, u i z) (γ '' T) = ∫⁻ z in T, .ofReal (ρ z)
def ContainsSpecialLinearAevalIdentity_3 : Prop := ValuationSubringIsHomogeneous → K.ForAllDataMatrixCondition → K.ForAllDataIsOpenCondition → K.ForAllDataSubMembershipCondition → K.MA → Z.SubmoduleMvPolynomialCondition_5 → Z.LocMeasureCondition_3 → IsOfFinAddOrderSubmoduleCondition → FderivBornologyCondition → MatrixPosDefCondition
def ContainsSpecialLinearAevalIdentity_4 : Prop := DerivationSubringCondition fun A _ _ _ _ _ p r C s => ContainsSpecialLinearImpl p (evalEqSum C s 0) → ∃ δ μ, CardSubmoduleCondition (aevalIdentity_2 p (evalEqSum C s 0)) r δ ∧ SubmoduleTendstoCondition A p (smImpl A p C s) μ
def SubgroupValuationSubringCondition : Prop := ValuationSubringContainsSpecial → SubmoduleCompletionMeasureCondition → K.SubringPullCondition_2 → K.ForAllDataSubMembershipCondition → K.MA → ContainsSpecialLinearAevalIdentity_4
def SubgroupValuationSubringCondition_2 : Prop := ValuationSubringIsTranscendenc fun {M _ θ _} H => subgroupInProof H → ElimInrCondition_3 fun ι _ p _ => ∀ A (s : Fin (M + 1) → valuationSubringInProof ι) o μ, (∀ x ∈ idealMvPolynomial_9 p, ev s x ∈ castInProof_2 H ∧ ev s x o = 1) → ContainsSpecialLinearImpl p s → (intermediateFieldBound A θ p s).NeBot →
  SubmoduleTendstoCondition A p (intermediateFieldBound A θ p s) μ → ∀ᵐ τ ∂A.P, ∀ O, IsOpen O → (O ∩ idealMvPolynomial_9 (idealValuationSubring_3 τ p)).Nonempty → μ τ O ≠ 0
def SubmoduleBallCondition : Prop := IdealValuationSubringCondition_2 → ElimInrValuationSubringCondition → IdealValuationSubringCondition_3 → NumberFieldFinrankCondition_2 → ValuationSubringContainsSpecial → EvalContainsSpecialLinearCondition → Z.CharZeroMvPolynomialCondition_3 → IsHomogeneousAevalCondition → ValuationSubringOverCondition_4 → ForAllDataMatrixCondition_2 → DifferentiableSingleCondition → SubgroupHomogeneousCondition_3 → IdealValuationSubringCondition → MatrixPosDefCondition → SubgroupValuationSubringCondition_2
def SubmoduleBallCondition_2 : Prop := ValuationSubringIsTranscendenc fun H => ∀ p r o k, submoduleInProof_25 H p r → differentiableOnIdentity H o k ≠ 0 → ∃ (c : Fin r → ℂ) (e : ℝ) (γ v a : _), 0 < e ∧ Z.HasDerivAtCondition (idealMvPolynomial_9 p) (ball c e) γ ∧ KInProof H (ball c e) γ v a ∧
  ∀ s ∈ ball c e, Injective (fderiv ℂ v s) ∧ ∀ s' ∈ ball c e, differentiableOnIdentity H (v s - v s' + o) k ≠ 0
def SubmoduleIsConnectedCondition_2 : Prop := IdealValuationSubringCondition_2 → ValuationSubringOverCondition_4 → DifferentiableSingleCondition → IdealValuationSubringCondition → SubmoduleBallCondition_2
def SubmoduleIsConnectedCondition : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => ∀ p r o k, submoduleInProof_25 H p r → differentiableOnIdentity H o k ≠ 0 → ∃ (U : Set (Fin (r + r) → ℂ)) (Γ : _) (v : Fin 3 → _) (a : Fin 3 → _), K.IsOpenAnalyticOnNhdCondition U Γ (DsImpl H o p k) ∧ IsConnected U ∧
  Set.InjOn Γ U ∧ (∀ z ∈ U, Injective (fderiv ℂ Γ z)) ∧ (∀ i, KInProof H U (fun z => isUnitComap (Γ z) i) (v i) (a i)) ∧
  (∃ z ∈ U, (arithmeticEqMvPolynomial (v 2) z).rank ≤ r ∧ ∀ ξ, ξ ᵥ* arithmeticEqMvPolynomial (v 0) z = 0 → ξ ᵥ* arithmeticEqMvPolynomial (v 1) z = 0 → ξ = 0) ∧ ∀ g : valuationSubringInProof (Fin (M + 1) ⊕ Fin (M + 1)),
    (∀ z ∈ U, eval (Sum.elim (isUnitComap (Γ z) 0) (isUnitComap (Γ z) 1)) g = 0) → ∀ x ∈ idealMvPolynomial_9 p, ∀ x' ∈ idealMvPolynomial_9 p, eval (Sum.elim x x') g = 0
def SubmoduleIdealCondition_2 : Prop := V.DifferentiableAnalyticOnNhdCondition → DifferentiableSingleCondition → SubmoduleBallCondition_2 → SubmoduleIsConnectedCondition
def SubmoduleIdealCondition_3 : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => ∀ p r k, submoduleInProof_25 H p r → differentiableOnIdentity H 0 k ≠ 0 → ∃ P : Ideal (valuationSubringInProof (Fin 3 × Fin (M + 1))), elimInr P (r + r) ∧ idealMvPolynomial_9 P = DsImpl H 0 p k ∧
  ContainsSpecialLinearImpl P (fun i : Fin (M + 1) × Fin (M + 1) => X (0, i.1) * X (1, i.2)) ∧ ∀ T : Set (Fin (M + 1) → ℂ), (∃ᶠ x in gen p, x ∈ T) → ∃ᶠ x in gen P, isUnitComap x 0 ∈ T ∧ isUnitComap x 1 ∈ T
def ElimCastSuccCondition : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → ValuationSubringAevalCondition_2 → IsHomogeneousAevalCondition → ValuationSubringAevalCondition → NormedAddCommGroupNormedSpace_25 → CharZeroIsAlgClosedCondition_47 → DifferentiableSingleCondition → ValuationSubringCondition_2 → SubmoduleIsConnectedCondition → SubmoduleIdealCondition_3
def elimCastSucc (b : ℕ) : Fin 2 ⊕ Fin b → Fin 3 := Sum.elim Fin.castSucc fun _ => 2
def IdealValuationSubringCondition_13 : Prop := ValuationSubringIsTranscendenc fun {M D θ _} H => ∀ p r o k (P : Ideal (valuationSubringInProof (Fin 3 × Fin (M + 1)))) (δ : ℕ → ℕ) (μ : Measure (Fin 3 × Fin (M + 1) → ℂ)), submoduleInProof_25 H p r → differentiableOnIdentity H o k ≠ 0 → elimInr P (r + r) → idealMvPolynomial_9 P = DsImpl H o p k →
  let u := fun i (z : Fin 3 × Fin (M + 1) → ℂ) => grImpl θ.F D (isUnitComap z i); (∀ i, Z.submoduleInProof_23 (idealMvPolynomial_9 P) (u i)) →
  (∀ b, (Z.tendstoGtAtTop_2 (idealMvPolynomial_9 P) fun (_ : Fin (r + r)) z => ∑ i, u (elimCastSucc b i) z) = δ b • μ) → ∃ c : ℝ, ∀ b : ℕ, δ b ≤ c * (b + 1) ^ r
def SubgroupSubmoduleCondition_4 : Prop := IdealValuationSubringCondition_2 → IsHomogeneousAevalCondition → NormedAddCommGroupNormedSpace_25 → ForAllDataMatrixCondition_2 → MatrixPosDefCondition → SubmoduleIsConnectedCondition → IdealValuationSubringCondition_13
def SubgroupSubmoduleCondition_6 : Prop := ValuationSubringIsTranscendenc fun {M _ θ _} H => subgroupInProof H → ∀ A p r k, submoduleInProof_25 H p r → differentiableOnIdentity H 0 k ≠ 0 → (∀ ε > 0, ∃ᶠ y in gen p, prodMemF A (distBound_5 θ) y < ε) →
  ∃ Q : Ideal (valuationSubringInProof (Fin (M + 1))), ∃ j ≤ r, elimInr Q j ∧ ∀ x ∈ DsImpl H 0 p k, isUnitComap x 2 ∈ idealMvPolynomial_9 Q
def YPairConditionIdealCondition : Prop := IdealValuationSubringCondition_2 → ElimInrValuationSubringCondition → IdealValuationSubringCondition_3 → NumberFieldFinrankCondition_2 → ValuationSubringContainsSpecial → MvPolynomialEvalCondition_4 → EvalContainsSpecialLinearCondition → YPairCondition → IsHomogeneousAevalCondition → ContainsSpecialLinearAevalIdentity_4 → SubgroupHomogeneousCondition_3 → DistBoundSubmoduleCondition_4 → SubmoduleIdealCondition_3 → IdealValuationSubringCondition_13 → SubgroupSubmoduleCondition_6
def IdealValuationSubringCondition_9 : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => ∀ p r k (Q : Ideal (valuationSubringInProof (Fin (M + 1)))) j (S : Set (Fin (M + 1) → ℂ)), submoduleInProof_25 H p r → differentiableOnIdentity H 0 k ≠ 0 → j ≤ r → elimInr Q j → (∀ x ∈ DsImpl H 0 p k, isUnitComap x 2 ∈ idealMvPolynomial_9 Q) → IrredInlCondition S → idealMvPolynomial_9 p ⊆ S →
  ∃ (z₀ : _) (L : Submodule ℂ (V.V H)), finrank ℂ L = r ∧ (∀ v ∈ L, differentiableOnIdentity H (z₀ + v) ∈ S) ∧ ∃ᶠ y in gen p, y ∈ co ((differentiableOnIdentity H <| z₀ + ·) '' L)
def SubmoduleDimCondition_2 : Prop := IdealValuationSubringCondition_2 → V.DifferentiableAnalyticOnNhdCondition → NormedAddCommGroupNormedSpace_25 → DifferentiableSingleCondition → SubmoduleBallCondition_2 → IdealValuationSubringCondition_9
def SubmoduleDimCondition_3 : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => ∀ (S : Set (Fin (M + 1) → ℂ)) z₀ (L : Submodule ℂ (V.V H)), IrredInlCondition S → (∀ v ∈ L, differentiableOnIdentity H (z₀ + v) ∈ S) → dim S ≤ finrank ℂ L + 1 → IsAlgebraicCondition_2 H L
def DistBoundSubmoduleCondition_2 : Prop := MvPolynomialAnalyticOnNhdCondition → V.LieCardCondition → V.DifferentiableAnalyticOnNhdCondition → V.DifferentiableDimCondition → DifferentiableSingleCondition → SubmoduleDimCondition_3
def DistBoundSubmoduleCondition : Prop := ValuationSubringIsTranscendenc fun {_ _ θ _} H => ∀ A z₀ L, IsAlgebraicCondition_2 H L → (∀ ε > 0, ∃ v ∈ L, prodMemF A (distBound_5 θ) (differentiableOnIdentity H (z₀ + v)) < ε) → ∃ v ∈ L, V.SubmoduleMatrixCondition H (z₀ + v)
def SubmoduleYPairConditionCondition_2 : Prop := submoduleInProof_44 → YPairCondition → V.InjectiveSubmoduleCondition → V.BasisAevalIdentityCondition → SubmoduleTransposeCondition → DistBoundIsOfFCondition → FderivBornologyCondition → DifferentiableContinuousCondition → DistBoundSubmoduleCondition_4 → DistBoundSubmoduleCondition
def SubgroupCastCondition : Prop := ValuationSubringIsTranscendenc fun {_ _ θ _} H => subgroupInProof H → ∀ A S, S ⊆ castInProof_2 H → IrredInlCondition S → DistBoundValuationSubringCondition A θ S →
  ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)), V.SubmoduleMatrixCondition H z₀ ∧ IsAlgebraicCondition_2 H L ∧ dim S = finrank ℂ L + 1 ∧ S = co ((differentiableOnIdentity H <| z₀ + ·) '' L)
def YPairConditionCondition : Prop := YPairCondition → IsHomogeneousAevalCondition → AdjoinRangeCondition_12 → ValuationSubringCondition_2 → SubgroupSubmoduleCondition_6 → IdealValuationSubringCondition_9 → SubmoduleDimCondition_3 → DistBoundSubmoduleCondition → SubgroupCastCondition

def ZetaCarrierCondition : Prop := MatrixCondition_15 fun H _ _ _ _ x e => BallEvalCondition_3 (finrankEqSubmodule H 0 x) ⊆ castInProof_2 H ∧ ∀ i, AlgImpl (Set.range (finrankEqSubmodule H 0 x)) {x i / ∏ j, x (e j) ^ H.χ i j}
def MatrixConditionAlgCondition : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → ValuationSubringAevalCondition → AdjoinRangeCondition_12 → DifferentiableSingleCondition → ValuationSubringCondition_2 → ZetaCarrierCondition
def MatrixConditionAlgCondition_3 : Prop := MatrixCondition_15 fun {_ _ θ _} H A _ _ _ x _ => ∀ J, AlgImpl (Set.range (inlGtInr H J x)) (Set.range x) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ y in gen (colLeSpan ℂ x), prodMemF A (distBound_5 θ) (inlGtInr H J y) < δ → prodMemF A (distBound_5 θ) y < ε
def YPairConditionMatrixCondition : Prop := IdealValuationSubringCondition_2 → IdealValuationSubringCondition_3 → ValuationSubringAevalCondition_2 → MvPolynomialEvalCondition_4 → YPairCondition → IsHomogeneousAevalCondition → DistBoundIsOfFCondition → MatrixConditionAlgCondition_3
def MatrixConditionAlgCondition_2 : Prop := MatrixCondition_15 fun {M _ _ _} H A _ _ _ x e => ∀ (J : Finset (Fin H.t)) N (k : Type) [Field k] [Algebra ℂ k] (y : Option (Fin N) × Fin (M + 1) → k), AlgImpl (Set.range (inlGtInr H J x)) (Set.range x) →
  (∀ i, colLeSpan ℂ (isUnitComap y i) = colLeSpan ℂ x ∧ finrankEqSubmodule H 0 (isUnitComap y i) = finrankEqSubmodule H 0 (isUnitComap y none)) →
  AlgebraicIndependent (adjoin ℂ (Set.range (isUnitComap y none))) (fun i : Fin N × J => y (some i.1, e i.2) / y (none, e i.2)) →
    ∀ ε > 0, ∃ᶠ z in gen (colLeSpan ℂ y), ∀ i j, A.h ![z (some i, e j), z (none, e j)] < ε
def YPairConditionMatrixCondition_2 : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → IntegrableLogCondition → RangeGenCondition → YPairCondition → IsHomogeneousAevalCondition → DifferentiableSingleCondition → DistBoundIsOfFCondition → MatrixConditionAlgCondition_3 → MatrixConditionAlgCondition_2
def MatrixConditionRangeCondition : Prop := MatrixCondition_15 fun H _ _ _ _ x e => ∀ J : Finset (Fin H.t), let a := Set.range (finrankEqSubmodule H 0 x); adjoin ℂ (Set.range x) = ⊤ → AlgebraicIndependent (adjoin ℂ a) (fun j : J => x (e j)) →
  AlgImpl (a ∪ (x ∘ e) '' J) (Set.range x) → ∀ k ∉ J, ∃ n : Fin H.t → ℤ, n k ≠ 0 ∧ (∀ j ∉ J, j ≠ k → n j = 0) ∧ AlgImpl a {∏ j, x (e j) ^ n j}
def SingleAtTopCondition : Prop := IsHomogeneousAevalCondition → ValuationSubringAevalCondition_6 → IsTranscendenceBasisAlgebraic → AlgebraicIndependentIsAlgebraic_4 → MatrixConditionAlgCondition_2 → MatrixConditionRangeCondition
def SingleAtTopCondition_2 : Prop := ValuationSubringIsTranscendenc fun {_ _ θ B} H => ∀ τ : IsUnitCondition, ∃ c : ℝ, ∀ x ∈ (τ ∘ ·) '' B, ∀ j, let y := fun l : ℕ => (ev (mapDomainEqDegree τ θ.F))^[l] x
  (∀ l, finrankEqSubmodule H 0 (y l) ≠ 0 ∧ finrankEqSubmodule H (Pi.single j 1) (y l) ≠ 0) → (∀ᶠ l : ℕ in atTop, |logLeNatAbs H j (y l)| ≤ l ^ 2) → |logLeNatAbs H j x| ≤ c
def MatrixConditionSingleCondition : Prop := IdealValuationSubringCondition_2 → ElimInrValuationSubringCondition → StdSingleCondition → V.BasisAevalIdentityCondition → CharZeroIsAlgClosedCondition_47 → AdjoinRangeCondition_12 → DifferentiableSingleCondition → LinearCondition_2 → SingleAtTopCondition_2
def MatrixConditionSingleCondition_2 : Prop := MatrixCondition_15 fun {_ _ θ _} H A _ _ _ x _ => ∀ μ, SubmoduleTendstoCondition A (colLeSpan ℂ x) (intermediateFieldBound A θ (colLeSpan ℂ x) X) μ → ∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ,
  finrankEqSubmodule H 0 z ≠ 0 ∧ ∀ j, finrankEqSubmodule H (Pi.single j 1) z ≠ 0 ∧ |logLeNatAbs H j z| ≤ c
def SubmoduleYPairConditionCondition_3 : Prop := IdealValuationSubringCondition_2 → ElimInrValuationSubringCondition → IntegrableLogCondition → submoduleInProof_44 → YPairCondition → IsHomogeneousAevalCondition → V.BasisAevalIdentityCondition → IdealValuationSubringCondition_6 → DifferentiableSingleCondition → SingleAtTopCondition_2 → MatrixConditionSingleCondition_2
def IsAlgClosedMvPolynomialCondition : Prop := MatrixCondition_15 fun {M _ θ _} H A _ _ _ x _ => subgroupInProof H → ∀ (κ : Type) [Fintype κ] (α β : κ → valuationSubringInProof (Fin (M + 1))) k μ, aeval x (β k) ≠ 0 →
  AlgImpl (Set.range (finrankEqSubmodule H 0 x)) (Set.range fun i => aeval x (Sum.elim α β i) / aeval x (β k)) → SubmoduleTendstoCondition A (colLeSpan ℂ x) (intermediateFieldBound A θ (colLeSpan ℂ x) X) μ →
  (∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ, ‖ev (mapDomainEqDegree τ α) z‖ ≤ c * ‖ev (mapDomainEqDegree τ β) z‖) → IdealValuationSubringCondition_8 (colLeSpan ℂ x) α β
def GeneralPositionBoundedDegree : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → IdealValuationSubringCondition_3 → ValuationSubringAevalCondition_2 → GenNeBotCondition → YPairCondition → IsHomogeneousAevalCondition → CharZeroIsAlgClosedCondition_47 → AdjoinRangeCondition_12 → DifferentiableSingleCondition → DistBoundIsOfFCondition → ContainsSpecialLinearAevalIdentity_4 → SubgroupValuationSubringCondition_2 → ZetaCarrierCondition → IsAlgClosedMvPolynomialCondition
def submonoidInProof_7 : Prop := MatrixCondition_15 fun H _ _ _ _ x e => subgroupInProof H → ∀ n : Fin H.t → ℤ, AlgImpl (Set.range (finrankEqSubmodule H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ c : ℝ, ∀ y ∈ idealMvPolynomial_9 (colLeSpan ℂ x), (∀ j, y (e j) ≠ 0) → ∑ j, n j * logLeNatAbs H j y ≤ c
def YPairConditionSubmonoidCondition : Prop := IdealValuationSubringCondition_2 → IdealValuationSubringCondition_3 → ValuationSubringAevalCondition_2 → YPairCondition → IsHomogeneousAevalCondition → ContainsSpecialLinearAevalIdentity_4 → ZetaCarrierCondition → MatrixConditionSingleCondition_2 → IsAlgClosedMvPolynomialCondition → submonoidInProof_7
def ValuationConditionSubCondition : Prop := MatrixCondition_15 fun H _ _ _ _ x e => subgroupInProof H → ∀ z₀ (L : Submodule ℂ (V.V H)) (n : Fin H.t → ℤ), (∀ v ∈ L, differentiableOnIdentity H (z₀ + v) ∈ BallEvalCondition_3 (finrankEqSubmodule H 0 x)) → AlgImpl (Set.range (finrankEqSubmodule H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ (h : V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ᶠ y in gen (colLeSpan ℂ x), ∀ v ∈ L, ∀ (u : V.U H) (c : ℂ), y = c • H.Φ (z₀ + v, u) → exp (∑ j, n j * u j - h v) ∈ G
def SubmoduleSubmonoidCondition : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → V.ContinuousFderivCondition → AlgRangeCondition → submoduleInProof_70 → AdjoinRangeCondition_12 → DifferentiableSingleCondition → LinearCondition_2 → submonoidInProof_7 → ValuationConditionSubCondition
def SubringNumberFieldCondition : Prop := ValuationSubringIsTranscendenc fun {M _ _ _} H => ∀ z₀ L (T : Set (Fin (M + 1) → ℂ)) (R : Set (V.V H × V.U H)), IsAlgebraicCondition_2 H L → IsClosed R → (∀ y ∈ T, (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
  ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → (v, u) ∈ R) → ∀ p, H.Φ p ∈ closure T → ∃ v ∈ L, ∃ u, ∃ c : ℂ, H.Φ p = c • H.Φ (z₀ + v, u) ∧ (v, u) ∈ R
def CanonicalHeightsPowerSeriesCondition : Prop := V.BasisAevalIdentityCondition → DifferentiableSingleCondition → SubringNumberFieldCondition
def InjectivePrimeCondition : Prop := MatrixCondition_15 fun H _ _ _ _ x e => ∀ z₀ (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)), BallEvalCondition_3 (finrankEqSubmodule H 0 x) = co ((differentiableOnIdentity H <| z₀ + ·) '' L) →
  AlgebraicIndependent (adjoin ℂ (Set.range (finrankEqSubmodule H 0 x))) (fun j : J => x (e j)) → ∀ T ∈ gen (colLeSpan ℂ x), ∃ O : Set (V.V H × V.U H), IsOpen O ∧ (∃ p ∈ O, p.1 ∈ L) ∧
    ∀ p ∈ O, p.1 ∈ L → ∃ (u : V.U H) (c : ℂ), (∀ j ∈ J, u j = p.2 j) ∧ c • H.Φ (z₀ + p.1, u) ∈ T
def MatrixConditionSubmoduleCondition_3 : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → V.BasisAevalIdentityCondition → AdjoinRangeCondition_12 → DifferentiableSingleCondition → InjectivePrimeCondition
def TorsionPointsIsOfFinAddOrder : Prop := MatrixCondition_15 fun {_ _ θ _} H _ _ _ _ x _ => ∀ J z₀ (u₀ u₁ : V.U H) (L : Submodule ℂ (V.V H × V.U H)), AlgImpl (Set.range (inlGtInr H J x)) (Set.range x) → H.Φ (z₀, u₁) ∈ θ.cardLeFinrank → (∀ j ∈ J, u₀ j = u₁ j) →
  (∀ v ∈ L, H.Φ ((z₀, u₀) + v) ∈ BallEvalCondition_3 x) → MvPolynomialEvalCondition_8 {y | ∃ v ∈ L, ∃ c : ℂ, y = c • H.Φ ((z₀, u₀) + v)} (BallEvalCondition_3 x) → dim (BallEvalCondition_3 x) = finrank ℂ L + 1 → H.Φ (z₀, u₀) ∈ θ.cardLeFinrank
def SubmoduleYPairConditionCondition : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → submoduleInProof_44 → TorsionValuationSubringCondition → YPairCondition → V.BasisAevalIdentityCondition → AdjoinRangeCondition_12 → DistBoundIsOfFCondition → MatrixConditionAlgCondition_3 → TorsionPointsIsOfFinAddOrder
def MatrixConditionSubgroupCondition : Prop := MatrixCondition_15 fun H _ _ _ _ x e => subgroupInProof H → adjoin ℂ (Set.range x) = ⊤ → ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)) (n : Fin H.t → Fin H.t → ℤ) (h : Fin H.t → V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), V.SubmoduleMatrixCondition H z₀ ∧ IsAlgebraicCondition_2 H L ∧
  BallEvalCondition_3 (finrankEqSubmodule H 0 x) = co ((differentiableOnIdentity H <| z₀ + ·) '' L) ∧ AlgebraicIndependent (adjoin ℂ (Set.range (finrankEqSubmodule H 0 x))) (fun j : J => x (e j)) ∧ AlgImpl (Set.range (inlGtInr H J x)) (Set.range x) ∧
  dim (BallEvalCondition_3 x) = finrank ℂ L + J.card + 1 ∧ G.Finite ∧ (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) ∧ ∀ᶠ y in gen (colLeSpan ℂ x), (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
    ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → ∀ k ∉ J, exp (∑ j, n k j * u j - h k v) ∈ G
def YPairConditionSubgroupCondition : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → YPairCondition → IsHomogeneousAevalCondition → AdjoinRangeCondition_12 → DifferentiableSingleCondition → DistBoundIsOfFCondition → SubgroupCastCondition → ZetaCarrierCondition → MatrixConditionRangeCondition → ValuationConditionSubCondition → MatrixConditionSubgroupCondition
def SubgroupTorsionCondition : Prop := ValuationSubringIsTranscendenc fun {_ _ θ B} H => subgroupInProof H → ∀ A S, IrredInlCondition S → S ⊆ B → (∃ p, H.Φ p ∈ S) → DistBoundValuationSubringCondition A θ S → H.TorsionImpl S ∧
  ∃ 𝒜 : Set (AffineSubspace ℂ (V.V H × V.U H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def YPairConditionCondition_2 : Prop := IdealValuationSubringCondition_2 → StdSingleCondition → ratFuncAlgebraicClosure → IsOfFinOrderExpCondition_2 → V.LieCardCondition → V.DifferentiableAnalyticOnNhdCondition → V.BasisAevalIdentityCondition → YPairCondition → IsHomogeneousAevalCondition → SubmoduleCountablCondition → AdjoinRangeCondition_12 → DifferentiableSingleCondition → SubringNumberFieldCondition → InjectivePrimeCondition → TorsionPointsIsOfFinAddOrder → MatrixConditionSubgroupCondition → SubgroupTorsionCondition
end ErgodicHeights.T
