import P.SiegelModularVarieties.AnalyticDiscs.KroneckerMapFinSumFinEquiv
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev smulSmulIMulIEq := unitInterval

def MvPolynomialSubgroupCondition_16 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → ZModTailDistSigData g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def SubringMatrixCondition_3 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → ZModTailDistSigData g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def UniformBoundsCondition_3 : Prop := SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4 → SubringMatrixCondition_3
def subgroupInProof_24 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  submonoidEnd_2 h S → (∀ (f : C(smulSmulIMulIEq, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(smulSmulIMulIEq, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(smulSmulIMulIEq × smulSmulIMulIEq, d → ℂ)) (a c : C(smulSmulIMulIEq, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(smulSmulIMulIEq, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def DimEvalCondition : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → EvalGtMvPolynomialCondition P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ maximalIdealIdentity P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def IsAlgClosedCharZeroCondition_3 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), submonoidEnd_2 h S → (evalGt h b o).Finite → EvalGtMvPolynomialCondition (evalGt h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ maximalIdealIdentity (evalGt h b o) ρ, t ∉ evalGt h b ((1 - s) • o + s • o')) →
  JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q') → JoinedIn (pMemIdeal S b o' (maximalIdealIdentity (evalGt h b o) ρ)) (0, q) (0, q')
def SubgroupMvPolynomialCondition_2 : Prop := subgroupInProof_24 → DimEvalCondition → IsAlgClosedCharZeroCondition_3
def SubsemiringDepCondition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (evalGt h b o).Finite ∧ (evalGt h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → EvalGtNcardCondition h b o
def PolynomialDifferentiableCondition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (evalGt h b o).Finite) → EvalGtNcardCondition h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, EvalGtMvPolynomialCondition (evalGt h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ maximalIdealIdentity (evalGt h b o) ρ, t ∉ evalGt h b o'
def TopologicalSpaceMvPolynomial_2 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), submonoidEnd_2 h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → EvalGtNcardCondition h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q') → JoinedIn (pMemIdeal S b o' Set.univ) (0, q) (0, q')
def MvPolynomialIsPreconnectedCondition_3 : Prop := SequenceOfBlowupsCondition.MvPolynomialIsConnectedCondition → SubsemiringDepCondition → PolynomialDifferentiableCondition → IsAlgClosedCharZeroCondition_3 → TopologicalSpaceMvPolynomial_2
def MvPolynomialIsPreconnectedCondition_2 : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def TopologicalSpaceMvPolynomial_3 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), submonoidEnd_2 h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (pMemIdeal S b (x - b) Set.univ) (1, σ x) (0, q)
def SubgroupMvPolynomialCondition_5 : Prop := subgroupInProof_24 → SubsemiringDepCondition → TopologicalSpaceMvPolynomial_3
def MvPolynomialSubgroupCondition_17 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → IsPreconnected S → (∀ o, eval o D ≠ 0 → EvalGtNcardCondition h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q')
def IdealConditionCondition_2 : Prop := SequenceOfBlowupsCondition.IdealCondition → SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5 → TopologicalSpaceMvPolynomial_2 → MvPolynomialIsPreconnectedCondition_2 → TopologicalSpaceMvPolynomial_3 → MvPolynomialSubgroupCondition_17

def ComputableTrdegCondition : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → BoundCondition r k a b → BoundCondition r m a b) ∧ (BoundCondition r k a b → BoundCondition r m b c → BoundCondition r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → BoundCondition r k a b → BoundCondition r k b a) ∧ (r a b ↔ BoundCondition r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → BoundCondition r k a b → BoundCondition r' k (f a) (f b)) ∧
  (BoundCondition (BoundCondition r k) m a b → BoundCondition r (m * k) a b)
def StarRingEndNcardCondition : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → BoundCondition (MinInfDistCondition P) k a (a + x * u)
def MeasurableSpaceMeasureCondition : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → EvalGtMvPolynomialCondition P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ maximalIdealIdentity P ρ → C * Y ^ 2 ≤ k → BoundCondition (MinInfDistCondition P) k t 0
def MatrixConditionMulActionCondition : Prop := ComputableTrdegCondition → StarRingEndNcardCondition → MeasurableSpaceMeasureCondition
def MatrixCondition_3 : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F intermediateFieldInProof : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ intermediateFieldInProof, ∃ f ∈ F, BoundCondition r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ intermediateFieldInProof ∧ y ∈ intermediateFieldInProof) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | BoundCondition r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, BoundCondition r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def DetConditionSubIffCondition : Prop := ComputableTrdegCondition → MatrixCondition_3
def MvPolynomialSubgroupCondition_42 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → (evalGt h b o).Finite → (evalGt h b o).Nonempty →
  ∃ σ : ℂ × ZModTailDistSigData g e → ℂ → ZModTailDistSigData g e, let P := evalGt h b o
    let el : ℂ × ZModTailDistSigData g e → AnalyticOnNhdBallMapsToKroneckerData g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × ZModTailDistSigData g e → ℂ × ZModTailDistSigData g e → Prop := fun p q => MinInfDistCondition P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ pMemIdeal S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ InrInlCondition_2 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, inrIdentity γ p.2) (q.1, inrIdentity γ q.2)) ∧
      ∀ γ ∈ Γ, InrInlCondition_2 (el (p.1, inrIdentity γ p.2)) ((el p).map (submoduleInProof_13 γ))) ∧
    ∀ A p q, JoinedIn (pMemIdeal S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ pMemIdeal S b o A ∧ y ∈ pMemIdeal S b o A) p q
def IdealConditionMvPolynomialCondition_2 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → MvPolynomialSubgroupCondition_16 → SubringMatrixCondition_3 → MvPolynomialSubgroupCondition_42
def MvPolynomialSubgroupCondition_41 : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ) (ρ Y : ℝ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → (evalGt h b o).Finite →
  (evalGt h b o).Nonempty → EvalGtMvPolynomialCondition (evalGt h b o) ρ → 1 ≤ Y → ((evalGt h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  CardInrIdentityCondition Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : AnalyticOnNhdBallMapsToKroneckerData g) (k : ℕ), a.subalgebraSubring ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', BoundCondition InrInlCondition_2 k a a' ∧ a'.β a'.c = submoduleInProof_13 γ q.1
def MatrixConditionCondition_12 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5 → ComputableTrdegCondition → IsAlgClosedCharZeroCondition_3 → MeasurableSpaceMeasureCondition → MatrixCondition_3 → MvPolynomialSubgroupCondition_42 → MvPolynomialSubgroupCondition_41
end SiegelModularVarieties.GaloisOrbitLemmas
