import P.PointedCurveHeights.CurvesDiscsAndForms.MarkedReduction
import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm

noncomputable section

open MvPolynomial Metric Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves
open Cone GenusImpl

section
variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

def valueImpl (p : ℕ → R) (y : R⸨X⸩) : R := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * p l

def IsPointInProof (C : MvPolynomialPolynomialConstBallData R g) (p : ℕ → R) : Prop :=
  p 0 = 1 ∧ (∀ j ∈ C.cardLeDistBound, p j = 0) ∧ ∀ a b, p a * p b = valueImpl p (C.f a * C.f b)

structure CellData (R : Type) [CommRing R] (g n : ℕ) extends MvPolynomialPolynomialConstBallData R g where
  val : Fin n → ℕ → R

abbrev CardCarrier (n : ℕ) : Type := (ℕ × ℤ) ⊕ (Fin n × ℕ)

def CardCarrier.expBound : CardCarrier n → ℤ := Sum.elim Prod.snd fun q => q.2

def rangeIccInProof (g n : ℕ) : Finset (CardCarrier n) := (GenusImpl.rangeIccInProof g).disjSum (Finset.univ ×ˢ Finset.Icc 1 (4 * g + 1))

def icc_3 (g n : ℕ) : Finset (CardCarrier n) := (GenusImpl.icc_3 g).disjSum (Finset.univ ×ˢ Finset.Icc (2 * g) (4 * g + 1))

namespace CellData
variable (M : CellData R g n)

def evalIdentity_2 : CardCarrier n → R := Sum.elim (fun p => M.c p.1 p.2) fun q => M.val q.1 q.2

def IsAdmissibleImpl : Prop := M.toMvPolynomialPolynomialConstBallData.IsAdmissibleImpl ∧ ∀ i, IsPointInProof M.toMvPolynomialPolynomialConstBallData (M.val i)

def map (ρ : R →+* R') : CellData R' g n := ⟨M.toMvPolynomialPolynomialConstBallData.map ρ, fun i => ρ ∘ M.val i⟩

def subsemiringDep (M' : CellData R g n) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  M.toMvPolynomialPolynomialConstBallData.subsemiringDep M'.toMvPolynomialPolynomialConstBallData μ Φ ∧ ∀ i j, M.val i j = valueImpl (M'.val i) (Φ (M.f j))

def OrderTacticData (μ : Rˣ) (M' : CellData R g n) : Prop := M'.cardLeDistBound = M.cardLeDistBound ∧ ∀ p, M'.evalIdentity_2 p = (μ ^ p.expBound : Rˣ) * M.evalIdentity_2 p

def notInPrime : Prop := ∃ T : R⸨X⸩, CoeffCondition_2 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ M.ring ∧ ∀ i, valueImpl (M.val i) (T ^ j) = 0

def OrderDualCondition : Prop := IsIntegrallyClosed M.ring ∧ Function.Injective M.val

def IsFormImpl (S : Finset ℕ) : Prop := M.toMvPolynomialPolynomialConstBallData.IsFormImpl S ∧ M.IsAdmissibleImpl

def SmoothMatrixMembershipCondition (S : Finset ℕ) (b : Fin (2 * g) → R) (M' : CellData R g n) : Prop := M.toMvPolynomialPolynomialConstBallData.SmoothMatrixMembershipCondition S b M'.toMvPolynomialPolynomialConstBallData ∧
  M'.IsAdmissibleImpl ∧ ∃ Φ, M.subsemiringDep M' 1 Φ ∧ Φ (M.instMulIdentityCard b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1

def CellDataCondition {ι : Type} (M' : ι → CellData R g n) : Prop := (∀ a, ∃ b, M.SmoothMatrixMembershipCondition (M' a).cardLeDistBound b (M' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : CellData L g n), (M.map ρ).SmoothMatrixMembershipCondition S b D → ∃ a, D = (M' a).map ρ

def IsAlgClosedCondition {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ (M.map ρ).OrderDualCondition

def eNNRealLeMetric (M : CellData ℂ g n) : ℝ := ∑ p ∈ rangeIccInProof g n with 0 < p.expBound, ‖M.evalIdentity_2 p‖ ^ (2 * (small g / p.expBound.toNat))

end CellData
end

def MetricDistPData : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), C.IsAdmissibleImpl →
  (∀ χ : C.ring →ₐ[R] R, ∃ p, IsPointInProof C p ∧ ∀ y, χ y = valueImpl p y.1) ∧ ∀ p, IsPointInProof C p →
    (∃ χ : C.ring →ₐ[R] R, ∀ y, χ y = valueImpl p y.1) ∧ (∀ j, valueImpl p (C.f j) = p j) ∧
    (∀ p', IsPointInProof C p' → (∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) → p' = p) ∧
    (∀ S : Subring R, (∀ j w, C.c j w ∈ S) → (∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) → ∀ j, p j ∈ S) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), IsPointInProof (C.map ρ) (ρ ∘ p) ∧ ∀ y, valueImpl (ρ ∘ p) (y.map ρ) = ρ (valueImpl p y)) ∧
    ∀ C' μ Φ, C'.IsAdmissibleImpl → C.subsemiringDep C' μ Φ → (∃! p', IsPointInProof C' p' ∧ ∀ j, p j = valueImpl p' (Φ (C.f j))) ∧
      ∀ p', IsPointInProof C' p' → (∀ j, p j = valueImpl p' (Φ (C.f j))) → ∀ y ∈ C.ring, valueImpl p y = valueImpl p' (Φ y)

def IsUnitSmallCondition_2 : Prop := (∀ (R ι : Type) [CommRing R] (g n : ℕ) (M : CellData R g n) (C' : ι → MvPolynomialPolynomialConstBallData R g), 0 < g →
    IsUnit (small g : R) → M.IsAdmissibleImpl → M.toMvPolynomialPolynomialConstBallData.CellDataCondition C' →
      ∃ p : ι → Fin n → ℕ → R, M.CellDataCondition fun a => ⟨C' a, p a⟩) ∧
  ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (g n : ℕ) (M : CellData K g n) (M' : ι → CellData K g n) (μ : Kˣ), 0 < g → IsUnit (small g : O) → M.IsAdmissibleImpl →
    M.CellDataCondition M' → (∃ a, ∀ p ∈ icc_3 g n, (μ : K) ^ p.expBound * (M' a).evalIdentity_2 p ∈ (algebraMap O K).range) →
    (∀ a, ∃ p ∈ icc_3 g n, (μ : K) ^ p.expBound * (M' a).evalIdentity_2 p ∉ algebraMap O K '' IsLocalRing.maximalIdeal O) →
      ∃ (a : ι) (D : CellData O g n), D.IsAdmissibleImpl ∧ (M' a).OrderTacticData μ (D.map (algebraMap O K)) ∧
        ¬ (D.map (IsLocalRing.residue O)).notInPrime

variable {g n : ℕ}

def IdealMvPolynomialCutMoveData (M : ℂ → CellData ℂ g n) (N : ℕ) (e : ℤ) (M' : ℂ → CellData ℂ g n) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).evalIdentity_2 p) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (M' s).cardLeDistBound = (M' 0).cardLeDistBound ∧ (M' s).IsAdmissibleImpl) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((M (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (M (s ^ N)).subsemiringDep (M' s) (s ^ e) (Φ s)

def NotInPrimeIsIntegrallyClosed {X : Type} [TopologicalSpace X] {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (M : X → CellData ℂ g n) (ψ θ : X → ℝ) : Prop :=
  ∀ σ, U.PowerSeriesCoeffCondition σ → (∃ N e M', IdealMvPolynomialCutMoveData (M ∘ σ) N e M' ∧ ¬ (M' 0).notInPrime ∧ LogCondition_2 σ ψ (-e / N) ∧
      (e = 0 → (M' 0).OrderDualCondition → LogCondition_2 σ θ 0)) ∧ (LogCondition_2 σ θ 0 → ∃ N M', IdealMvPolynomialCutMoveData (M ∘ σ) N 0 M' ∧ (M' 0).OrderDualCondition)

def IsDomainCharZeroCondition_2 : Prop := ∀ (g n : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : CellData R g n), 0 < g → M.IsAdmissibleImpl → M.SmoothImpl → Function.Injective M.val → ∃ h ≠ (0 : R), ∀ (m : ℕ) (X : Type)
    [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X m) (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) →
    (∀ x, ρ x h ≠ 0) → U.IsConnectedCondition → (∀ a, U.MvPolynomialEvalCondition_3 fun x => ρ x a) → NotInPrimeIsIntegrallyClosed U (fun x => M.map (ρ x)) ψ θ →
      ∃ A : TowerConstantsImpl X, A.PlaceIsOfFinOrderCondition U ψ ∧ A.LogConditionCondition_2 U θ

structure DenMinpolyCondition (g n : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → CardCarrier n) (cell : Fin Q.r → Finset ℕ) :
    Prop where
  box : Set.range co = rangeIccInProof g n ∧ (∀ p, Q.wt p = (co p).expBound) ∧ ∀ p, p ∈ Q.metricStrictBound ↔ co p ∈ icc_3 g n
  addLtCard : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | CardCondition_8 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ M : CellData L g n, M.IsFormImpl S₀ ∧ M.evalIdentity_2 ∘ co = x
  formsImpl : ∀ (L : Type) [Field L] [CharZero L] (M : CellData L g n), M.IsFormImpl S₀ → ∀ z,
    z ∈ Q.formsImpl (M.evalIdentity_2 ∘ co) ↔ ∃ b D, M.SmoothMatrixMembershipCondition (cell z.1) b D ∧ D.evalIdentity_2 ∘ co = z.2
  normLePadicAlgCl : ∀ (L : Type) [Field L] [CharZero L] (M : CellData L g n) S b, M.IsFormImpl S₀ → Q.SmoothMatrixMembershipCondition (M.evalIdentity_2 ∘ co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (M.evalIdentity_2 ∘ co) b) (pderiv (Sum.inr l) (Q.bindEqAdd S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : CellData R g n) S, IsUnit (small g : R) → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases → D.cardLeDistBound = cell S →
    D.IsAlgClosedCondition fun l => aeval (D.evalIdentity_2 ∘ co) (Q.δ S l)

def PrimeCharPCondition_20 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → ∀ (g n : ℕ) (S₀ : Finset ℕ), 0 < g → CardCondition_8 g S₀ →
  ∃ Q co cell, DenMinpolyCondition g n S₀ Q co cell ∧ Q.CardNatAbsCondition (G' (g + n))

def CellCondition (P : System → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → DenMinpolyCondition g n S₀ Q co cell → P Q

def CellFiniteTypeCondition : Prop := ∀ g n S₀ Q co cell, 0 < g → DenMinpolyCondition g n S₀ Q co cell → ∀ (R : Type) [CommRing R]
  [Algebra ℚ R] [Algebra.FiniteType ℚ R] (M : CellData R g n) (len m k : ℕ) (w : Fin 5 → Fin len → R) (X : Type)
  [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X k) (ρ : X → R →+* ℂ), M.IsFormImpl S₀ → 0 < m → ProdCoeSortCondition_2 Q (M.evalIdentity_2 ∘ co) w m →
  U.MvPolynomialEvalCondition → (∀ a, U.MvPolynomialEvalCondition_3 fun x => ρ x a) → NotInPrimeIsIntegrallyClosed U (fun x => M.map (ρ x))
    ((m : ℝ)⁻¹ • (expBound ρ (w 0) - expBound ρ (w 1))) (expBound ρ (w 2) - expBound ρ (w 3))

def TopologicalSpaceEvalIdentity : Prop := ∀ (g n k : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X k)
  (M : X → CellData ℂ g n) (ψ : X → ℝ), 0 < g → U.IsConnectedCondition → U.ContinuousOnClosedBallCondition ψ → (∀ p, U.MvPolynomialEvalCondition_3 fun x => (M x).evalIdentity_2 p) →
  (∀ x ∈ U.Ω, (M x).IsFormImpl S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.PowerSeriesCoeffCondition σ → ∃ N e M', IdealMvPolynomialCutMoveData (M ∘ σ) N e M' ∧ LogCondition_2 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.EffectiveFormImpl ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (M x).eNNRealLeMetric) + ε • U.α)) ∧
    (k = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, M x = D)

def CellSmallCondition : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, CardCondition_8 g S₀ → ∃ Q co cell, DenMinpolyCondition g n S₀ Q co cell ∧ Q.SpecIsPullbackCondition r ε B) →
    MarkedHeightAt g n r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def CellConditionSystemCondition : Prop := CellCondition System.ModelCondition → SystemCharZeroCondition_2 → CellFiniteTypeCondition → IsDomainCharZeroCondition_2 → TopologicalSpaceEvalIdentity →
  CellCondition System.CharZeroIsPointCondition

def ValuationConditionJumpCondition_3 : Prop := ∀ G, ValuationCondition G → SystemCondition G → ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  MarkedHeightAt g n s (1 / (s + 1)) (jump (jump G) s)

def CellConditionSystemCondition_3 : Prop := PrimeCharPCondition_20 → CellCondition System.ModelCondition → CellCondition System.SubgroupCoreConditionCondition → CellSmallCondition → ValuationConditionJumpCondition_3

def CellDataCondition_2 : Prop := ∀ (g r : ℕ) (ε B : ℝ), MarkedHeightAt g 0 r ε B → PointHeightAt g r ε B

theorem lastBGt (existsMvPolynomialAeval_3 : PrimeCharPCondition_20) (bGt : CellCondition System.ModelCondition) (zXConditionY : SystemCharZeroCondition_2) (existsSubalgebraDistCondition : CellFiniteTypeCondition)
    (towerImpl : IsDomainCharZeroCondition_2) (filterTop_2 : TopologicalSpaceEvalIdentity) (weights : CellConditionSystemCondition) (formsImpl : SystemCondition_2)
    (cellInProof_5 : CellSmallCondition) (last : CellConditionSystemCondition_3) : ValuationConditionJumpCondition_3 :=
  last existsMvPolynomialAeval_3 bGt (fun g n S Q co cell hg h => formsImpl Q (bGt g n S Q co cell hg h)
    (weights bGt zXConditionY existsSubalgebraDistCondition towerImpl filterTop_2 g n S Q co cell hg h)) cellInProof_5

end Arithmetic.MilnorWood.MarkedCurves
