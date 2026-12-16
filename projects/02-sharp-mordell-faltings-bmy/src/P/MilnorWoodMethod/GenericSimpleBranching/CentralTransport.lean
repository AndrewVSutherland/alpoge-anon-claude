import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm2
import P.MilnorWoodMethod.HurwitzSystems.TopologicalSpaceIsPreconnected
import P.MilnorWoodMethod.LaurentPlaneModels.Frames

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (MvPolynomialPolynomialConstBallData CoeffCondition_2)
open PointedCurveAlgebra (existsMvPolynomialAeval_2 OrderEncardCondition IsCompositumAlgebraMapCondition BijectiveOfRealCondition pts CoeffConditionCondition shift arithmeticInProof_45 AddSubmonoidIsOpenIsOpenAnalyticOn)

def ShiftValueCondition {g n k d : ℕ} (M : CellData ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : TopologicalSpaceCarrier k d n) : Prop :=
  (∀ φ f : M.ring, φ.1 = shift M.toMvPolynomialPolynomialConstBallData k a → f.1 = shift M.toMvPolynomialPolynomialConstBallData (k + 1) a' → CoeffConditionCondition φ f u.1) ∧
    ∀ i, u.2 i = (valueImpl (M.val i) (shift M.toMvPolynomialPolynomialConstBallData k a), valueImpl (M.val i) (shift M.toMvPolynomialPolynomialConstBallData (k + 1) a'))

def MvPolynomialAevalCondition_43 : Prop := ∀ k : ℕ, 0 < k → ∃ Θ : MvPolynomial (Option (CardZModCondition k)) ℤ, ∀ (d : ℕ) (u : ComputableIrreducibleCondition k d) (T : ℂ),
  MvPolynomial.aeval (fun o : Option (CardZModCondition k) => o.elim T u.1) Θ ≠ 0 ↔ (u.F T).Separable

def SubalgebraIsAdmissibleCondition_2 : Prop := ∀ (g n k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (M : P → CellData ℂ g n)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (M p).IsAdmissibleImpl ∧ (M p).cardLeDistBound = G) → (∀ q, (fun p => (M p).evalIdentity_2 q) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ (u : P → TopologicalSpaceCarrier k d n) (θ : S) (τ : Fin n → S), (∀ i, (fun p => (u p).1.1 i) ∈ S) ∧
    (∀ i, (fun p => (u p).1.2 i) ∈ S) ∧ (∀ i, (fun p => ((u p).2 i).1) ∈ S ∧ (fun p => ((u p).2 i).2) ∈ S) ∧ ∀ p,
      (∀ v, ShiftValueCondition (M p) (a p) (a' p) v ↔ v = u p) ∧ (θ.1 p ≠ 0 ↔ (u p).ValuationCondition) ∧
      ∀ i, ((u p).1.F ((u p).2 i).1).IsRoot ((u p).2 i).2 ∧ ((τ i).1 p ≠ 0 ↔ ((u p).1.F ((u p).2 i).1).Separable)

def SubalgebraIsIntegrallyClosed_3 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A), BijectiveOfRealCondition φ b → IsIntegrallyClosed A →
  (∀ l : List (A →ₐ[ℂ] ℂ), Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = l.length) ∧
    ∀ β, (pts φ β).ncard < k → ∃ x : A →ₐ[ℂ] ℂ, φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2

def IsAdmissibleIsIntegrallyClosed_3 : Prop := ∀ (g k : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g) (x : C.ring →ₐ[ℂ] ℂ) (f : C.ring), C.IsAdmissibleImpl →
  IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k → CoeffCondition_2 (k + 1) f.1 →
    ∃ φ : C.ring, CoeffCondition_2 k φ.1 ∧ k ≤ (pts φ (x φ)).ncard ∧ InjOn (fun y => y f) (pts φ (x φ))

def EvenLatticeCondition : Prop := ∀ (g k : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g), C.IsAdmissibleImpl → 2 * g + 2 ≤ k →
  (∀ x x' : C.ring →ₐ[ℂ] ℂ, (∀ (j : Fin k) (y : C.ring), y.1 = C.f j → x y = x' y) → x = x') ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (Z : Set (C.ring →ₐ[ℂ] ℂ)), IsCompositumAlgebraMapCondition C.ring B → Z.Finite →
    ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
      φ.1 = shift C k a → InjOn (fun x => x φ) (arithmeticInProof_45 C.ring B ∪ Z)

def IsAdmissibleMvPolynomialCondition_2 : Prop := ∀ (g n k d : ℕ) (M : CellData ℂ g n) (a' : Fin (k + 1) → ℂ), M.IsAdmissibleImpl → 2 * g + 6 ≤ k →
  d + 1 = 2 * g + k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : TopologicalSpaceCarrier k d n),
    MvPolynomial.eval a Q ≠ 0 → ShiftValueCondition M a a' u → u.CharZeroIntermediateFieldCondition ∧ (u.SubMatrixLowRelEqCases ↔ M.OrderDualCondition) ∧ (M.OrderDualCondition → u.ValuationCondition)

def IsAdmissibleMvPolynomialCondition : Prop := ∀ (g n k d : ℕ) (M : ℂ → CellData ℂ g n), 0 < g → 2 * g + 2 ≤ k → d + 1 = 2 * g + k → (M 0).IsAdmissibleImpl →
  ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : ℂ → TopologicalSpaceCarrier k d n), MvPolynomial.eval a Q ≠ 0 →
    AddSubmonoidIsOpenIsOpenAnalyticOn (fun s => (M s).toMvPolynomialPolynomialConstBallData) a (fun s => (u s).1) → ShiftValueCondition (M 0) a 0 (u 0) → TopologicalSpaceCarrier.TopologicalSpaceCondition u → (M 0).notInPrime

def MatrixCondition_5 : Prop := ∀ (k d n : ℕ) (κ : ℂˣ) (u : TopologicalSpaceCarrier k d n), 0 < k → ((u.evalIff κ).SubMatrixLowRelEqCases ↔ u.SubMatrixLowRelEqCases) ∧
  ((u.evalIff κ).ValuationCondition ↔ u.ValuationCondition) ∧ ∀ (g : ℕ) (M M' : CellData ℂ g n) Φ a a' b b', 2 * g ≤ k → M.IsAdmissibleImpl → M'.IsAdmissibleImpl →
    M.subsemiringDep M' κ⁻¹ Φ → (M.OrderDualCondition ↔ M'.OrderDualCondition) ∧ (Φ (shift M.toMvPolynomialPolynomialConstBallData k a) = (κ : ℂ) ^ k • shift M'.toMvPolynomialPolynomialConstBallData k b →
      Φ (shift M.toMvPolynomialPolynomialConstBallData (k + 1) a') = (κ : ℂ) ^ (k + 1) • shift M'.toMvPolynomialPolynomialConstBallData (k + 1) b' → ShiftValueCondition M' b b' u →
        ShiftValueCondition M a a' (u.evalIff κ))

def SublatticeMemMemIsComplData : Prop := ∀ (g n k d : ℕ) (M : ℂ → CellData ℂ g n) (r : ℝ) (z w : Fin n → ℂ → ℂ), 0 < g → 0 < r →
  2 * g + 6 ≤ k → d + 1 = 2 * g + k → (∀ p, DifferentiableOn ℂ (fun s => (M s).evalIdentity_2 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M s).cardLeDistBound = (M 0).cardLeDistBound ∧ (M s).IsAdmissibleImpl) → ¬ (M 0).notInPrime →
  (∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).OrderDualCondition ∧ Function.Injective fun i => w i s) → ∃ (a : Fin k → ℂ) (u : ℂ → TopologicalSpaceCarrier k d n),
    AnalyticAt ℂ u 0 ∧ (u 0).CharZeroIntermediateFieldCondition ∧ ¬ TopologicalSpaceCarrier.TopologicalSpaceCondition u ∧ ((u 0).SubMatrixLowRelEqCases ↔ (M 0).OrderDualCondition) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ShiftValueCondition (M s) a 0 (u s) ∧ (u s).ValuationCondition ∧ ∀ i j, i ≠ j →
        (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1)

def NotInPrimeIsAdmissibleCondition : Prop := ∀ (g n k d N : ℕ) (e : ℤ) (M M' : ℂ → CellData ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
  (y : ℂ → TopologicalSpaceCarrier k d n), 0 < g → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → IdealMvPolynomialCutMoveData M N e M' → ¬ (M' 0).notInPrime →
  (∀ i, MeromorphicAt (fun s => ((y s).2 i).1) 0 ∧ MeromorphicAt (fun s => ((y s).2 i).2) 0) →
  (∀ s, (M s).IsAdmissibleImpl ∧ ShiftValueCondition (M s) a a' (y s) ∧ (y s).ValuationCondition ∧ Function.Injective fun i => ((y s).2 i).2) →
    ∃ u, TopologicalSpaceCarrier.IdealMvPolynomialCutMoveData y N (-e) u ∧ ((u 0).SubMatrixLowRelEqCases ↔ (M' 0).OrderDualCondition)

def IsDomainCharZeroCondition_8 : Prop := ∀ (g n k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : CellData R g n), M.IsAdmissibleImpl → M.SmoothImpl → Function.Injective M.val → 2 * g + 6 ≤ k → d + 1 = 2 * g + k →
  ∃ (a : Fin k → ℤ) (a' : Fin (k + 1) → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ) (u : TopologicalSpaceCarrier k d n), ρ h ≠ 0 →
    ShiftValueCondition (M.map ρ) (fun j => a j) (fun j => a' j) u → u.ValuationCondition ∧ Function.Injective fun i => (u.2 i).2

structure DegreeMvPolynomialCondition : Prop where
  leadingInProof : PointedCurveAlgebra.CardInjectiveSupportMonomialPrimes
  arithmeticCondition_3 : PointedCurveAlgebra.IsAdmissibleSubalgebraCondition
  leadingInProof_2 : PointedCurveAlgebra.SubalgebraCoeffConditionCondition
  arithmeticCondition_6 : PointedCurveAlgebra.SubalgebraCoeffConditionCondition_2
  arithmeticCondition_16 : PointedCurveAlgebra.IsAdmissibleCoeffConditionCondition_2
  arithmeticCondition_11 : PointedCurveAlgebra.SubalgebraIsAdmissibleCondition
  toAlgebraSubtype : PointedCurveAlgebra.ModelRedGradeData
  leadingInProof_3 : PointedCurveAlgebra.SubalgebraCoeffConditionCondition_3
  arithmeticCondition_9 : PointedCurveAlgebra.SubalgebraIsIntegrallyClosed_2
  avoid : PointedCurveAlgebra.MvPolynomialTotalDegreeCondition_8
  arithmeticCondition_25 : PointedCurveAlgebra.IsAdmissibleIsIntegrallyClosed_2
  differentiableOnIdentity_2 : PointedCurveAlgebra.IsCompactIndLinearIndependentYData
  constantInProof : GenusImpl.IsAdmissibleNotInPrimeCondition
  points : MetricDistPData

def ArithmeticGeneratorsCondition_34 : Prop := DegreeMvPolynomialCondition → MvPolynomialAevalCondition_43 → SubalgebraIsAdmissibleCondition_2

def ArithmeticGeneratorsCondition_13 : Prop := DegreeMvPolynomialCondition → SubalgebraIsIntegrallyClosed_3 → IsAdmissibleIsIntegrallyClosed_3

def ArithmeticCondition_109 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition

def ArithmeticGeneratorsCondition_7 : Prop := DegreeMvPolynomialCondition → SubalgebraIsAdmissibleCondition_2 → IsAdmissibleIsIntegrallyClosed_3 → EvenLatticeCondition → IsAdmissibleMvPolynomialCondition_2

def ArithmeticGeneratorsCondition_31 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → IsAdmissibleMvPolynomialCondition

def LamCondition_3 : Prop := DegreeMvPolynomialCondition → MatrixCondition_5

def ArithmeticGeneratorsCondition_22 : Prop := DegreeMvPolynomialCondition → SubalgebraIsAdmissibleCondition_2 → EvenLatticeCondition → IsAdmissibleMvPolynomialCondition_2 → IsAdmissibleMvPolynomialCondition → SublatticeMemMemIsComplData

def ArithmeticCondition_152 : Prop := DegreeMvPolynomialCondition → SubalgebraIsAdmissibleCondition_2 → MatrixCondition_5 → SublatticeMemMemIsComplData → NotInPrimeIsAdmissibleCondition

def ArithmeticCondition_142 : Prop := DegreeMvPolynomialCondition → MvPolynomialAevalCondition_43 → SubalgebraIsAdmissibleCondition_2 → EvenLatticeCondition → IsAdmissibleMvPolynomialCondition_2 → IsDomainCharZeroCondition_8

def ArithmeticCondition_172 : Prop := ModelCondition → TopologicalSpaceMeromorphicAt → DegreeMvPolynomialCondition → SubalgebraIsAdmissibleCondition_2 → NotInPrimeIsAdmissibleCondition → IsDomainCharZeroCondition_8 → TopologicalSpaceIsPreconnected → IsDomainCharZeroCondition_2

structure BirationalData : Prop where
  centralInProof_4 : MvPolynomialAevalCondition_43
  finrankEqA : SubalgebraIsIntegrallyClosed_3
  centralInProof_3 : ArithmeticGeneratorsCondition_34
  centralInProof_2 : ArithmeticGeneratorsCondition_13
  mvPolynomialInProof_17 : ArithmeticCondition_109
  centralInProof : ArithmeticGeneratorsCondition_7
  centralInProof_5 : ArithmeticGeneratorsCondition_31
  transport : LamCondition_3
  central : ArithmeticGeneratorsCondition_22
  arithmeticCondition_28 : ArithmeticCondition_152
  arithmeticCondition_30 : ArithmeticCondition_142
  filterTop : ArithmeticCondition_172

theorem BirationalData.top (s : BirationalData) (l : ModelCondition) (a : TopologicalSpaceMeromorphicAt) (e : DegreeMvPolynomialCondition) (t : TopologicalSpaceIsPreconnected) :
    IsDomainCharZeroCondition_2 := by
  have centralInProof_3 := s.centralInProof_3 e s.centralInProof_4
  have centralInProof_2 := s.centralInProof_2 e s.finrankEqA
  have mvPolynomialInProof_17 := s.mvPolynomialInProof_17 e
  have centralInProof := s.centralInProof e centralInProof_3 centralInProof_2 mvPolynomialInProof_17
  have centralInProof_5 := s.centralInProof_5 e mvPolynomialInProof_17
  have transport := s.transport e
  have central := s.central e centralInProof_3 mvPolynomialInProof_17 centralInProof centralInProof_5
  have arithmeticCondition_28 := s.arithmeticCondition_28 e centralInProof_3 transport central
  have arithmeticCondition_30 := s.arithmeticCondition_30 e s.centralInProof_4 centralInProof_3 mvPolynomialInProof_17 centralInProof
  have filterTop := s.filterTop l a e centralInProof_3 arithmeticCondition_28 arithmeticCondition_30 t
  exact filterTop

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
