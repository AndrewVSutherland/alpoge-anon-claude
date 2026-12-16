import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition2
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldWeierstrassCurveCondition
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic
import P.EllipticTranscendence.PeriodLattices.PeriodPairLattice
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldPolynomialCondition
import P.EllipticTranscendence.PeriodLattices.PeriodPair2
import P.EllipticTranscendence.IsogenyEstimates.LogConditionCondition
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof2
import P.EllipticTranscendence.IsogenyEstimates.FinrankPos
import P.EllipticTranscendence.PeriodLattices.BasisLattice
import P.EllipticTranscendence.PeriodLattices.ToAffinePoint
import P.EllipticTranscendence.PeriodLattices.PeriodPair
import P.EllipticTranscendence.PeriodLattices.PeriodPairDerivWeierstrassP
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomial
import P.EllipticTranscendence.IsogenyEstimates.FinrankFinrankPos
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth8

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G

open WeierstrassCurve.Affine

noncomputable section

def toAffinePoint_15 (σ : ℂ →+* ℂ) (l : ℂ) :
    (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point →+ (IsogenyEstimates.weierstrassCurveSubmodule (σ l)).toAffine.Point :=
  Classical.choose (IsogenyEstimates.C.submoduleToAffine ℂ ℂ σ l)

theorem injectiveInProof_78 (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (toAffinePoint_15 σ l) :=
  (Classical.choose_spec (IsogenyEstimates.C.submoduleToAffine ℂ ℂ σ l)).1

theorem existsToAffineNonsingular_3 (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Nonsingular x y) :
    ∃ h' : (IsogenyEstimates.weierstrassCurveSubmodule (σ l)).toAffine.Nonsingular (σ x) (σ y),
      toAffinePoint_15 σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (IsogenyEstimates.C.submoduleToAffine ℂ ℂ σ l)).2 x y h

def toAffinePoint_26 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) :
    (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (IsogenyEstimates.weierstrassCurveSubmodule m).toAffine.Point) h) (toAffinePoint_15 σ l P)

def toAffinePoint_19 (L : PeriodPair) (l z : ℂ) : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point :=
  IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) z

def LatticeCondition_3 (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def AlgebraicClosurePeriodPairCondition {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, IsogenyEstimates.TranscendenceMethod.SubmonoidEndWeierstrassCurve W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity (ι l')) = IsogenyEstimates.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def injectiveNeSubmatrix (A : ℝ) (B d : ℕ) : ℝ :=
  6 * IsogenyEstimates.isElliptic ^ 2 * (2 * IsogenyEstimates.isElliptic_2 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) ^ (IsogenyEstimates.k1Impl + 2)) ^ (2 * IsogenyEstimates.isElliptic_2)

def logLeSubmodule (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ IsogenyEstimates.k1Impl + C) ^ 4

def PeriodPairLatticeCondition_8 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L Ls : PeriodPair),
    IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l → IsogenyEstimates.TranscendenceMethod.lIdentity Ls (IsogenyEstimates.arrIdentity (σ l)) = IsogenyEstimates.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, LatticeCondition_3 L L' w →
    ∀ w'' : ℂ, toAffinePoint_19 Ls (σ l) w'' = toAffinePoint_15 σ l (toAffinePoint_19 L l w) →
    ∀ L'' : PeriodPair, LatticeCondition_3 Ls L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def CardMvPolynomialCondition_5 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), DiscriminantCondition N x y → DiscriminantCondition N (σ x) (σ y)

def PeriodPairIsAlgebraicCondition : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, LatticeCondition_3 L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def submonoidInProof : Prop := PeriodPairLatticeCondition_8 ∧ CardMvPolynomialCondition_5 ∧ PeriodPairIsAlgebraicCondition

def idealMvPowerSeries_3 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          toAffinePoint_26 σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        IsogenyEstimates.AddOrderOfAlgebraicClosureCondition (IsogenyEstimates.weierstrassCurveSubmodule l) N

def IntermediateFieldFiniteDimensional_17 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def IntermediateFieldPeriodPairCondition_2 : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, LatticeCondition_3 L L' w →
      JInvariantUnlikelyIntersections.P.germInProof L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          toAffinePoint_26 σ l (hF l hl) (toAffinePoint_19 L l w) ∈ AddSubgroup.zmultiples (toAffinePoint_19 L l w)

def CharZeroWeierstrassCurveCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), IsogenyEstimates.TranscendenceMethod.SubmonoidEndWeierstrassCurve W l' →
      (IsogenyEstimates.weierstrassCurveSubmodule l').c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l').Δ = algebraMap K (AlgebraicClosure K) W.j

def IntermediateFieldFiniteDimensional_11 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ IsCMImpl ((IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule (l : ℂ)).Δ) → AlgebraicClosurePeriodPairCondition (IsogenyEstimates.weierstrassCurveSubmodule l)

def NumberFieldWeierstrassCurveCondition_117 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), IsogenyEstimates.TranscendenceMethod.SubmonoidEndWeierstrassCurve W l → AlgebraicClosurePeriodPairCondition W → IsogenyEstimates.AddOrderOfAlgebraicClosureCondition W N →
      N ≤ IsogenyEstimates.TranscendenceMethod.logInProof_39 (Module.finrank ℚ K) (IsogenyEstimates.affineHeightImpl l) N ^ 90

def NumberFieldWeierstrassCurveCondition_105 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      AlgebraicClosurePeriodPairCondition W → IsogenyEstimates.AddOrderOfAlgebraicClosureCondition W N →
        (N : ℝ) ≤ 6 * IsogenyEstimates.isElliptic ^ 2 *
          (2 * IsogenyEstimates.isElliptic_2 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) ^ (IsogenyEstimates.k1Impl + 2)) ^ (2 * IsogenyEstimates.isElliptic_2)

def MvPolynomialIdealCondition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCMImpl x → DiscriminantCondition N x y →
        (N : ℝ) ≤ injectiveNeSubmatrix A B (Module.finrank ℚ F)

def IntermediateFieldFiniteDimensional_12 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ HsInProof → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → upperHalfPlaneOfComplex τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ upperHalfPlaneOfComplex ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def IntermediateFieldPeriodPairCondition : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        toAffinePoint_26 σ l (hF l hl) (toAffinePoint_19 L l w) ∈ AddSubgroup.zmultiples (toAffinePoint_19 L l w)

def SubfieldIntermediateFieldCondition_2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ subfieldInProof_4 : IntermediateField ℚ ℂ, FiniteDimensional ℚ subfieldInProof_4 → ∀ (mvPowerSeriesConstantCoeff_5 : ℂ) (b c : ℤ), mvPowerSeriesConstantCoeff_5 ∈ HsInProof →
      mvPowerSeriesConstantCoeff_5 ^ 2 + (b : ℂ) * mvPowerSeriesConstantCoeff_5 + (c : ℂ) = 0 → upperHalfPlaneOfComplex mvPowerSeriesConstantCoeff_5 ∈ subfieldInProof_4 →
      (∃ r ∈ subfieldInProof_4, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ subfieldInProof_4 : ℝ)) *
            (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) : ℝ) ^ IsogenyEstimates.k1Impl + C) ^ 4

def subgroupInProof_6 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → IsCMImpl x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ logLeSubmodule A B (Module.finrank ℚ F) C ∧ DiscriminantCondition N x x

def SubgroupCondition_7 : Prop := MvPolynomialIdealCondition → subgroupInProof_6 → JInvariantUnlikelyIntersections.IntermediateFieldFiniteDimensional_2

def SubmonoidSubgroupCondition : Prop :=
  submonoidInProof ∧ idealMvPowerSeries_3 ∧ IntermediateFieldFiniteDimensional_17 ∧ IntermediateFieldPeriodPairCondition_2 ∧ CharZeroWeierstrassCurveCondition_7 ∧ IntermediateFieldFiniteDimensional_11 ∧ NumberFieldWeierstrassCurveCondition_117 ∧ NumberFieldWeierstrassCurveCondition_105 ∧ MvPolynomialIdealCondition ∧
    IntermediateFieldFiniteDimensional_12 ∧ IntermediateFieldPeriodPairCondition ∧ SubfieldIntermediateFieldCondition_2 ∧ subgroupInProof_6 ∧ SubgroupCondition_7

def IdealConditionCondition_9 : Prop := JInvariantUnlikelyIntersections.C.EvalEvalCondition → JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition → JInvariantUnlikelyIntersections.P.IdealCondition → JInvariantUnlikelyIntersections.J.GcdCondition_2 → SubmonoidSubgroupCondition

theorem latticeCondition (L : PeriodPair) : LatticeCondition_3 L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem ringHomInProof_3 (N : ℕ) (x y : ℂ) (h : DiscriminantCondition N x y) :
    DiscriminantCondition N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem valueEqZero_1450 (σ : ℂ →+* ℂ) (l : ℂ) : toAffinePoint_15 σ l 0 = 0 := map_zero _

theorem valueNonneg_429 (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ logLeSubmodule A B d C := by
  unfold logLeSubmodule
  positivity

end

end JInvariantUnlikelyIntersections.G
