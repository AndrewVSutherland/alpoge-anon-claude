import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def weierstrassCurve_5 (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def periodPairWeierstrassP_2 (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def periodPairDerivWeierstrassP (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def toAffinePoint_17 (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (periodPairWeierstrassP_2 L c z) (periodPairDerivWeierstrassP L z) then
    .some (periodPairWeierstrassP_2 L c z) (periodPairDerivWeierstrassP L z) h.2
  else 0

def addSubgroupToAffine_2 (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (toAffinePoint_17 L c W '' (L'.lattice : Set ℂ))

def ModularFormDiscriminantCondition : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def PeriodPairRiemannZetaCondition : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def PeriodPairCondition_3 : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def PeriodPairLatticeCondition_23 : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ MatrixIsSymmHermiteHermiteData L'

def U1Impl : Prop :=
  ∀ g2 continuousLinearMapInProof : ℂ, g2 ^ 3 ≠ 27 * continuousLinearMapInProof ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = continuousLinearMapInProof ∧ MatrixIsSymmHermiteHermiteData L

def PeriodPairLIdentityCondition_3 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, MatrixIsSymmHermiteHermiteData L ∧ lIdentity L (arrIdentity l) = f l

def U2Impl : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, toAffinePoint_17 L c (weierstrassCurve_5 L c) (a + b) = toAffinePoint_17 L c (weierstrassCurve_5 L c) a + toAffinePoint_17 L c (weierstrassCurve_5 L c) b) ∧
    (∀ z : ℂ, toAffinePoint_17 L c (weierstrassCurve_5 L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (toAffinePoint_17 L c (weierstrassCurve_5 L c))

def PeriodPairLatticeCondition_13 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def PeriodPairLatticeCondition_22 : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    toAffinePoint_17 L c (weierstrassCurve_5 L c) z + toAffinePoint_17 L c (weierstrassCurve_5 L c) (w - z) = toAffinePoint_17 L c (weierstrassCurve_5 L c) w

def PeriodPairWeierstrassCurveCondition : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    toAffinePoint_17 L c (weierstrassCurve_5 L c) (a + b) = toAffinePoint_17 L c (weierstrassCurve_5 L c) a + toAffinePoint_17 L c (weierstrassCurve_5 L c) b

def PeriodPairLatticeCondition_11 : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def PeriodPairLIdentityCondition_2 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), lIdentity L (arrIdentity l) = f l → L.lattice ≤ L'.lattice →
    Finite (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - arrIdentity l / 3 =
          RatFunc.eval (RingHom.id ℂ) (periodPairWeierstrassP_2 L (arrIdentity l) z) (V.submoduleZMod_4 l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)))

def PeriodPairLIdentityCondition_6 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), lIdentity L (arrIdentity l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      periodPairDerivWeierstrassP L' z = periodPairDerivWeierstrassP L z *
        RatFunc.eval (RingHom.id ℂ) (periodPairWeierstrassP_2 L (arrIdentity l) z) (ratFuncSubmodule_3 (V.submoduleZMod_4 l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l))))

def PeriodPairLIdentityCondition_4 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), lIdentity L (arrIdentity l) = f l → L.lattice ≤ L'.lattice →
    lIdentity L' (arrIdentity l) = g l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l))

def PeriodPairMatrixCondition_3 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), lIdentity L (arrIdentity l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      valuationIdentity l (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) = M.det.natAbs

def PeriodPairMatrixCondition : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def submonoidInProof_8 : Prop := PeriodPairLIdentityCondition_2 ∧ PeriodPairLIdentityCondition_6 ∧ PeriodPairLIdentityCondition_4 ∧ PeriodPairMatrixCondition_3 ∧ PeriodPairMatrixCondition

def PeriodPairLatticeCondition_24 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def PeriodPairLIdentityCondition_5 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), lIdentity L (arrIdentity l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule l).toAffine.Point,
      (∀ z : ℂ, φ (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) = toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (weierstrassCurveSubmodule l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def IsAlgebraicToAffineCondition : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (weierstrassCurveSubmodule l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def NumberFieldWeierstrassCurveCondition_18 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), SubmonoidEndWeierstrassCurve W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), lIdentity L (arrIdentity (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → AlgebraicClosureToAffineCondition W

theorem weierstrassCurveIdentity (L : PeriodPair) (l : ℂ) (h : lIdentity L (arrIdentity l) = f l) :
    weierstrassCurve_5 L (arrIdentity l) = weierstrassCurveSubmodule l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [lIdentity, f, arrIdentity, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [weierstrassCurve_5, weierstrassCurveSubmodule, arrIdentity, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end IsogenyEstimates.TranscendenceMethod.U
