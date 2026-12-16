import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import P.ExplicitAbelianVarieties.ThetaConstants.TowerConst

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

def denseInProof_2 (g k : ℕ) : ℕ := 16 * k * denseInProof g (16 * k)

def finProdFinEquivFinFunctionFinEquiv {g r : ℕ} (b : FactorialCarrier (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

end ExplicitAbelianVarieties

end

namespace ExplicitBounds.NatRecIntEquivNatTheory.MatrixAddRightEmbeddingData

open Finset Module

def addSubgroupInProof_8 (B : ℕ) : Finset ℚ :=
  (range (2 * B + 1) ×ˢ range B).image fun z => (z.1 - B) / (z.2 + 1)

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def matrixAdjoinRoot (v : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := ∑ i, v i • (T i).map Int.cast

def piFinsetAddSubgroup (B : ℕ) : Finset (Fin n → ℚ) := Fintype.piFinset fun _ =>
  addSubgroupInProof_8 (n.factorial * (n * ((∑ i, ∑ j, ∑ k, (T i j k).natAbs) + B ^ 2) ^ 2) ^ n * B)

end ExplicitBounds.NatRecIntEquivNatTheory.MatrixAddRightEmbeddingData

section
open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix

variable {s : ℕ} (f : Fin (s + 1) → ℤ)

def matrixInProof_288 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := fun i j =>
  if j = Fin.last s then f i else if i.1 = j.1 + 1 then 1 else 0

def DepSubalgebraEndDegreeDepData : Type := Algebra.adjoin ℚ {matrixInProof_288 f}

instance : CommRing (DepSubalgebraEndDegreeDepData f) :=
  { (inferInstance : Ring (Algebra.adjoin ℚ {matrixInProof_288 f})) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2
      (Algebra.commute_of_mem_adjoin_self a.2).symm) }

instance : Algebra ℚ (DepSubalgebraEndDegreeDepData f) := inferInstanceAs (Algebra ℚ (Algebra.adjoin ℚ {matrixInProof_288 f}))

instance : DecidableEq (DepSubalgebraEndDegreeDepData f) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def pNeNatDegree : DepSubalgebraEndDegreeDepData f := ⟨matrixInProof_288 f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def piFinsetImage (Q : Finset ℚ) : Finset (DepSubalgebraEndDegreeDepData f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • pNeNatDegree f ^ i.1

def degreeLeFinrank (B : ℕ) : Finset (DepSubalgebraEndDegreeDepData f) :=
  {r ∈ piFinsetImage f (MatrixAddRightEmbeddingData.addSubgroupInProof_8 B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def symIdentity_5 (r x : DepSubalgebraEndDegreeDepData f) : DepSubalgebraEndDegreeDepData f := ∑ i, x.1 i 0 • r ^ i.1

def LowOrbitRangeActionData {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → DepSubalgebraEndDegreeDepData f) :
    Prop :=
  (∀ x ∈ piFinsetImage f (MatrixAddRightEmbeddingData.addSubgroupInProof_8 ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))),
    x = 0 ∨ x.1.det ≠ 0) ∧ #(degreeLeFinrank f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H,
        P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => piFinsetImage f (MatrixAddRightEmbeddingData.addSubgroupInProof_8 B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : DepSubalgebraEndDegreeDepData f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → DepSubalgebraEndDegreeDepData f) :
    Decidable (LowOrbitRangeActionData T H B κ) := by
  unfold LowOrbitRangeActionData
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (DepSubalgebraEndDegreeDepData f)) (w : ι → ℕ) (z : ι →
    DepSubalgebraEndDegreeDepData f)

def symIdentity_25 (k : ℕ) : ℚ :=
  (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, symIdentity_5 r (z (j r))).1 0 0

def BelowInProof (u : DepSubalgebraEndDegreeDepData f) : Prop :=
  let a := symIdentity_25 Z w z
  let a' := symIdentity_25 Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : DepSubalgebraEndDegreeDepData f) : Decidable (BelowInProof Z w z u) := by
  unfold BelowInProof
  infer_instance

def denFactorial (x : DepSubalgebraEndDegreeDepData f) : ℕ :=
  (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def BelowSizeCondition (δ u : DepSubalgebraEndDegreeDepData f) : Prop :=
  BelowInProof Z w z (δ ^ ((s + 1) * (denFactorial u * ∑ i, denFactorial (z i))) * u)

instance (δ u : DepSubalgebraEndDegreeDepData f) : Decidable (BelowSizeCondition Z w z δ u) :=
  inferInstanceAs (Decidable (BelowInProof _ _ _ _))

end

variable (f) in
def polynomialMvPolynomial_5 : ℕ :=
  (of fun i j : Fin (s + 1) => (matrixInProof_288 f ^ (i.1 + j.1)).trace).det.num.natAbs

def belowInProof_8 (Z : Finset (DepSubalgebraEndDegreeDepData f)) (v : Fin (s + 1) → Fin (polynomialMvPolynomial_5 f + 1)) : DepSubalgebraEndDegreeDepData f :=
  let x := ∑ i, ((v i : ℕ) / polynomialMvPolynomial_5 f : ℚ) • pNeNatDegree f ^ i.1
  if BelowInProof Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def SymIdentityFinFunctionFinEquiv {n : ℕ} (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ x y : DepSubalgebraEndDegreeDepData f) : Prop :=
  ∀ r ∈ Z, (∀ i, symIdentity_5 r (κ i) = κ i) → symIdentity_5 r x * y = x * symIdentity_5 r y ∨
    BelowSizeCondition Z (fun v => finFunctionFinEquiv v) (fun v =>
      symIdentity_5 r (belowInProof_8 Z v) - belowInProof_8 Z v) δ 1

instance {n : ℕ} (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ x y : DepSubalgebraEndDegreeDepData f) :
    Decidable (SymIdentityFinFunctionFinEquiv Z κ δ x y) := by
  unfold SymIdentityFinFunctionFinEquiv
  infer_instance

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

end

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix QExpansionSystems

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def rangeCard {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ :=
  (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def RealZMODCondition (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop :=
  ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (RealZMODCondition q x y) := by
  unfold RealZMODCondition
  infer_instance

variable {M : ℕ} (ζ : R) (y : FactorialCarrier (Fin g) M → R)

def evalIdentity_2 (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with RealZMODCondition M (l + u) (valuationInteger r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((valuationInteger r).1 ⬝ᵥ q' -
    (valuationInteger r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def piFinsetIcc {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → FactorialCarrier (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (valuationInteger (μ j)).1 i) ∧ ∀ i i', ∑ j,
      (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (valuationInteger (μ j)).2) % M ^ 2).toNat)

def FactorialIooCondition : Prop :=
  let D := systemInProof (factorialInProof_107 g M)
  let mvPolynomialIffEval := piFinsetIcc (g := g) (M := M) (D := D) (t := factorialInProof_107 g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : FactorialCarrier (Fin g) 4, ∃ b, RealZMODCondition (M / 2) (valuationInteger b) ((M / 4) • valuationInteger a) ∧
      y b ≠ 0) ∧
      rangeCard (fun o : Option _ => o.elim (fun μ => ∏ j,
        ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) mvPolynomialIffEval) =
        rangeCard mvPolynomialIffEval

instance : Decidable (FactorialIooCondition ζ y) := by
  unfold FactorialIooCondition
  infer_instance

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

end
