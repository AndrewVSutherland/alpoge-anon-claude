import P.EffectiveAbelianVarieties.BoxEnumeration.Points

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix GetDMulHeightTheory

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

def degreeLeFinrank (B : ℕ) : Finset (DepSubalgebraEndDegreeDepData f) := {r ∈ piFinsetImage f (rangeImage_2 B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def symIdentity_5 (r x : DepSubalgebraEndDegreeDepData f) : DepSubalgebraEndDegreeDepData f := ∑ i, x.1 i 0 • r ^ i.1

def LowOrbitRangeActionData {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → DepSubalgebraEndDegreeDepData f) : Prop :=
  (∀ x ∈ piFinsetImage f (rangeImage_2 ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))), x = 0 ∨ x.1.det ≠ 0) ∧ #(degreeLeFinrank f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H, P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => piFinsetImage f (rangeImage_2 B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : DepSubalgebraEndDegreeDepData f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → DepSubalgebraEndDegreeDepData f) :
    Decidable (LowOrbitRangeActionData T H B κ) := by
  unfold LowOrbitRangeActionData
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (DepSubalgebraEndDegreeDepData f)) (w : ι → ℕ) (z : ι → DepSubalgebraEndDegreeDepData f)

def symIdentity_25 (k : ℕ) : ℚ := (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, symIdentity_5 r (z (j r))).1 0 0

def BelowInProof (u : DepSubalgebraEndDegreeDepData f) : Prop :=
  let a := symIdentity_25 Z w z
  let a' := symIdentity_25 Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : DepSubalgebraEndDegreeDepData f) : Decidable (BelowInProof Z w z u) := by
  unfold BelowInProof
  infer_instance

def size (x : DepSubalgebraEndDegreeDepData f) : ℕ := (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def BelowSizeCondition (δ u : DepSubalgebraEndDegreeDepData f) : Prop := BelowInProof Z w z (δ ^ ((s + 1) * (size u * ∑ i, size (z i))) * u)

instance (δ u : DepSubalgebraEndDegreeDepData f) : Decidable (BelowSizeCondition Z w z δ u) := inferInstanceAs (Decidable (BelowInProof _ _ _ _))

end

variable (f) in
def polynomialMvPolynomial_5 : ℕ := (of fun i j : Fin (s + 1) => (matrixInProof_288 f ^ (i.1 + j.1)).trace).det.num.natAbs

def belowInProof_8 (Z : Finset (DepSubalgebraEndDegreeDepData f)) (v : Fin (s + 1) → Fin (polynomialMvPolynomial_5 f + 1)) : DepSubalgebraEndDegreeDepData f :=
  let x := ∑ i, ((v i : ℕ) / polynomialMvPolynomial_5 f : ℚ) • pNeNatDegree f ^ i.1
  if BelowInProof Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def SymIdentityFinFunctionFinEquiv {n : ℕ} (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ x y : DepSubalgebraEndDegreeDepData f) : Prop :=
  ∀ r ∈ Z, (∀ i, symIdentity_5 r (κ i) = κ i) → symIdentity_5 r x * y = x * symIdentity_5 r y ∨
    BelowSizeCondition Z (fun v => finFunctionFinEquiv v) (fun v => symIdentity_5 r (belowInProof_8 Z v) - belowInProof_8 Z v) δ 1

instance {n : ℕ} (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ x y : DepSubalgebraEndDegreeDepData f) :
    Decidable (SymIdentityFinFunctionFinEquiv Z κ δ x y) := by
  unfold SymIdentityFinFunctionFinEquiv
  infer_instance

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
