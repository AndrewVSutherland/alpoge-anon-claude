import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section valueEqZero_23
def eCImpl (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def mvPolynomialGt (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def mvPolynomialBound (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * mvPolynomialGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)
def intermediateFieldInProof_2 (k s : ℕ) : ℝ := mvPolynomialBound k s 1 * eCImpl k / (20 * (k : ℝ) ^ 2)
def intermediateFieldIoc (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * intermediateFieldInProof_2 k s
def intermediateFieldIoc_2 (k s j : ℕ) : ℝ := intermediateFieldInProof_2 k s + mvPolynomialGt k * ∑ i ∈ Finset.Ioc j s, mvPolynomialBound k s i
def maxInProof_6 (k s j : ℕ) (N : ℝ) : ℕ := ⌊mvPolynomialBound k s j * N⌋₊
def maxInProof_7 (k s j G : ℕ) : ℝ := G * (mvPolynomialBound k s j - 2 * mvPolynomialBound k s (j - 1) - 4 * intermediateFieldInProof_2 k s) - 4 * intermediateFieldInProof_2 k s
def maxIntermediateField (k s j G : ℕ) : ℝ := max 0 (maxInProof_7 k s j G)
def intermediateFieldInProof_14 (k s j : ℕ) (γ' : ℝ) : ℝ := mvPolynomialBound k s j * γ' + intermediateFieldIoc k s j + intermediateFieldInProof_2 k s
def intermediateFieldInProof_7 (k s : ℕ) : ℕ := ⌈(k : ℝ) / intermediateFieldInProof_2 k s⌉₊
def gBImpl (d n k s : ℕ) : ℕ := arithmeticConstantTuple_2 d n (intermediateFieldInProof_7 k s)
def arithmeticConstantTuple (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * eCImpl k) + 2) ^ (j + 1) / (mvPolynomialBound k s 1 * eCImpl k)
end valueEqZero_23

def traceEnd (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := gBImpl (Fintype.card ι) n k s

abbrev subgroupInProof (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) decInProof_2 (ι κ φ : Type) (s : ℕ) : DecidableEq (subgroupInProof ι κ φ s) :=
    Classical.decEq _

abbrev elimInProof_6 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def subgroupInProof_11 : subgroupInProof ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}

variable (κ)
open Classical in
def subgroupInProof_10 (i : Fin s) : Finset (subgroupInProof ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def subgroupInProof_29 : Finset (subgroupInProof ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def submoduleSubgroup_2 (i : Fin s) : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) :=
  .atom (.t (.inr (.inl i)) (subgroupInProof_10 κ i) (intermediateFieldInProof_2 k s))
def natAddZeta : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) := .atom (.t (.inl ()) (subgroupInProof_29 κ) (intermediateFieldInProof_2 k s))

variable (ι φ s k)

end subgroupElim_2

section valuationBound_9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def eisensteinSeriesUpperHalfPlane (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def elimInrSubgroup (n : ℕ) (v : elimInr (fun _ : ι => n)) : elimInr (subgroupInProof_11 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def supIdentity (p : ℕ) [Fact p.Prime] (n : ℕ) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s) :=
  rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n)
end valuationBound_9

end Arithmetic.ConstantTuple
