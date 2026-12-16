import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section depInProof_152
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → WittVectorSubfieldCarrier p)

def submoduleDep_16 : IhCases ι V → Submodule (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N)
  | .t z T θ => (submoduleDep_4 dep _ (y z) (valuationLtOne_2 T) (θ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype
  | .c ω γ => (submoduleDep_6 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype

def submoduleDep_8 : submoduleInProof_6 (IhCases ι V) → Submodule (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N)
  | .atom a => submoduleDep_16 p dep N y a
  | .sup x x' => submoduleDep_8 x ⊓ submoduleDep_8 x'
  | .inf x x' => submoduleDep_8 x ⊔ submoduleDep_8 x'

def finrankSubmoduleDep (x x' : submoduleInProof_6 (IhCases ι V)) : ℝ :=
  ((Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_8 p dep N y x') : ℝ) -
    Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_8 p dep N y x ⊓ submoduleDep_8 p dep N y x' : Submodule _ _)) /
    Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N)

def DepSubmoduleDepCondition (w : submoduleInProof_6 (IhCases ι V)) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) : Prop :=
  ∃ h : Q ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N, (⟨Q, h⟩ : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleDep_8 p dep N y w
end depInProof_152

def evalWittVector (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) :
    Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def elimTraceEnd_2 (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) :
    elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → WittVectorSubfieldCarrier p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : WittVectorSubfieldCarrier p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : WittVectorSubfieldCarrier p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : WittVectorSubfieldCarrier p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : WittVectorSubfieldCarrier p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def valuesInProof (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (v : elimInProof_6 ι s (traceEnd ι n s k)) : subgroupInProof ι κ Unit s → WittVectorSubfieldCarrier p :=
  Pt.valuationBound_3 (fun l => n - subgroupInProof_11 ι κ Unit n s l) (elimTraceEnd_2 (s := s) (k := k) n z ρ pl v)
end values

section othersInProof
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def elimTraceEnd (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def elimTraceEnd_3 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end othersInProof

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
