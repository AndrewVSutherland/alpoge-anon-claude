import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.DepSubmoduleDep

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def PrimeDepCondition_7 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x x' x'' : submoduleInProof_6 (IhCases ι V)),
  x.eval (submoduleSubfield_13 p dep N y) = (submoduleDep_8 p dep N y x).dualAnnihilator ∧
  evalSubmoduleSubfield p dep N y x x' = finrankSubmoduleDep p dep N y x x' ∧
  0 ≤ evalSubmoduleSubfield p dep N y x x' ∧ evalSubmoduleSubfield p dep N y x x' ≤ 1 ∧
  (submoduleDep_8 p dep N y x' ≤ submoduleDep_8 p dep N y x → evalSubmoduleSubfield p dep N y x x' = 0) ∧
  evalSubmoduleSubfield p dep N y x x'' ≤ evalSubmoduleSubfield p dep N y x x' + evalSubmoduleSubfield p dep N y x' x'' ∧
  evalSubmoduleSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmoduleSubfield p dep N y x x' + evalSubmoduleSubfield p dep N y x x'' ∧
  evalSubmoduleSubfield p dep N y (x ⊔ x') x'' ≤ evalSubmoduleSubfield p dep N y x x'' + evalSubmoduleSubfield p dep N y x' x''

def PrimeDepCondition_12 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (v : V) (θ : ℝ) (x' : submoduleInProof_6 (IhCases ι V)) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep),
  ev (ResidueGeometry.PrimeFieldClosure p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N), ∃ h : F * G ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleDep_8 p dep N y x') →
  (Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N)) : ℝ) /
      Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N) ≤
    evalSubmoduleSubfield p dep N y (.atom (.t v Finset.univ θ)) x'

def PrimeDepCondition_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → WittVectorSubfieldCarrier p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) y (valuationLtOne_2 T) θ ≤ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) y' (valuationLtOne_2 T') θ

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def PrimeMvPolynomialCondition_14 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → supIdentity (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl j))) ∈
      submoduleDep p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) 1 k) ∧
  ∀ B : ProjectiveVarietiesCondition (fun _ : κ => n), supIdentity (κ := κ) (φ := Unit) (s := s) p n
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) ∈
    submoduleDep p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def PrimeDepCondition_8 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVectorSubfieldCarrier p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ submoduleDep p dep (ResidueGeometry.PrimeFieldClosure p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
          (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : WittVectorSubfieldCarrier p)) (Ξ l))
              (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → WittVectorSubfieldCarrier p,
        Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval z (Ξ l))
            (valuationLtOne_2 T) θ'

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open modularFormCard

def NumberFieldMvPolynomialCondition_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        TotalDegreeCoeffCondition k Q J ρ →
  varLocalHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def NumberFieldPrimeCondition_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → WittVectorSubfieldCarrier p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : WittVectorSubfieldCarrier p) ^ elimTraceEnd_3 (s := s) (k := k) n e pl v l *
      valuesInProof (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := ResidueGeometry.PrimeFieldClosure p)))^[n - subgroupInProof_11 ι κ Unit n s l]
        (σ (elimTraceEnd (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace PrimeDepCondition_7

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrankIdentity_37 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrankBound_78 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem valueNonneg_219 (A B : Submodule K W) : 0 ≤ finrankInProof A B := by
  have := finrankBound_78 (le_sup_right : B ≤ A ⊔ B)
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem finrankBound_84 (A B : Submodule K W) : finrankInProof A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

omit [FiniteDimensional K W] in
theorem valueEqZero_276 {A B : Submodule K W} (h : A ≤ B) : finrankInProof A B = 0 := by
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; rw [sup_eq_right.2 h, sub_self]

theorem addBound_333 (A B C : Submodule K W) : finrankInProof A C ≤ finrankInProof A B + finrankInProof B C := by
  have h1 := finrankIdentity_37 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_left)
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem addBound_271 (A B C : Submodule K W) : finrankInProof A (B ⊓ C) ≤ finrankInProof A B + finrankInProof A C := by
  have h1 := finrankIdentity_37 (A ⊔ B) (A ⊔ C)
  have h2 := finrankIdentity_37 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem addBound_399 (A A' C : Submodule K W) : finrankInProof (A ⊔ A') C ≤ finrankInProof A C + finrankInProof A' C := by
  have h1 := finrankIdentity_37 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrankBound_78 (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_right)
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof; linarith

theorem dualAnnihilatorEqFinrank (A A' : Submodule K W) :
    finrankInProof A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold ArithmeticProofFramework.PrimePowerModules.finrankInProof
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem addBound_434 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem oneBound_174 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem evalEqSubmoduleDep {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x : submoduleInProof_6 (IhCases ι V)) :
    x.eval (submoduleSubfield_13 p dep N y) = (submoduleDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊔ x'.eval (submoduleSubfield_13 p dep N y) =
      (submoduleDep_8 p dep N y x ⊓ submoduleDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊓ x'.eval (submoduleSubfield_13 p dep N y) =
      (submoduleDep_8 p dep N y x ⊔ submoduleDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end PrimeDepCondition_7

open PrimeDepCondition_7 in
theorem depX : PrimeDepCondition_7 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : submoduleInProof_6 (IhCases ι V), w.eval (submoduleSubfield_13 p dep N y) =
      (submoduleDep_8 p dep N y w).dualAnnihilator :=
    evalEqSubmoduleDep p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalSubmoduleSubfield finrankSubmoduleDep; rw [he, he, dualAnnihilatorEqFinrank]
  · exact div_nonneg (valueNonneg_219 _ _) hd
  · exact oneBound_174 (finrankBound_84 _ _) hd
  · intro h
    unfold evalSubmoduleSubfield
    rw [he, he, valueEqZero_276 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold evalSubmoduleSubfield; exact addBound_434 (addBound_333 _ _ _) hd
  · unfold evalSubmoduleSubfield
    exact addBound_434 (by
      show finrankInProof _ (x'.eval (submoduleSubfield_13 p dep N y) ⊓ x''.eval (submoduleSubfield_13 p dep N y)) ≤ _
      exact addBound_271 _ _ _) hd
  · unfold evalSubmoduleSubfield
    exact addBound_434 (by
      show finrankInProof (x.eval (submoduleSubfield_13 p dep N y) ⊔ x'.eval (submoduleSubfield_13 p dep N y)) _ ≤ _
      exact addBound_399 _ _ _) hd

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace PrimeDepCondition_12
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittVectorSubfieldCarrier p}

omit [Fintype ι] in
theorem evalLeSubmoduleDep (x : submoduleInProof_6 (IhCases ι V)) :
    x.eval (submoduleSubfield_13 p dep N y) ≤ (submoduleDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊔ x'.eval (submoduleSubfield_13 p dep N y) ≤
      (submoduleDep_8 p dep N y x ⊓ submoduleDep_8 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleSubfield_13 p dep N y) ⊓ x'.eval (submoduleSubfield_13 p dep N y) ≤
      (submoduleDep_8 p dep N y x ⊔ submoduleDep_8 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem submoduleDepLeDep (x : submoduleInProof_6 (IhCases ι V)) :
    (submoduleDep_8 p dep N y x).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype ≤
      mvPolynomialIffAeval p dep (ResidueGeometry.PrimeFieldClosure p) N (x.eval (submoduleSubfield_13 p dep N y)) := by
  have h := depIff.1 (evalLeSubmoduleDep (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleDep_8 p dep N y x).dualAnnihilator =
      natDegreeEqPolynomial p dep (ResidueGeometry.PrimeFieldClosure p) N ((submoduleDep_8 p dep N y x).map
              (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype) := by
    rw [natDegreeEqPolynomial, Submodule.comap_map_eq_of_injective (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).injective_subtype]
  rw [e, depIdentity_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem submoduleEqDep_2 (v : V) (θ : ℝ) :
    (submoduleInProof_6.atom (IhCases.t v Finset.univ θ) : submoduleInProof_6 (IhCases ι V)).eval (submoduleSubfield_13 p dep N y) =
      natDegreeEqPolynomial p dep (ResidueGeometry.PrimeFieldClosure p) N (submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (y v) (valuationLtOne_2 Finset.univ) (θ * N)) :=
  rfl

end PrimeDepCondition_12

open PrimeDepCondition_12 in
theorem depSubfield_2 : PrimeDepCondition_12 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N),
      F * Q ∈ mvPolynomialIffAeval p dep (ResidueGeometry.PrimeFieldClosure p) N (x'.eval (submoduleSubfield_13 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype) hA
    exact submoduleDepLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submoduleSubfield_13 p dep N y)) (θ := θ * N) hF hb
  rw [← submoduleEqDep_2 (N := N) (y := y) v θ] at key
  rw [evalSubmoduleSubfield]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

end

end
