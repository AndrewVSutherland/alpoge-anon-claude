import P.AbcPolynomialMethod.WittTaylorShifts.Shift

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def expInProof_29 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) :
    SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι :=
  (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def coeffInProof_4 (x : Pt p ι Ω) (v : elimInr fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def mvPolynomialElimInr_3 (T : Finset ι) (x : Pt p ι Ω) :
    SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι →ₐ[K] MvPolynomial (elimInr fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (coeffInProof_4 (m := m) x v) else X v
end Defs

def PrimeCharPCondition_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (expInProof_29 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def PrimeInjectiveCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι)) (f : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) (s :
      MvPolynomial (elimInr fun _ : ι => m + 1) Ω),
    eval (coeffInProof_4 x) s ≠ 0 →
    s * mvPolynomialElimInr_3 T x f ∈ Ideal.span (mvPolynomialElimInr_3 T x '' G) →
    ∃ s' : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι, ev K
        (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def ArithmeticConditionCondition_9 : Prop := PrimeCharPCondition_39 → PrimeInjectiveCondition_2 → ArithmeticCondition_28

end ExplicitBounds.NumberFieldAbc.GrowthSteps
