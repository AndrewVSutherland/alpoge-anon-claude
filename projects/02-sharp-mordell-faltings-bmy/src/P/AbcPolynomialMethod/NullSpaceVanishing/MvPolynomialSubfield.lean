import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple

namespace PrimeMvPolynomialCondition_14
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem mvPolynomialEval_10 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T) γ m (u i))
    {P : MvPolynomial σ (WittVectorSubfieldCarrier p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  have hprodImpl : ∀ s : Finset σ, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eqImpl (by push_cast; ring)
  have hc : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittVectorDegrees.mvPolynomialMembership _ _
  refine (hc.mul (hprodImpl a.support)).mono (SigDepTheory.monotoneDep (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem subfieldMemSubmoduleDep_16 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1) ∈
      submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (aevalIdentity p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) l) := fun l => by
    have h := depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (evalWittVector p (m + 1) ρ c) := fun c => by
    have h := mvPolynomialEval_10 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResidueGeometry.PrimeFieldClosure p)) ∈ submoduleDep p (fun _ : κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (asIdealEqP p 1 B) := by
    refine depIffSupport.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hz hA

end PrimeMvPolynomialCondition_14

theorem mvPolynomialSubfield_4 : PrimeMvPolynomialCondition_14 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact supIdentity_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supIdentity_7 (PrimeMvPolynomialCondition_14.subfieldMemSubmoduleDep_16 ρ hρ hn B)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
