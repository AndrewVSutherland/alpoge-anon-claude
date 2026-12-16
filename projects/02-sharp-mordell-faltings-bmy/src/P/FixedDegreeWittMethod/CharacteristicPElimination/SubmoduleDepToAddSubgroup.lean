module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

def submoduleDepToAddSubgroup_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WittVectorDegrees.MulCompatibleAddSubgroups (MatrixCoeffCarrier K n ι) where
  F x := (submoduleDep p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : MatrixCoeffCarrier K n ι) ∈ submoduleDep p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ submoduleDep p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulMemDep ha hb

theorem wittVector_93 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WittVectorDegrees.AnalyticAtCondition Φ 1 m D) : WittVectorDegrees.AnalyticAtCondition Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittVectorDegrees.AnalyticAtCondition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittVectorDegrees.AnalyticAtCondition.lamWittVector h0
  have hs : WittVectorDegrees.AnalyticAtCondition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.existsCharZeroIsAlgClosed
  have hneg : WittVectorDegrees.AnalyticAtCondition Φ 0 m (-1 : WittVector p S) := (WittVectorDegrees.AnalyticAtCondition.ackMembership (Φ := Φ) (m := m)).existsCharZeroIsAlgClosed
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eqImpl (by omega)

theorem castPosOut_2 : PrimeCharPCondition_51 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have valuationSubringInProof_116 : WittVectorDegrees.AnalyticAtCondition (submoduleDepToAddSubgroup_2 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ submoduleDep p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := wittVector_93 n valuationSubringInProof_116
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittVector_15 n D).coeff j ∈
      submoduleDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.existsCharZeroIsAlgClosed j (by omega)
    change (-wittVector_15 n D).coeff j ∈
      submoduleDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end Arithmetic.WittVectorMethod.CharPElimination
