import P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart

open MvPolynomial

noncomputable section
namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section PrimeCharPCondition_98
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

omit [Fact p.Prime] in
private theorem aevalIdentityEqElimInr (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aevalIdentity p (depInProof 2 (m + 1)) K l).coeff j = X ⟨(l, j), Nat.lt_succ_of_le hj⟩ := by
  simp [aevalIdentity, depInProof, hj]

omit [Fact p.Prime] in
private theorem depAevalIdentity (u : elimInr (depInProof 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ m (aevalIdentity p (depInProof 2 (m + 1)) K l) := fun j hj => by
  rw [aevalIdentityEqElimInr p K m l hj]
  convert WittVectorDegrees.mvPolynomialMembership_2 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

omit [Fact p.Prime] in
private theorem aevalIdentity_632 (u : elimInr (depInProof 2 (m + 1)) → ℤ)
    (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    WittVectorDegrees.CoeffCondition_3 (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m (aevalIdentity p (depInProof 2 (m + 1)) K l) := fun j hj => by
  rw [aevalIdentityEqElimInr p K m l hj, zero_add]
  convert WittVectorDegrees.mvPolynomialMembership_2 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

private theorem finsuppBound_23 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : elimInr (depInProof 2 (m + 1)) → ℤ)
    (hu : ∀ v : elimInr (depInProof 2 (m + 1)),
      (WittVectorDegrees.arithmeticActionImpl B' (aevalIdentity p (depInProof 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (u v))
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (arithmeticActionAevalIdentity p K m B' (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight u a :=
  WittVectorDegrees.mvPolynomialIffSupport.1 (WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 _ (fun c => WittVectorDegrees.mvPolynomialMembership u c) u _ _ _ (fun v _ => hu v)
    fun c hc => by rw [Finset.mem_singleton.1 (support_monomial_subset hc)])

private theorem arithmeticActionMembership_24 [CharP K p] (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : elimInr (depInProof 2 (m + 1)) → ℤ) (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : elimInr (depInProof 2 (m + 1))) :
    (WittVectorDegrees.arithmeticActionImpl B' (aevalIdentity p (depInProof 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (u v) := by
  have h := WittVectorDegrees.CoeffCondition_3.arithmeticActionImpl (S := idealMvPowerSeries K (depInProof 2 (m + 1))) (WittVectorDegrees.monotoneMvPolynomial u) (fun c => WittVectorDegrees.mvPolynomialMembership u c) B'
    (aevalIdentity_632 p K m u hu) v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

omit [Fact p.Prime] in
private theorem addEqFinsupp_2 (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => p ^ v.1.2) b := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem finsuppIdentity_16 {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittVectorDegrees.finsuppIdentity_2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

end PrimeCharPCondition_98

theorem elimInrFinsupp_2 : PrimeCharPCondition_98 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : elimInr (depInProof 2 (m + 1)) → ℤ) (γ : ℤ) (hu : ∀ v : elimInr (depInProof 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    finsuppBound_23 p K m B' u (fun v => by
      have h := WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl (fun c => WittVectorDegrees.mvPolynomialMembership u c) B' (depAevalIdentity p K m u γ hu) v.1.1 v.1.2
        (Nat.lt_succ_iff.mp v.2)
      rwa [← hu] at h) a b hb
  have hupImpl := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have hdownImpl := hle (fun v => -((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [WittVectorDegrees.finsuppIdentity_2 (w := fun v : elimInr (depInProof 2 (m + 1)) => p ^ v.1.2),
    WittVectorDegrees.finsuppIdentity_2 (w := fun v : elimInr (depInProof 2 (m + 1)) => p ^ v.1.2)] at hupImpl
  rw [finsuppIdentity_16, finsuppIdentity_16] at hdownImpl
  refine ⟨?_, ?_⟩
  · rw [addEqFinsupp_2, addEqFinsupp_2]
    omega
  · have hu (v : elimInr (depInProof 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := finsuppBound_23 p K m B' _ (arithmeticActionMembership_24 p K m B' _ hu) a b hb
    rw [WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2, Nat.cast_le] at h
    exact h

end Arithmetic.ChartVanishingPolynomial
