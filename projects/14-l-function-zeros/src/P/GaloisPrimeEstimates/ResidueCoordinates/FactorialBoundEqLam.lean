module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Lam
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem mulIdentity_1171 {q q' : ℕ} (s : ℕ) (hq : q' = s * q) {y y' : 𝓞 L}
    (h : expIdentity_2 b q y = expIdentity_2 b q y') : expIdentity_2 b q' ((s : 𝓞 L) * y) = expIdentity_2 b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp only [expIdentity_2] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem expIdentityIdentity_26 {p q : ℕ} [NeZero p] (h : p = q) (x : expIdentity D p) :
    lieLeNorm b (expIdentity_2 b q (lieLeNorm b x)) = lieLeNorm b x := by
  subst h
  rw [zModIdentity_2]

theorem subIdentity_325 (ω : MixedSampleSpace) (m : ℕ) :
    G.submoduleInProof_125 m ω = lieLeNorm b (expIdentity_2 b (G.M (G.n - m)) (G.submoduleInProof_125 m ω)) := by
  cases m with
  | zero => exact (expIdentityIdentity_26 (by simp [BasisPrimesNeZeroData.M]) (G.Z ω)).symm
  | succ m =>
    simp only [BasisPrimesNeZeroData.submoduleInProof_125]
    rw [zModIdentity_2]

theorem subEqIco_2 (ω : MixedSampleSpace) {m : ℕ} (hm : m ≤ G.n) :
    expIdentity_2 b (G.M (G.n - m)) (G.submoduleInProof_125 m ω) =
      expIdentity_2 b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * lieLeNorm b (G.X k ω) + (G.s : 𝓞 L) ^ m * lieLeNorm b (G.Z ω)) := by
  induction m with
  | zero => simp [BasisPrimesNeZeroData.submoduleInProof_125]
  | succ m ih =>
    have ih := ih (by omega)
    have hM : G.M (G.n - (m + 1)) = G.s * G.M (G.n - m) := by
      simp only [BasisPrimesNeZeroData.M, BasisPrimesNeZeroData.s]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [BasisPrimesNeZeroData.submoduleInProof_125]
    rw [zModIdentity_2, expIdentityIdentity, mulIdentity_1171 G.s hM ih, ← expIdentityIdentity,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (lieLeNorm b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

theorem factorialBoundEqLam (ω : MixedSampleSpace) :
    G.factorialBound 0 ω = lieLeNorm b (expIdentity_2 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      lieLeNorm b (expIdentity_2 b (G.M k₁) t) = lieLeNorm b (expIdentity_2 b (G.M k₂) t) := by
    rintro k₁ k₂ rfl t
    rfl
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    simp only [BasisPrimesNeZeroData.S, BasisPrimesNeZeroData.s]
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * lieLeNorm b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * lieLeNorm b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.Z ω) := by
    simp only [Nat.sub_self, Nat.sub_zero, lam, ← Finset.range_eq_Ico, hS]
  show G.submoduleInProof_125 (G.n - 0) ω = _
  rw [Nat.sub_zero, subIdentity_325 G ω G.n, subEqIco_2 G ω le_rfl, hsum]
  exact hM (Nat.sub_self _) _

end ZeroFreeHalfPlane.Field.BasisLamTheory
