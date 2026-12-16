import P.AbcPolynomialMethod.WittRootLifting.IsAlgClosedSubfieldCondition
import P.AbcPolynomialMethod.WittRootLifting.RootMembership
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem monotoneInProof_3 : Monotone (submoduleInProof_17 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => depIffSupport.2 fun d hd => (depIffSupport.1 hQ d hd).trans hab

variable (p n x) in
theorem algebraMapMemSubmodule_2 (c : K) : algebraMap K S c ∈ submoduleInProof_17 p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, depIffSupport.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [asIdealEqP]

variable (p K n x) in
theorem submoduleZeroMemMem : (1 : S) ∈ submoduleInProof_17 p K n x 0 := by
  simpa using algebraMapMemSubmodule_2 p n x (1 : K)

theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submoduleInProof_17 p K n x a)
    (hz : z ∈ submoduleInProof_17 p K n x b) : y * z ∈ submoduleInProof_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulMemDep hQ hR, by simp⟩

theorem powMemMul {a : ℝ} {y : S} (hy : y ∈ submoduleInProof_17 p K n x a) (e : ℕ) :
    y ^ e ∈ submoduleInProof_17 p K n x (e * a) := by
  induction e with
  | zero => simpa using submoduleZeroMemMem p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact mulMemAdd ih hy

theorem mulMembership_16 (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ submoduleInProof_17 p K n x k) :
    (m : S) * y ∈ submoduleInProof_17 p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem mvPolynomialMemSubmodule {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ submoduleInProof_17 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ submoduleInProof_17 p K n x k :=
  ExplicitBounds.LevelSubmoduleMonoLevelData.rootMembership _ (monotoneInProof_3 p K n x) (submoduleZeroMemMem p K n x)
    (fun _ _ _ _ => mulMemAdd) u g hg P k hP

variable (p K) in
theorem depMembership_6 (v : elimInr fun _ : η => n) :
    (MvPolynomial.X v : idealMvPowerSeries K fun _ : η => n) ∈ submoduleDep p (fun _ : η => n) K 1 (natDegreeBound p v) :=
  depIffSupport.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, asIdealEqP, Finsupp.weight_single]

variable (K x) in
theorem monomialMemPow (v : elimInr fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ submoduleInProof_17 p K n x (natDegreeBound p v) :=
  ⟨MvPolynomial.X v, depMembership_6 p K v, by simp [ev]⟩

variable (K n x) in
theorem oneMulInProof (l : η) : CoeffSubmoduleCondition_2 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact monomialMemPow K x ⟨(l, j), hj⟩

variable (K n x) in
theorem wittVector_76 (m : ℤ) : CoeffSubmoduleCondition_2 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact algebraMapMemSubmodule_2 p n x _

variable (p K n x) in
private def submoduleToAddSubgroup : WittVectorDegrees.MulCompatibleAddSubgroups S where
  F z := (submoduleInProof_17 p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using submoduleZeroMemMem p K n x
  mul ha hb := by simpa [add_div] using mulMemAdd ha hb

private theorem subIff_59 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    CoeffSubmoduleCondition_2 p K n x c a ↔ WittVectorDegrees.AnalyticAtCondition (submoduleToAddSubgroup p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem CoeffSubmoduleCondition_2.aIdentityTwoPowPos {c : ℝ} {a : WittVector p S}
    (h : 0 < n → CoeffSubmoduleCondition_2 p K n x c a) : CoeffSubmoduleCondition_2 p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem CoeffSubmoduleCondition_2.add {c : ℕ} {a b : WittVector p S} (ha : CoeffSubmoduleCondition_2 p K n x c a)
    (hb : CoeffSubmoduleCondition_2 p K n x c b) : CoeffSubmoduleCondition_2 p K n x c (a + b) :=
  .aIdentityTwoPowPos fun hn => (subIff_59 hn).2
    (((subIff_59 hn).1 ha).add ((subIff_59 hn).1 hb))

theorem CoeffSubmoduleCondition_2.existsCharZeroIsAlgClosed {c : ℕ} {a : WittVector p S} (ha : CoeffSubmoduleCondition_2 p K n x c a) :
    CoeffSubmoduleCondition_2 p K n x c (-a) :=
  .aIdentityTwoPowPos fun hn => (subIff_59 hn).2 ((subIff_59 hn).1 ha).existsCharZeroIsAlgClosed

theorem CoeffSubmoduleCondition_2.mul {c c' : ℕ} {a b : WittVector p S} (ha : CoeffSubmoduleCondition_2 p K n x c a)
    (hb : CoeffSubmoduleCondition_2 p K n x c' b) : CoeffSubmoduleCondition_2 p K n x (c + c' : ℕ) (a * b) :=
  .aIdentityTwoPowPos fun hn => (subIff_59 hn).2
    ((((subIff_59 hn).1 ha).mul ((subIff_59 hn).1 hb)).of_eqImpl (by push_cast; rfl))

theorem submoduleBound_62 {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, CoeffSubmoduleCondition_2 p K n x c (y l)) (k : ℝ) :
    submoduleInProof_17 p K n y k ≤ submoduleInProof_17 p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine mvPolynomialMemSubmodule (fun v : elimInr fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * natDegreeBound p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, natDegreeBound] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : elimInr fun _ : η' => n => (c : ℝ) * natDegreeBound p v) d =
        c * asIdealEqP p 1 d := by
      simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (depIffSupport.1 hQ d hd) c.cast_nonneg

end CharP

theorem monotoneOneMul : PrimeCharPCondition_57 := fun p _ K _ _ n _ _ _ _ x =>
  ⟨monotoneInProof_3 p K n x, submoduleZeroMemMem p K n x, fun _ _ _ _ => mulMemAdd,
    oneMulInProof K n x, wittVector_76 K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.existsCharZeroIsAlgClosed⟩,
    fun _ _ _ _ => CoeffSubmoduleCondition_2.mul, fun _ _ _ k hy => submoduleBound_62 hy k⟩

end ExplicitBounds.elimIdentity_128
