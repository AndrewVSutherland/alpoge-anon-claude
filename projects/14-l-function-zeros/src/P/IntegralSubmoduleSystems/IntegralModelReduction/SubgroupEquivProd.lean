module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mEqN_15 (T : ClosedSubmoduleSystem) {m n : ℕ}
    (h : T.scale (m : ℝ) (T.o.pow Unit) = T.scale (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := SubalgebraIsFractionRingCondition.relEqENNReal_13 (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, SubalgebraIsFractionRingCondition.relEqENNReal_13 (Nat.cast_nonneg n)] at hm
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hm
  exact_mod_cast hm.symm

theorem valueNeZero_610 (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  exact hq h'

theorem valueNeZero_516 (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := valueNeZero_610 (O := O) K (q := (n : ℤ)) (by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem algebraMapInProof_2 {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have hPrimrecSuccIdentity_3 : B.T.o.pow Unit ∈ B.T.C Unit := ClosedSubmoduleSystem.hSSIdentityMem
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ hPrimrecSuccIdentity_3
  have h2 := B.scalar (κ := Unit) b hb _ hPrimrecSuccIdentity_3
  have h3 := B.scalar (κ := Unit) a ha _ (B.T.scale_mem_C (B.val b : ℝ) _ hPrimrecSuccIdentity_3)
  have hsmImpl : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.scale (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← h2, OrderIso.symm_apply_apply]
  rw [hsmImpl, ← SubmoduleSystem.Sub.hIdentity, h2', h3, SubalgebraIsFractionRingCondition.addIdentity_61] at h1
  have h4 := mEqN_15 B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by push_cast; exact h1)
  omega

theorem valuationEqOne : B.val 1 = 0 := by
  have hPrimrecSuccIdentity_3 : B.T.o.pow Unit ∈ B.T.C Unit := ClosedSubmoduleSystem.hSSIdentityMem
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ hPrimrecSuccIdentity_3
  rw [one_smul, SubmoduleSystem.Sub.matrixEqS, OrderIso.apply_symm_apply] at h
  apply mEqN_15 B.T
  rw [← h, Nat.cast_zero, ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3]

theorem mapNegNegMemEq {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.algebraMapInProof_2 hn1 hn1
    rw [neg_one_mul, neg_neg, B.valuationEqOne] at h
    omega
  rw [neg_eq_neg_one_mul, B.algebraMapInProof_2 hn1 ha, h1, zero_add]

theorem powEqE (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := valueNeZero_516 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]; exact B.valuationEqOne
  | succ e ih => rw [pow_succ, B.algebraMapInProof_2 (pow_ne_zero _ hP) hP, ih, B.hOneIdentity_6]

theorem valueEqZero_1100 {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := valueNeZero_516 𝔽 hn
  have hP : ((P : ℕ) : O) ≠ 0 := valueNeZero_516 𝔽 P.prop.ne_zero
  have hMvPolynomialIdentity_4 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (B.algebraMapInProof_8 _ hP 1).2 (by rw [B.hOneIdentity_6])
    rwa [pow_one] at h
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.algebraMapInProof_8 _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ hMvPolynomialIdentity_4)
  have h2 := (B.algebraMapInProof_8 1 one_ne_zero 1).1 (by rwa [pow_one])
  rw [B.valuationEqOne] at h2
  omega

theorem padicValNatIdentity {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  have : Fact (Nat.Prime (P : ℕ)) := ⟨P.prop⟩
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hP : ((P : ℕ) : O) ≠ 0 := valueNeZero_516 𝔽 P.prop.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, B.algebraMapInProof_2 (pow_ne_zero _ hP) (valueNeZero_516 𝔽 hm),
    B.powEqE, B.valueEqZero_1100 hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem padicValIntIdentity {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_natCast, B.padicValNatIdentity hn]
    simp [padicValInt]
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_neg, Int.cast_natCast, B.mapNegNegMemEq (valueNeZero_516 𝔽 hn), B.padicValNatIdentity hn]
    simp [padicValInt]

theorem subgroupEquivProd : B.T.SubmoduleSystemSubCondition P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (valueNeZero_610 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = toidealMvPowerSeries (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [toidealMvPowerSeries, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.padicValIntIdentity hq] at h
  exact h

end ZeroFreeHalfPlane.Field.PairCondition

namespace ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}

end ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
