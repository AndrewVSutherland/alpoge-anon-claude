import P.MumfordTateHeights.SymplecticBlockEmbeddings.SubmoduleCompletionSubmodule
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.SymplecticEmbeddings.DynOrd

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
open PureShimura ValInvImpTheory Matrix
open PureShimura.Top (CastAddCondition SubmoduleForAllDataCondition)
open SiegelModularVarieties (idealMvPowerSeries_2)
open scoped IntermediateField
section
variable (S : EvenAevalIdentityValuationData) (D : Dt) (U₀ : CoeffConstantZeroCondition D.n) (g : ℕ)
def mulBoundSubmodule (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := valuationLePow fun h : SiegelModularVarieties.NumberFieldFinrankCondition_7 ∧ 0 < c => PureShimura.R.mulBoundInProof h.1 κ h.2
def SubmoduleSubsemiringDepCondition := valuationLePow fun h : False => SymplecticEmbeddings.countImpl h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def submoduleElim_6 (M : ℕ) := valuationLePow fun h : False => SymplecticEmbeddings.arithmeticActionLeSubalgebra (g := g) (M := M) (c := 1) (𝒯 := ∅) h.elim h.elim h.elim h.elim h.elim
def submoduleElim_3 := valuationLePow fun h : False => SymplecticEmbeddings.existsFiniteDimensionalArithmetic h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def submoduleDen := valuationLePow fun h : False => SymplecticEmbeddings.den h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def submoduleElim_5 := valuationLePow fun h : False => SymplecticEmbeddings.addSubgroupPos h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim
  h.elim h.elim h.elim g
def binaryPolynomialSubmodule := valuationLePow fun h : BinaryPolynomialImpl.SubmoduleAdjoinCondition => h g
def submoduleIdeal_2 := valuationLePow fun h => SymplecticEmbeddings.FactPrimeTwoIntroLeftTheory.existsIsIntegralCoreCondition h g
def submoduleIdeal := valuationLePow fun h : SymplecticEmbeddings.idealInProof_17 S => h D g
def submoduleBinaryPolynomial_7 := valuationLePow fun h : SymplecticEmbeddings.SubfieldCardCondition_2 => h D g
def submoduleBinaryPolynomial_6 := valuationLePow fun h => SymplecticEmbeddings.subfieldSubring_3 h D g
def submoduleBinaryPolynomial_4 := valuationLePow fun h : SymplecticEmbeddings.ContainsSpecialLinearCardCondition_2 => h D g
def submoduleBinaryPolynomial_5 := valuationLePow fun h : SymplecticEmbeddings.MvPolynomialBallCondition => h D g
def submoduleBinaryPolynomial_3 := valuationLePow fun h : SymplecticEmbeddings.IsHomogeneousAevalCondition => h D g
def binaryPolynomialPrime := valuationLePow fun h : BinaryPolynomialImpl.SubalgebraSubfieldCondition S => h D g
def binaryPolynomialPrime_4 := valuationLePow fun h => BinaryPolynomialImpl.idealMvPolynomial_6.cardIdentityEqZero h D
def binaryPolynomialPrime_2 := valuationLePow fun h : BinaryPolynomialImpl.CastGtCardCondition => h D
def binaryPolynomialPrime_3 := valuationLePow fun h : BinaryPolynomialImpl.SubfieldOverCondition => h D
def binaryPolynomialSubring_2 (l : ℕ) [Fact l.Prime] := valuationLePow fun h : False => BinaryPolynomialImpl.subringInProof_7.step1Impl h.elim h.elim h.elim D l
def binaryPolynomialSubring := valuationLePow fun h : False => BinaryPolynomialImpl.subringInProof_7.indexDistinct_6 h.elim h.elim
def fullConditionBinaryPolynomial := valuationLePow fun h : SpecialClosureComplexity.NumberFieldPrimeCondition S ∧ CastAddCondition D => GaloisRepresentations.B.hasDerivAtEqEta h.1 h.2
def binaryPolynomial_6 := valuationLePow fun h : BinaryPolynomialImpl.TorsionPointsIsOfFinAddOrder S ∧ SubmoduleForAllDataCondition D U₀ => h.1 D U₀ h.2
def binaryPolynomialMem_2 := valuationLePow fun h : BinaryPolynomialImpl.ContainsSpecialLinearNcardCondition S ∧ SubmoduleForAllDataCondition D U₀ => h.1 D U₀ h.2
def binaryPolynomialMem_4 := valuationLePow fun h : BinaryPolynomialImpl.SubmoduleValuationSubringCondition S ∧ SubmoduleForAllDataCondition D U₀ => h.1 D U₀ h.2
def binaryPolynomialMem := valuationLePow fun h : BinaryPolynomialImpl.AddSubgroupFamCondition S ∧ SubmoduleForAllDataCondition D U₀ => h.1 D U₀ h.2
def binaryPolynomialMem_3 (c₀ : ℕ) := valuationLePow fun h : BinaryPolynomialImpl.FrameConditionCondition => h D.n D.L (idealMvPowerSeries_2 g) c₀ ⟨_, D.mem⟩
end
abbrev submoduleInProof_35 (k R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A k R, P c
abbrev inlInr_2 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c

variable {x u v a b j R : ℕ}
theorem mulLePow_21 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u * v ≤ (x + 2) ^ (a + b) := pow_add (x + 2) a b ▸ Nat.mul_le_mul p q
theorem powBoundInProof_201 (p : u ≤ (x + 2) ^ a) (n : ℕ) : u ^ n ≤ (x + 2) ^ (a * n) := pow_mul (x + 2) a n ▸ Nat.pow_le_pow_left p n
theorem mvPolynomialGt_2 : x ≤ (x + 2) ^ 1 := by rw [pow_one]; omega
theorem mvPolynomialGt (a : ℕ) : a ≤ (x + 2) ^ a := (Nat.lt_pow_self (by omega)).le
theorem adjoinMembership (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u + v ≤ (x + 2) ^ (a + b + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith
theorem valuationBound_13 (p : a ≤ A j R) : a.primeFactors.card ≤ A j R := ((Finset.card_le_card fun _ h => Finset.mem_Icc.2
  ⟨Nat.pos_of_mem_primeFactors h, Nat.le_of_mem_primeFactors h⟩).trans_eq (by simp)).trans p
theorem finrankIdentity {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [IntermediateField.adjoin.finrank (h.isIntegral p).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z (p := Polynomial.X ^ n - Polynomial.C 1) (by simp [h.pow_eq_one]))
    (Polynomial.X_pow_sub_C_ne_zero p 1)).trans_eq Polynomial.natDegree_X_pow_sub_C
theorem detBound {D : Dt} (B : ContainsSpecialLinearImpl R) (s : TotalDegreeCondition D R) : (isKillingDistinct D.L ℤ).det.natAbs ≤ A 9 R := by
  have n := s.1
  have e : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => by rw [Int.abs_eq_natAbs]; exact_mod_cast s.2 i j k
  have := det_le (A := isKillingDistinct D.L ℤ) (abv := AbsoluteValue.abs) (x := (D.n * (D.n * (R * R)) : ℕ)) fun i j => by
    show |∑ a, ∑ b, D.L.c i a b * D.L.c j b a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * (R * R) : ℕ) : ℤ) fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R * R : ℕ) : ℤ) fun b _ => ?_).trans_eq
        (by simp))).trans_eq (by simp))
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (e _ _ _) (e _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at this
  exact (show _ ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n by exact_mod_cast this).trans
    (evalGtIdentity B (traceEqZero B (powIdentity_2 n)) (finrankEqSubmodule B (evalGtIdentity B (powIdentity_2 n) (evalGtIdentity B (powIdentity_2 n) (evalGtIdentity B (powIdentity_2 le_rfl) (powIdentity_2 le_rfl)))) (powIdentity_2 n)))
theorem detIdentity_3 {D : Dt} {Γ : Subring ℚ} (h : (((isKillingDistinct D.L ℤ).det.natAbs : ℕ) : ℚ)⁻¹ ∈ Γ) : (isKillingDistinct D.L ℚ)⁻¹ ∈ Γ.matrix := fun i j => by
  have e : isKillingDistinct D.L ℚ = (Int.castRingHom ℚ).mapMatrix (isKillingDistinct D.L ℤ) := by ext; simp [isKillingDistinct]
  rw [inv_def, Ring.inverse_eq_inv', e, ← RingHom.map_det, ← RingHom.map_adjugate]
  refine Γ.mul_mem ?_ (intCast_mem Γ _)
  rw [Nat.cast_natAbs] at h
  rcases abs_choice (isKillingDistinct D.L ℤ).det with o | o <;> rw [o] at h
  · exact h
  · rw [Int.cast_neg, inv_neg] at h; exact neg_mem_iff.1 h
end PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
