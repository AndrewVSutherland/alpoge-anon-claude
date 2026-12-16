module
public import P.AbcRelativeForms.MinimalPolynomialModels.MonotoneConditionCondition
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial

def logInProof_15 (d : ℕ) : ℕ := 4 * d.factorial ^ 3

section
variable {d : ℕ}

def mvPolynomialInProof_410 (u : Fin 3) (i : Fin d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  ![X (some (i, false)), 1 - X (some (i, false)), X (some (i, true))] u

def mvPolynomialInProof_513 (b : PermEquivPermData d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  (∑ j ∈ Finset.range d.factorial, X none ^ (j * (b.algebraMapIdentity_17 : ℕ)) * mvPolynomialInProof_410 b.coord ((b.perm ^ j) b.start)) +
    if b.shift then 1 else 0

theorem aevalIdentity_695 {K : Type} [Field K] (ζ : K) (x : Fin d → K) (u : Fin 3) (i : Fin d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (mvPolynomialInProof_410 u i) =
      arithmeticSubmoduleMatrix_2 u (x i) := by
  fin_cases u <;> simp [mvPolynomialInProof_410, arithmeticSubmoduleMatrix_2]

theorem aevalIdentity_252 {K : Type} [Field K] (ζ : K) (x : Fin d → K) (b : PermEquivPermData d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (mvPolynomialInProof_513 b) =
      b.algebraMapIdentity ζ x := by
  cases h : b.shift <;> simp [mvPolynomialInProof_513, PermEquivPermData.algebraMapIdentity, h, aevalIdentity_695]

theorem mvPolynomialLeOne_24 (u : Fin 3) (i : Fin d) : (mvPolynomialInProof_410 u i).totalDegree ≤ 1 := by
  fin_cases u
  · simp [mvPolynomialInProof_410, totalDegree_X]
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · simp [mvPolynomialInProof_410, totalDegree_X]

theorem supportCoeffBound_62 (u : Fin 3) (i : Fin d) : supportCoeff (mvPolynomialInProof_410 u i) ≤ 2 := by
  have hX : ∀ v : Option (Fin d × Bool), supportCoeff (X v : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := fun v => by
    rw [X, supportCoeffLeNatAbs]; rfl
  fin_cases u
  · simp [mvPolynomialInProof_410, hX]
  · show supportCoeff (1 - X (some (i, false))) ≤ 2
    rw [sub_eq_add_neg]
    refine (supportCoeffBound_3 _ _).trans ?_
    rw [supportCoeffIdentity, supportCoeffEqOne, hX]
  · simp [mvPolynomialInProof_410, hX]

theorem mvPolynomialLeFactorial_2 (b : PermEquivPermData d) : (mvPolynomialInProof_513 b).totalDegree ≤ d.factorial ^ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)) ?_)
  · have hj' : j < d.factorial := Finset.mem_range.1 hj
    have hk : (b.algebraMapIdentity_17 : ℕ) < d.factorial := b.algebraMapIdentity_17.2
    have hjk : j * (b.algebraMapIdentity_17 : ℕ) < d.factorial * d.factorial := Nat.mul_lt_mul'' hj' hk
    refine (totalDegree_mul _ _).trans ?_
    have h1 := mvPolynomialLeOne_24 b.coord ((b.perm ^ j) b.start)
    have h2 : (X none ^ (j * (b.algebraMapIdentity_17 : ℕ)) : MvPolynomial (Option (Fin d × Bool)) ℤ).totalDegree ≤ j * (b.algebraMapIdentity_17 : ℕ) :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    rw [sq]
    omega
  · split_ifs <;> simp

theorem supportCoeffLeFactorial_3 (b : PermEquivPermData d) : supportCoeff (mvPolynomialInProof_513 b) ≤ 3 * d.factorial := by
  have hX : supportCoeff (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := by rw [X, supportCoeffLeNatAbs]; rfl
  have htermImpl : ∀ j, supportCoeff (X none ^ (j * (b.algebraMapIdentity_17 : ℕ)) * mvPolynomialInProof_410 b.coord ((b.perm ^ j) b.start)) ≤ 2 := fun j =>
    (supportCoeffBound_2 _ _).trans (by
      have := (supportCoeffBound_7 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) (j * (b.algebraMapIdentity_17 : ℕ)))
      rw [hX, one_pow] at this
      nlinarith [supportCoeffBound_62 b.coord ((b.perm ^ j) b.start)])
  have hsum : supportCoeff (∑ j ∈ Finset.range d.factorial,
      X none ^ (j * (b.algebraMapIdentity_17 : ℕ)) * mvPolynomialInProof_410 b.coord ((b.perm ^ j) b.start)) ≤ 2 * d.factorial :=
    (supportCoeffBound _ _).trans ((Finset.sum_le_sum fun j _ => htermImpl j).trans (by simp [mul_comm]))
  have hc : supportCoeff (if b.shift then (1 : MvPolynomial (Option (Fin d × Bool)) ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp [supportCoeffEqOne, supportCoeffEqZero]
  have hpos := d.factorial_pos
  refine (supportCoeffBound_3 _ _).trans ?_
  omega

theorem mulLePow_32 (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [pow_mul', sq]
  nlinarith [h2, Nat.le_mul_self n]

theorem logMvPolynomial_2 (b : PermEquivPermData d) : MatrixDerivationCondition 2 (logInProof_15 d) (mvPolynomialInProof_513 b) := by
  have hpos := d.factorial_pos
  have toIntegerInProof : d.factorial ^ 2 ≤ 4 * d.factorial ^ 3 := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d.factorial ^ 2)]
  refine ⟨(mvPolynomialLeFactorial_2 b).trans toIntegerInProof, (supportCoeffLeFactorial_3 b).trans
    ((mulLePow_32 _).trans (Nat.pow_le_pow_right (by norm_num) ?_))⟩
  unfold logInProof_15
  nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem logMvPolynomial_3 (b : PermEquivPermData d) : MatrixDerivationCondition 2 (logInProof_15 d) (mvPolynomialInProof_513 b ^ d.factorial) := by
  have hpos := d.factorial_pos
  refine ⟨(totalDegree_pow _ _).trans ?_, (supportCoeffBound_7 _ _).trans ?_⟩
  · have h := Nat.mul_le_mul_left d.factorial (mvPolynomialLeFactorial_2 b)
    unfold logInProof_15
    nlinarith [Nat.zero_le (d.factorial ^ 3)]
  · refine (Nat.pow_le_pow_left ((supportCoeffLeFactorial_3 b).trans (mulLePow_32 _)) _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold logInProof_15
    nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem MatrixDerivationCondition.monoNonneg {σ : Type} {P : MvPolynomial σ ℤ} {m n : ℕ} (h : MatrixDerivationCondition 2 m P) (hmn : m ≤ n) :
    MatrixDerivationCondition 2 n P :=
  ⟨h.1.trans hmn, h.2.trans (Nat.pow_le_pow_right (by norm_num) hmn)⟩

end

theorem monotoneCondition_4 : MonotoneCondition_2 MvPolynomialAevalCondition_19 :=
  ⟨logInProof_15, fun _ _ hG d b => ⟨mvPolynomialInProof_513 b, mvPolynomialInProof_513 b ^ d.factorial, (logMvPolynomial_2 b).monoNonneg (hG d),
    (logMvPolynomial_3 b).monoNonneg (hG d), fun K _ ζ x =>
      ⟨aevalIdentity_252 ζ x b, by rw [map_pow, aevalIdentity_252]; rfl⟩⟩⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
