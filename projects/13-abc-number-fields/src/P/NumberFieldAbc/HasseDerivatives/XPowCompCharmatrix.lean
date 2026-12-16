import P.NumberFieldAbc.HasseDerivatives.ArithmeticOneCondition

section

noncomputable section
namespace Arithmetic.One
open Polynomial

namespace MapFlatMapLengthFlatMapTheory

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem polynomialCoeffSmulEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    derivativeInProof n (g.map (φ : R →+* S)) = (derivativeInProof n g).map (φ : R →+* S) := by
  ext i
  simp [derivativeInProof, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem matrixOfApplyEq_3 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    matrixNatDegree n (g.map (φ : R →+* S)) = (matrixNatDegree n g).map φ := by
  ext i j
  simp only [matrixNatDegree, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aevalIdentity_231 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem hasseDerivMapMatrixEq (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    aevalDerivative n k (g.map (φ : R →+* S)) = (aevalDerivative n k g).map (φ : R →+* S) := by
  rw [aevalDerivative, aevalDerivative, polynomialCoeffSmulEq, matrixOfApplyEq_3, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aevalIdentity_231 (φ : R →+* S) _ _

theorem succMapAppendEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    rangeCoeff_2 n (g.map (φ : R →+* S)) = (rangeCoeff_2 n g).map φ := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    simp only [rangeCoeff_2, List.map_append, List.map_map, List.map_flatMap, polynomialCoeffSmulEq, ih,
      hasseDerivMapMatrixEq]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem addEqFactorial (n : ℕ) (g : R[X]) : (rangeCoeff_2 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (rangeCoeff_2 n q).length = m := fun q => by have := ih q; omega
    simp only [rangeCoeff_2, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem polynomialMapAddEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    arithmeticOne_3 (φ ∘ t) = (arithmeticOne_3 t).map (φ : R →+* S) := by
  simp [arithmeticOne_3, Polynomial.map_add, Polynomial.map_sum]

theorem polynomialMapMulEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ := by
  have h2 : (-1) ^ d * (arithmeticOne_3 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [polynomialMapAddEq, Polynomial.map_mul, Polynomial.map_comp]
  rw [rangeCoeffSymbols, rangeCoeffSymbols, h2, polynomialMapAddEq, succMapAppendEq, succMapAppendEq, List.map_append]

theorem factorialBound_9 {d : ℕ} (t : Fin d → R) : (rangeCoeffSymbols t).length ≤
    2 * (d + 1).factorial := by
  have h1 := addEqFactorial d (arithmeticOne_3 t)
  have h2 := addEqFactorial d ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X))
  rw [rangeCoeffSymbols, List.length_append]
  omega

end MapFlatMapLengthFlatMapTheory
end Arithmetic.One

end

end

section

noncomputable section
namespace Arithmetic.One
open Polynomial

namespace XPowCompNatDegreeHasseDerivLeTheory

variable {σ : Type}

def CoeffTotalDegreeCondition (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem CoeffTotalDegreeCondition.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CoeffTotalDegreeCondition e p) (he : e ≤ e') :
    CoeffTotalDegreeCondition e' p := fun i => (h i).trans he

theorem coeffC {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CoeffTotalDegreeCondition e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem mvPolynomialInProof_427 (k : ℕ) : CoeffTotalDegreeCondition 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem CoeffTotalDegreeCondition.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCondition e p) (hq : CoeffTotalDegreeCondition e q) :
    CoeffTotalDegreeCondition e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem CoeffTotalDegreeCondition.existsCharZeroIsAlgClosed {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCondition e p) : CoeffTotalDegreeCondition e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem CoeffTotalDegreeCondition.intermediateFieldGt {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCondition e p) (hq : CoeffTotalDegreeCondition e q) :
    CoeffTotalDegreeCondition e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.existsCharZeroIsAlgClosed

theorem CoeffTotalDegreeCondition.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCondition e p)
    (hq : CoeffTotalDegreeCondition f q) :
    CoeffTotalDegreeCondition (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem sumMembership_29 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCondition e (f i)) : CoeffTotalDegreeCondition e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem cardMembership_12 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffTotalDegreeCondition e (f i)) : CoeffTotalDegreeCondition (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffC (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffTotalDegreeCondition.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffTotalDegreeCondition e p) (k : ℕ) :
    CoeffTotalDegreeCondition (k * e) (p ^ k) := by
  simpa using cardMembership_12 (Finset.range k) (fun _ => p) (fun _ _ => hp)

theorem totalDegreeLeAdd {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem totalDegreeLeMul_2 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact totalDegreeLeAdd _ _ ih hA i j

theorem charpolyInProof {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : CoeffTotalDegreeCondition (n * e) A.charpoly := by
  have hNormLeX : ∀ i j, CoeffTotalDegreeCondition e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine CoeffTotalDegreeCondition.intermediateFieldGt ?_ (coeffC (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (mvPolynomialInProof_427 (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine sumMembership_29 _ _ fun p _ => ?_
  have hp : CoeffTotalDegreeCondition (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using cardMembership_12 Finset.univ _ fun i _ => hNormLeX (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.existsCharZeroIsAlgClosed

theorem charpolyLeN {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem natDegreeBound_10 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeCondition δ g) : (derivativeInProof n g).natDegree ≤ n ∧
        CoeffTotalDegreeCondition δ (derivativeInProof n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [derivativeInProof, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem totalDegreeBound_11 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCondition δ g)
    (i j : Fin n) :
    (matrixNatDegree n g i j).totalDegree ≤ δ := by
  simp only [matrixNatDegree, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem hasseDerivInProof {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffTotalDegreeCondition δ g) (k : ℕ) :
    CoeffTotalDegreeCondition δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem natDegreeLeAdd_3 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffTotalDegreeCondition δ g) (k : ℕ) :
    (aevalDerivative n k g).natDegree ≤ n ∧ CoeffTotalDegreeCondition (n * ((n + 2) * δ)) (aevalDerivative n k g) := by
  refine ⟨charpolyLeN _, charpolyInProof _ fun i j => ?_⟩
  set M := matrixNatDegree n (derivativeInProof n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    totalDegreeBound_11 (natDegreeBound_10 hg hc).2
  have hh := hasseDerivInProof hc k
  have hdegImpl : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hdegImpl
  have := totalDegreeLeMul_2 M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem totalDegreeLeFactorial (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ rangeCoeff_2 n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    intro s hs
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := natDegreeBound_10 hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := natDegreeLeAdd_3 hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem mvPolynomialNatDegree (d : ℕ) :
    (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      CoeffTotalDegreeCondition 1 (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((mvPolynomialInProof_427 d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
  simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (mvPolynomialInProof_427 (σ := Fin d) i)

theorem mvPolynomialNatDegree_2 (d : ℕ) :
    ((-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      CoeffTotalDegreeCondition 1 ((-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : CoeffTotalDegreeCondition 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvPolynomialInProof_427 (σ := Fin d) 0
    have h1 := mvPolynomialInProof_427 (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.intermediateFieldGt h1
  have hs : CoeffTotalDegreeCondition 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvPolynomialInProof_427 (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.existsCharZeroIsAlgClosed.pow d
  have hAddNeZero_4 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (mvPolynomialNatDegree d).1 hAddNeZero_4
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [arithmeticOne_3, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (sumMembership_29 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (coeffC (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem mvPolynomialLeFactorial (d : ℕ) :
    ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [rangeCoeffSymbols, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolynomialNatDegree d).1 (mvPolynomialNatDegree d).2 f hf
  · exact totalDegreeLeFactorial d 1 _ (mvPolynomialNatDegree_2 d).1 (mvPolynomialNatDegree_2 d).2 f hf

end XPowCompNatDegreeHasseDerivLeTheory
end Arithmetic.One

end

end
