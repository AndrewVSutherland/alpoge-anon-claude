module
public import P.EffectiveVojtaInequality.SizeArithmetic.ArithmeticEffectiveFormCondition
import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

namespace PolynomialMvPolynomialCondition_5

def matrixNatDegree {R : Type} [Ring R] (q : Polynomial R) : Matrix (Fin q.natDegree) (Fin q.natDegree) R :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = q.natDegree then -q.coeff k else 0

theorem algebraMapEqNatDegree_2 {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (q : Polynomial R) (hq : q.Monic)
    (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (matrixNatDegree q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree, φ (matrixNatDegree q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have hNeInProof : (i : ℕ) + 1 ≠ k := by omega
      simp only [matrixNatDegree, hNeInProof, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [matrixNatDegree]
    · intro k _ hk
      have hNeInProof : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [matrixNatDegree, hNeInProof, hd]
    · simp

theorem charpolyEqZero_3 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (u : ι → K)
    (hu : u ≠ 0) (μ : K) (hM : M.mulVec u = μ • u) : M.charpoly.eval μ = 0 := by
  rw [Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, hM]
  funext x
  simp [Matrix.scalar_apply]

theorem boundedDegree_6 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound_3 P Q
  have h' : Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff P + Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff
    omega
  exact h.trans h'

theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound_2 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem boundedDegreeMvPolynomial_3 {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

theorem boundedDegree_79 {σ : Type} {n : ℕ} (q : Polynomial (MvPolynomial σ ℤ)) (hq : ∀ k, Bounded n (q.coeff k))
    (i k : Fin q.natDegree) : Bounded n (matrixNatDegree q i k) := by
  unfold matrixNatDegree
  split_ifs
  · exact boundedDegreeMvPolynomial_2 n
  · refine ⟨by rw [totalDegree_neg]; exact (hq k).1, ?_⟩
    have h := Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffIdentity (q.coeff k)
    unfold Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff at h
    rw [h]
    exact (hq k).2
  · exact boundedDegreeMvPolynomial_3 n

def matrixInProof_706 {R ι κ : Type} [Semiring R] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι × κ) (ι × κ) R :=
  fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) + if p.1 = q.1 then B p.2 q.2 else 0

def matrixInProof_820 {R ι κ : Type} [Semiring R] (A : Matrix ι ι R) (B : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  fun p q => A p.1 q.1 * B p.2 q.2

theorem matrixEqAdd_22 {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (φ : R →+* K) (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((matrixInProof_706 A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l + m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrixInProof_706, Fintype.sum_prod_type, map_add, add_mul,
    Finset.sum_add_distrib, apply_ite φ, map_zero, ite_mul, zero_mul, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e₁ : ∑ x, φ (A p.1 x) * (a x * b p.2) = (∑ x, φ (A p.1 x) * a x) * b p.2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e₂ : ∑ x, φ (B p.2 x) * (a p.1 * b x) = a p.1 * ∑ x, φ (B p.2 x) * b x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e₁, e₂, hA, hB]
  ring

theorem matrixEqMul_103 {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] (φ : R →+* K)
    (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((matrixInProof_820 A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l * m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrixInProof_820, Fintype.sum_prod_type, map_mul,
    Pi.smul_apply, smul_eq_mul]
  have e : ∑ x : ι, ∑ y : κ, φ (A p.1 x) * φ (B p.2 y) * (a x * b y) =
      (∑ x : ι, φ (A p.1 x) * a x) * ∑ y : κ, φ (B p.2 y) * b y := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, hA, hB]
  ring

end PolynomialMvPolynomialCondition_5

theorem polynomialMvPolynomial_47 : PolynomialMvPolynomialCondition_5 := by
  intro τ K _ y n V W α β hV hW hVn hToExtEqBy hα hβ
  classical
  have hpos : ∀ q : Polynomial (MvPolynomial τ ℤ), q.Monic → ∀ x : K, q.eval₂ (aeval y).toRingHom x = 0 →
      0 < q.natDegree := by
    intro q hq x hx
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [Polynomial.eq_one_of_monic_natDegree_zero hq h0] at hx
  have hd₁ := hpos V hV α hα
  have hd₂ := hpos W hW β hβ
  have hn : 1 ≤ n := hd₁.trans_le hVn.1
  have hu : (fun p : Fin V.natDegree × Fin W.natDegree => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) ≠ 0 := by
    intro h
    have := congrFun h (⟨0, hd₁⟩, ⟨0, hd₂⟩)
    simp at this
  have h₁ : ∀ i, ∑ k, (aeval y).toRingHom (PolynomialMvPolynomialCondition_5.matrixNatDegree V i k) * α ^ (k : ℕ) = α * α ^ (i : ℕ) :=
    fun i => by rw [PolynomialMvPolynomialCondition_5.algebraMapEqNatDegree_2 _ V hV α hα i, pow_succ']
  have h₂ : ∀ j, ∑ k, (aeval y).toRingHom (PolynomialMvPolynomialCondition_5.matrixNatDegree W j k) * β ^ (k : ℕ) = β * β ^ (j : ℕ) :=
    fun j => by rw [PolynomialMvPolynomialCondition_5.algebraMapEqNatDegree_2 _ W hW β hβ j, pow_succ']
  have oneLeExpExp : ∀ (M : Matrix (Fin V.natDegree × Fin W.natDegree) (Fin V.natDegree × Fin W.natDegree)
      (MvPolynomial τ ℤ)) (μ : K),
      (M.map (aeval y).toRingHom).mulVec (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) =
        μ • (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) →
      (Matrix.reindex finProdFinEquiv finProdFinEquiv M).charpoly.eval₂ (aeval y).toRingHom μ = 0 := by
    intro M μ hM
    rw [Matrix.charpoly_reindex, ← Polynomial.eval_map, ← Matrix.charpoly_map]
    exact PolynomialMvPolynomialCondition_5.charpolyEqZero_3 _ _ hu μ hM
  have hC₁ := PolynomialMvPolynomialCondition_5.boundedDegree_79 V hVn.2
  have hC₂ := PolynomialMvPolynomialCondition_5.boundedDegree_79 W hToExtEqBy.2
  have hz := PolynomialMvPolynomialCondition_5.boundedDegreeMvPolynomial_3 (σ := τ) n
  refine ⟨V.natDegree * W.natDegree,
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (PolynomialMvPolynomialCondition_5.matrixInProof_706 (PolynomialMvPolynomialCondition_5.matrixNatDegree V) (PolynomialMvPolynomialCondition_5.matrixNatDegree W)),
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (PolynomialMvPolynomialCondition_5.matrixInProof_820 (PolynomialMvPolynomialCondition_5.matrixNatDegree V) (PolynomialMvPolynomialCondition_5.matrixNatDegree W)),
    ?_, fun i j => ⟨?_, ?_⟩,
    oneLeExpExp _ _ (PolynomialMvPolynomialCondition_5.matrixEqAdd_22 _ _ _ _ _ α β h₁ h₂),
    oneLeExpExp _ _ (PolynomialMvPolynomialCondition_5.matrixEqMul_103 _ _ _ _ _ α β h₁ h₂)⟩
  · rw [pow_two]
    exact Nat.mul_le_mul hVn.1 hToExtEqBy.1
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, PolynomialMvPolynomialCondition_5.matrixInProof_706]
    refine PolynomialMvPolynomialCondition_5.boundedDegree (g := n + 1) (by omega) (PolynomialMvPolynomialCondition_5.boundedDegree_6 ?_ ?_)
    · split_ifs
      · exact hC₁ _ _
      · exact hz
    · split_ifs
      · exact hC₂ _ _
      · exact hz
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, PolynomialMvPolynomialCondition_5.matrixInProof_820]
    rw [two_mul]
    exact PolynomialMvPolynomialCondition_5.boundedDegree_3 (hC₁ _ _) (hC₂ _ _)

end Arithmetic.V.EffectiveForm.SizeCalculus
