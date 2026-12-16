module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

def mvPolynomialDvdAeval (b : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  aeval fun i => X i + C (b i) * X 0

theorem addIdentity_518 (b : Fin (n + 1) → k) (i : Fin (n + 1)) : mvPolynomialDvdAeval b (X i) = X i + C (b i) * X 0 :=
  aeval_X _ _

theorem algHomIdentity {b c : Fin (n + 1) → k} (h : ∀ i, b i + c i * (1 + b 0) = 0) :
    (mvPolynomialDvdAeval b).comp (mvPolynomialDvdAeval c) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  have hb : b i = -(c i * (1 + b 0)) := eq_neg_of_add_eq_zero_left (h i)
  simp only [AlgHom.comp_apply, addIdentity_518, map_add, map_mul, AlgHom.id_apply, algHom_C, hb, map_neg, map_one,
    MvPolynomial.algebraMap_eq]
  ring

def zMod_26 (b c : Fin (n + 1) → k) (hbc : ∀ i, b i + c i * (1 + b 0) = 0)
    (hcb : ∀ i, c i + b i * (1 + c 0) = 0) :
    MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  AlgEquiv.ofAlgHom (mvPolynomialDvdAeval b) (mvPolynomialDvdAeval c) (algHomIdentity hbc) (algHomIdentity hcb)

theorem mvPolynomialIsHomogeneous_11 {φ : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hφ : φ.IsHomogeneous m)
    (b : Fin (n + 1) → k) : (mvPolynomialDvdAeval b φ).IsHomogeneous m := by
  have h := hφ.aeval _ fun i => (isHomogeneous_X k i).add (isHomogeneous_C_mul_X (b i) 0)
  rw [one_mul] at h
  exact h

theorem totalDegreeBound_52 (b : Fin (n + 1) → k) (Q : MvPolynomial (Fin (n + 1)) k) :
    (mvPolynomialDvdAeval b Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent Q]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (mvPolynomialIsHomogeneous_11 (homogeneousComponent_isHomogeneous i Q) b).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem mvPolynomialIdentity_80 (b x : Fin (n + 1) → k) (Q : MvPolynomial (Fin (n + 1)) k) :
    eval x (mvPolynomialDvdAeval b Q) = eval (fun i => x i + b i * x 0) Q := by
  have h : (eval x).comp (mvPolynomialDvdAeval b).toRingHom = eval fun i => x i + b i * x 0 := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [mvPolynomialDvdAeval]
    · intro i; simp [mvPolynomialDvdAeval, mul_comm]
  exact RingHom.congr_fun h Q

theorem coeffEqEval_8 {G : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hG : G.IsHomogeneous d) :
    G.coeff (Finsupp.single 0 d) = eval (Pi.single (0 : Fin (n + 1)) (1 : k)) G := by
  classical
  conv_rhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single 0 d)]
  · rw [eval_monomial, Finsupp.prod_single_index (by simp)]
    simp
  · intro s hs hNeInProof
    rw [eval_monomial]
    obtain ⟨i, hi0Impl, hsi⟩ : ∃ i, i ≠ 0 ∧ s i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hs0 : s = Finsupp.single 0 (s 0) := by
        ext j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Ne.symm hj, hcon j hj]
      have hdegImpl : s.degree = d := by
        by_contra hne'
        exact mem_support_iff.mp hs (hG.coeff_eq_zero hne')
      rw [hs0, Finsupp.degree_single] at hdegImpl
      exact hNeInProof (hs0.trans (by rw [hdegImpl]))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsi) ?_)
    simp [hi0Impl, hsi]
  · intro h
    rw [notMem_support_iff.mp h, monomial_zero, map_zero]

theorem totalDegreeHomogeneousComponent : InfiniteMvPolynomialCondition_5 := by
  intro k _ _ n P hP
  classical
  set d := P.totalDegree with hd
  have hH : homogeneousComponent d P ≠ 0 := by
    obtain ⟨s, hs, hsdImpl⟩ := Finset.exists_mem_eq_sup P.support
      (Finset.nonempty_iff_ne_empty.mpr ((support_eq_empty).not.mpr hP)) fun s => s.sum fun _ e => e
    intro h0
    have hc := congrArg (fun p => p.coeff s) h0
    have hDegreeIdentity : s.degree = d := by
      rw [hd, totalDegree, hsdImpl]
      rfl
    simp only [coeff_homogeneousComponent, hDegreeIdentity, ite_true] at hc
    rw [AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → k, eval a (X 0 * homogeneousComponent d P) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero (X_ne_zero 0) hH (MvPolynomial.funext fun x => by simpa using hcon x)
  rw [map_mul, eval_X] at ha
  have ha0 : a 0 ≠ 0 := left_ne_zero_of_mul ha
  have haHImpl : eval a (homogeneousComponent d P) ≠ 0 := right_ne_zero_of_mul ha
  set b : Fin (n + 1) → k := fun i => a i - (Pi.single 0 1 : Fin (n + 1) → k) i with hb
  set c : Fin (n + 1) → k := fun i => -b i / a 0 with hc
  have hb0Impl : 1 + b 0 = a 0 := by simp [hb]
  have hbc : ∀ i, b i + c i * (1 + b 0) = 0 := by
    intro i; rw [hb0Impl, hc]; field_simp; ring
  have hcb : ∀ i, c i + b i * (1 + c 0) = 0 := by
    intro i
    have hAlgebraMapNeMapNeZero : b 0 = a 0 - 1 := by linear_combination hb0Impl
    simp only [hc]
    rw [hAlgebraMapNeMapNeZero]
    field_simp
    ring
  refine ⟨zMod_26 b c hbc hcb, fun Q => ?_, ?_⟩
  · change (mvPolynomialDvdAeval b Q).totalDegree = Q.totalDegree
    apply le_antisymm (totalDegreeBound_52 b Q)
    calc Q.totalDegree = (mvPolynomialDvdAeval c (mvPolynomialDvdAeval b Q)).totalDegree := by
          rw [← AlgHom.comp_apply, algHomIdentity hcb, AlgHom.id_apply]
      _ ≤ (mvPolynomialDvdAeval b Q).totalDegree := totalDegreeBound_52 c _
  · change (mvPolynomialDvdAeval b P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0
    rw [← hd]
    have hsum : (mvPolynomialDvdAeval b P).coeff (Finsupp.single 0 d) =
        (mvPolynomialDvdAeval b (homogeneousComponent d P)).coeff (Finsupp.single 0 d) := by
      conv_lhs => rw [← sum_homogeneousComponent P]
      rw [map_sum, coeff_sum, Finset.sum_eq_single d]
      · intro i _ hidImpl
        exact (mvPolynomialIsHomogeneous_11 (homogeneousComponent_isHomogeneous i P) b).coeff_eq_zero
          (by rw [Finsupp.degree_single]; exact fun h => hidImpl h.symm)
      · intro hdm
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hdm
    rw [hsum, coeffEqEval_8 (mvPolynomialIsHomogeneous_11 (homogeneousComponent_isHomogeneous d P) b), mvPolynomialIdentity_80]
    convert haHImpl using 2
    congr 1
    funext i
    simp [hb]

end Arithmetic.EffectiveAlgebra
