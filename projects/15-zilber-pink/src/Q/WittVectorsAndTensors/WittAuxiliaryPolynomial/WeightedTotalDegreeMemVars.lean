module
public import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace WeightedHomogeneousComponentEqZeroTheory
theorem finsuppIdentity_10 {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_single]
theorem aEqZero_4 {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) :
    a = 0 := by
  rw [C_apply] at ha; exact Finset.mem_singleton.mp (support_monomial_subset ha)
theorem aEqFinsupp {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  exact Finset.mem_singleton.mp (support_monomial_subset ha)
end WeightedHomogeneousComponentEqZeroTheory

open WeightedHomogeneousComponentEqZeroTheory

theorem PolynomialCondition.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : PolynomialCondition w N P) (hN : N ≤ N') : PolynomialCondition w N' P :=
  fun a ha => (h a ha).trans hN
theorem SupportFinsuppCondition.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) (hs : s' ≤ s) : SupportFinsuppCondition w s' P :=
  fun a ha => hs.trans (h a ha)
theorem PolynomialCondition.aevalIff (N : ℕ) : PolynomialCondition w N (0 : MvPolynomial σ R) := by
  simp [PolynomialCondition]
theorem SupportFinsuppCondition.aevalIff (s : ℕ) : SupportFinsuppCondition w s (0 : MvPolynomial σ R) := by
  simp [SupportFinsuppCondition]
theorem SupportFinsuppCondition.numberFieldEqOne (P : MvPolynomial σ R) : SupportFinsuppCondition w 0 P := fun _ _ => Nat.zero_le _
theorem PolynomialCondition.C (N : ℕ) (c : R) : PolynomialCondition w N (C c : MvPolynomial σ R) :=
  fun a ha => by simp [aEqZero_4 ha]
theorem PolynomialCondition.add {N : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialCondition w N P) (h' : PolynomialCondition w N Q) :
    PolynomialCondition w N (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem SupportFinsuppCondition.add {s : ℕ} {P Q : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) (h' : SupportFinsuppCondition w s Q) :
    SupportFinsuppCondition w s (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem PolynomialCondition.existsCharZeroIsAlgClosed {N : ℕ} {P : MvPolynomial σ R} (h : PolynomialCondition w N P) : PolynomialCondition w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem SupportFinsuppCondition.existsCharZeroIsAlgClosed {s : ℕ} {P : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) : SupportFinsuppCondition w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem PolynomialCondition.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : PolynomialCondition w N P) : PolynomialCondition w N (c • P) :=
  fun a ha => h a (support_smul ha)
theorem SupportFinsuppCondition.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : SupportFinsuppCondition w s P) : SupportFinsuppCondition w s (c • P) :=
  fun a ha => h a (support_smul ha)
theorem PolynomialCondition.mprInProof {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialCondition w N (P i)) : PolynomialCondition w N (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => PolynomialCondition.add) (PolynomialCondition.aevalIff N) h
theorem SupportFinsuppCondition.mprInProof {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, SupportFinsuppCondition w s (P i)) : SupportFinsuppCondition w s (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => SupportFinsuppCondition.add) (SupportFinsuppCondition.aevalIff s) h
theorem PolynomialCondition.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialCondition w N P) (h' : PolynomialCondition w N' Q) :
    PolynomialCondition w (N + N') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem SupportFinsuppCondition.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : SupportFinsuppCondition w s P) (h' : SupportFinsuppCondition w s' Q) :
    SupportFinsuppCondition w (s + s') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem PolynomialCondition.inlMemInr {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, PolynomialCondition w (N i) (P i)) : PolynomialCondition w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PolynomialCondition.C (w := w) 0 (1 : R)
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem SupportFinsuppCondition.inlMemInr {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, SupportFinsuppCondition w (s i) (P i)) : SupportFinsuppCondition w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact SupportFinsuppCondition.numberFieldEqOne _
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem polynomialConditionIffWeighted (N : ℕ) (P : MvPolynomial σ R) : PolynomialCondition w N P ↔ weightedTotalDegree w P ≤ N :=
  Finset.sup_le_iff.symm
namespace WeightedHomogeneousComponentEqZeroTheory
variable (w) in
def aevalIdentity_26 : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem aevalIdentityEqPolynomial_2 (a : σ →₀ ℕ) (c : R) :
    aevalIdentity_26 w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  rw [aevalIdentity_26, aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, map_mul, map_prod, map_pow, mul_pow, ← pow_mul', Finset.prod_mul_distrib,
    smul_eq_mul, Polynomial.algebraMap_apply, algebraMap_eq, mul_assoc]
theorem aevalIdentityEqWeightedHomogeneous (P : MvPolynomial σ R) (j : ℕ) :
    (aevalIdentity_26 w P).coeff j = weightedHomogeneousComponent w j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [aevalIdentityEqPolynomial_2, Polynomial.coeff_C_mul_X_pow]
    have hm := isWeightedHomogeneous_monomial w a c rfl
    split_ifs with e
    · subst e; exact hm.weightedHomogeneousComponent_same.symm
    · exact (hm.weightedHomogeneousComponent_ne _ e).symm
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem pEqZero_8 {P : MvPolynomial σ R} (h : aevalIdentity_26 w P = 0) : P = 0 := by
  ext d
  simpa [coeff_weightedHomogeneousComponent, h] using
    (congr_arg (·.coeff d) (aevalIdentityEqWeightedHomogeneous (w := w) P (Finsupp.weight w d))).symm
theorem aevalIdentityEqWeightedTotalDegree {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (aevalIdentity_26 w P).natDegree = weightedTotalDegree w P := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    (Finset.sup_le fun d hd => Polynomial.le_natDegree_of_ne_zero ?_) <;> rw [aevalIdentityEqWeightedHomogeneous]
  · exact weightedHomogeneousComponent_eq_zero (h := hj)
  · exact fun e => mem_support_iff.1 hd
      (by simpa [coeff_weightedHomogeneousComponent] using congr_arg (·.coeff d) e)
theorem polynomialIff_6 (s : ℕ) (P : MvPolynomial σ R) :
    SupportFinsuppCondition w s P ↔ Polynomial.X ^ s ∣ aevalIdentity_26 w P := by
  rw [Polynomial.X_pow_dvd_iff]
  refine ⟨fun h d hd => ?_, fun h a ha => not_lt.1 fun hl => mem_support_iff.1 ha ?_⟩
  · rw [aevalIdentityEqWeightedHomogeneous]
    exact weightedHomogeneousComponent_eq_zero' (h := fun a ha e => Nat.not_lt.2 (h a ha) (e ▸ hd))
  · simpa [coeff_weightedHomogeneousComponent] using
      congr_arg (·.coeff a) ((aevalIdentityEqWeightedHomogeneous P _).symm.trans (h _ hl))
open Classical in
theorem supportedIffPolynomialCondition (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ PolynomialCondition (fun v => if v ∈ t then 0 else 1) 0 P := by
  simp [mem_supported, PolynomialCondition, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff,
    Set.subset_def, mem_vars_iff_mem_support]
  grind
end WeightedHomogeneousComponentEqZeroTheory

theorem weightedTotalDegreeIdentity [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  have h0 : ∀ {Q : MvPolynomial σ R}, Q ≠ 0 → aevalIdentity_26 w Q ≠ 0 := fun h e => h (pEqZero_8 e)
  rw [← aevalIdentityEqWeightedTotalDegree hP, ← aevalIdentityEqWeightedTotalDegree hQ, ← aevalIdentityEqWeightedTotalDegree (mul_ne_zero hP hQ), map_mul,
    Polynomial.natDegree_mul (h0 hP) (h0 hQ)]
theorem PolynomialCondition.actionInProof [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : PolynomialCondition w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : PolynomialCondition w N Q := by
  obtain ⟨U, rfl⟩ := hd
  rw [polynomialConditionIffWeighted] at h ⊢
  rw [weightedTotalDegreeIdentity (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at h
  omega
theorem SupportFinsuppCondition.aInProof [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : SupportFinsuppCondition w s (U * P))
    (hU : constantCoeff U ≠ 0) : SupportFinsuppCondition w s P := by
  rw [polynomialIff_6, map_mul] at h
  rw [polynomialIff_6]
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left s ?_ h
  rw [Polynomial.X_dvd_iff, aevalIdentityEqWeightedHomogeneous]
  exact fun e => hU (by
    simpa [coeff_weightedHomogeneousComponent, constantCoeff_eq] using congr_arg (·.coeff 0) e)
theorem qMemSupported [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [supportedIffPolynomialCondition] at h ⊢; exact h.actionInProof hP hd
def mvPolynomialInProof_14 (R : Type*) [CommRing R] (u : σ → ℤ) : MulCompatibleAddSubgroups (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [aEqZero_4 ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem mvPolynomialIffSupport {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvPolynomialInProof_14 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem monotoneMvPolynomial (u : σ → ℤ) : Monotone (mvPolynomialInProof_14 R u).F :=
  fun _ _ hxy _ hP => mvPolynomialIffSupport.2 fun a ha => (mvPolynomialIffSupport.1 hP a ha).trans hxy
theorem mvPolynomialMembership (u : σ → ℤ) (c : R) : C c ∈ (mvPolynomialInProof_14 R u).F 0 :=
  mvPolynomialIffSupport.2 fun a ha => by simp [aEqZero_4 ha]
theorem mvPolynomialMembership_2 (u : σ → ℤ) (v : σ) : X v ∈ (mvPolynomialInProof_14 R u).F (u v) :=
  mvPolynomialIffSupport.2 fun a ha => by rw [aEqFinsupp ha, finsuppIdentity_10]
theorem finsuppIdentity_2 (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]
theorem mvPolynomialIffPolynomialCondition {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvPolynomialInProof_14 R fun v => (w v : ℤ)).F N ↔ PolynomialCondition w N P := by
  simp [mvPolynomialIffSupport, PolynomialCondition, finsuppIdentity_2]
theorem mvPolynomialIff_3 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvPolynomialInProof_14 R fun v => -(w v : ℤ)).F (-s) ↔ SupportFinsuppCondition w s P := by
  have e (a : σ →₀ ℕ) :
      Finsupp.weight (fun v => -(w v : ℤ)) a = -Finsupp.weight (fun v => (w v : ℤ)) a := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp [mvPolynomialIffSupport, SupportFinsuppCondition, e, finsuppIdentity_2]
theorem MulCompatibleAddSubgroups.pow {S : Type*} [CommRing S] (Φ : MulCompatibleAddSubgroups S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact Φ.mul ih h
theorem MulCompatibleAddSubgroups.inlMemInr {S ι : Type*} [CommRing S] (Φ : MulCompatibleAddSubgroups S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem MulCompatibleAddSubgroups.natAbsMvPolynomial {S : Type*} [CommRing S] (Φ : MulCompatibleAddSubgroups S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  simpa using zsmul_mem Φ.one c
namespace WeightedHomogeneousComponentEqZeroTheory
theorem filterPadicAlgCl.term {S : Type*} [CommRing S] [Algebra R S] (Φ : MulCompatibleAddSubgroups S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈
      Φ.F (Finsupp.weight u a) := by
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) (Φ.inlMemInr fun i hi =>
    Φ.pow (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i))
  simpa [Finsupp.weight_apply, Finsupp.sum] using this
end WeightedHomogeneousComponentEqZeroTheory

theorem MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 {S : Type*} [CommRing S] [Algebra R S] (Φ : MulCompatibleAddSubgroups S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ)
    (P : MvPolynomial σ R) (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => by rw [← hP a ha]; exact filterPadicAlgCl.term Φ hR u g P hg a ha
theorem MulCompatibleAddSubgroups.mvPolynomialLeSupport {S : Type*} [CommRing S] [Algebra R S] (Φ : MulCompatibleAddSubgroups S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => hm (hP a ha) (filterPadicAlgCl.term Φ hR u g P hg a ha)
end WittVectorDegrees
