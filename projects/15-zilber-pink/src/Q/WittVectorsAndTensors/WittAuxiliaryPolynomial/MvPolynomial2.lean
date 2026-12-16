module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace XMemSupportedMemSupportedTheory
def mvPolynomialInProof_653 (k : Type*) [Field k] (n m : ℕ) : MulCompatibleAddSubgroups (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mvPolynomialIffSupported {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (mvPolynomialInProof_653 k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl
theorem monotoneMvPolynomial_6 (m : ℕ) : Monotone (mvPolynomialInProof_653 k n m).F := by
  exact fun _ _ _ => le_rfl
theorem algebraMapMemMvPolynomial_2 (m : ℕ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvPolynomialInProof_653 k n m).F 0 := by
  exact mvPolynomialIffSupported.2 (Subalgebra.algebraMap_mem _ c)
theorem mvPolynomialMembership_41 {m : ℕ} {v : V n} (hvImpl : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (mvPolynomialInProof_653 k n m).F x := by
  exact mvPolynomialIffSupported.2 (X_mem_supported.2 hvImpl)
theorem mvPolynomialGt_19 (m : ℕ) (i : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m (wittVector_7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  rw [mvPolynomialIffSupported]
  simp only [wittVector_7, WittVector.coeff_mk]
  split_ifs
  exacts [Subalgebra.one_mem _, X_mem_supported.2 hj]
private theorem chartMvPolynomial {Φ : MulCompatibleAddSubgroups (MvPolynomial (V n) k)} {γ : ℤ} {m : ℕ} (e : Fin n → ℕ)
    (i0 i : Fin n) (h0 : (X (i, 0) : MvPolynomial (V n) k) ∈ Φ.F γ)
    (h1 : ∀ i, AnalyticAtCondition Φ 0 m (wittVector_7 p fun j => (X (i, j) : MvPolynomial (V n) k))) :
    AnalyticAtCondition Φ γ m (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h := (AnalyticAtCondition.lamWittVector (p := p) (m := m) h0).mul ((h1 i0).pow (e i))
  unfold chartImpl
  split_ifs
  · simpa using h
  · simpa using h.mul (h1 i)
theorem mvPolynomialChart_3 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  exact chartMvPolynomial e i0 i (mvPolynomialMembership_41 (Nat.zero_le m) 0) (mvPolynomialGt_19 m)
end XMemSupportedMemSupportedTheory

open XMemSupportedMemSupportedTheory in
theorem arithmeticActionMemSupported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (arithmeticActionImpl B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, AnalyticAtCondition (mvPolynomialInProof_653 k n m) 0 m (z i) := fun i j hj => mvPolynomialIffSupported.2 (hz i j hj)
  have h := MulCompatibleAddSubgroups.mvPolynomialLeSupport (mvPolynomialInProof_653 k n m) (monotoneMvPolynomial_6 m) (algebraMapMemMvPolynomial_2 m) (fun _ : V n => (0 : ℤ))
    (fun v => (arithmeticActionImpl B z v.1).coeff v.2) 0 P (fun v h => by
      have := AnalyticAtCondition.arithmeticActionImpl (algebraMapMemMvPolynomial_2 (n := n) m) B hz' v.1 v.2 (mem_supported.1 hP h)
      rw [mvPolynomialIffSupported] at this ⊢
      exact this) (fun a _ => by simp [Finsupp.weight_apply])
  rw [mvPolynomialIffSupported] at h
  exact h
theorem aevalIdentityMemSupported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (aevalIdentity p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk]
  exact X_mem_supported.2 hj
open XMemSupportedMemSupportedTheory in
theorem mvPolynomialMemSupported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := by
  exact fun j hj => mvPolynomialIffSupported.1 (mvPolynomialChart_3 m e i0 i j hj)
namespace XMemSupportedMemSupportedTheory
variable {s : ℕ}

theorem arithmeticActionMembership_14 (Φ : MulCompatibleAddSubgroups (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, CoeffCondition_3 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : PolynomialCondition (wittVector_10 p) s P) :
    ev k (arithmeticActionImpl B z) P ∈ Φ.F s := by
  refine MulCompatibleAddSubgroups.mvPolynomialLeSupport Φ hm hk (fun v => (wittVector_10 p v : ℤ)) (fun v => (arithmeticActionImpl B z v.1).coeff v.2) s P
    (fun v _ => ?_) (mvPolynomialIffSupport.1 (mvPolynomialIffPolynomialCondition.2 hP))
  convert CoeffCondition_3.arithmeticActionImpl hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl using 2
  simp only [wittVector_10]
  push_cast
  ring
theorem algebraMapMemMvPolynomial (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvPolynomialInProof_14 k u).F 0 := by
  rw [MvPolynomial.algebraMap_eq]
  exact mvPolynomialMembership u c
theorem mvPolynomialGtWittVector_4 (m : ℕ) (i : Fin n) :
    CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)) 0 m
      (wittVector_7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [wittVector_7, WittVector.coeff_mk]
  split_ifs with h
  · subst h
    simpa using (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)).one
  · convert mvPolynomialMembership_2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, j) using 2
    simp [wittVector_18, h]
theorem mvPolynomialChart_4 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := monotoneMvPolynomial (R := k) (fun v : V n => (wittVector_18 p v : ℤ))
  have h1 : CoeffCondition_3 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    AnalyticAtCondition.toR hm (AnalyticAtCondition.lamWittVector (by
      simpa [wittVector_18] using mvPolynomialMembership_2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, 0)))
  have h := CoeffCondition_3.mul hm h1 (CoeffCondition_3.pow hm (mvPolynomialGtWittVector_4 m i0) (e i))
  unfold chartImpl
  split_ifs
  · simpa using h
  · simpa using CoeffCondition_3.mul hm h (mvPolynomialGtWittVector_4 m i)
theorem mvPolynomialGtWittVector (m : ℕ) (i i1Impl : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)) 0 m
      (wittVector_7 p fun j => (X (i1Impl, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [wittVector_7, WittVector.coeff_mk]
  split_ifs with h
  · simpa using (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)).one
  · convert mvPolynomialMembership_2 (R := k) (fun v : V n => -(finsuppStrictBound i v : ℤ)) (i1Impl, j) using 2
    simp [finsuppStrictBound, h]
theorem mvPolynomialChart_2 (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    AnalyticAtCondition (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)) (if i' = i then -1 else 0) m
      (chartImpl p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  refine chartMvPolynomial e i0 i' ?_ (mvPolynomialGtWittVector m i)
  convert mvPolynomialMembership_2 (R := k) (fun v : V n => -(finsuppStrictBound i v : ℤ)) (i', 0) using 2
  by_cases h : i' = i <;> simp [finsuppStrictBound, h]
end XMemSupportedMemSupportedTheory

open XMemSupportedMemSupportedTheory in
theorem polynomialConditionArithmetic_3 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : PolynomialCondition (wittVector_10 p) s P) : PolynomialCondition (wittVector_10 p) s (ev k (arithmeticActionImpl B (aevalIdentity p k)) P) := by
  refine mvPolynomialIffPolynomialCondition.1 (arithmeticActionMembership_14 (mvPolynomialInProof_14 k fun v : V n => (wittVector_10 p v : ℤ))
    (monotoneMvPolynomial _) (algebraMapMemMvPolynomial _) B _ (fun i m j _ => ?_) hP)
  simp only [aevalIdentity, WittVector.coeff_mk]
  convert mvPolynomialMembership_2 (R := k) (fun v : V n => (wittVector_10 p v : ℤ)) (i, j) using 2
  simp only [wittVector_10]
  push_cast
  ring
open XMemSupportedMemSupportedTheory in
theorem polynomialConditionArithmetic_4 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : PolynomialCondition (wittVector_10 p) s P) :
    PolynomialCondition (wittVector_18 p) s (ev k (arithmeticActionImpl B (chartImpl p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  exact mvPolynomialIffPolynomialCondition.1 (arithmeticActionMembership_14 (mvPolynomialInProof_14 k fun v : V n => (wittVector_18 p v : ℤ))
    (monotoneMvPolynomial _) (algebraMapMemMvPolynomial _) B _ (fun i m => mvPolynomialChart_4 m e i0 i) hP)
open XMemSupportedMemSupportedTheory in
theorem arithmeticActionChart (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : SupportFinsuppCondition (wittVector_8 p i) μ (ev k (arithmeticActionImpl B (aevalIdentity p k)) P)) :
    SupportFinsuppCondition (finsuppStrictBound i) μ (ev k (arithmeticActionImpl B (chartImpl p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set c := chartImpl p e i0 (X : V n → MvPolynomial (V n) k)
  have e1 : ev k (arithmeticActionImpl B c) P = ev k c (ev k (arithmeticActionImpl B (aevalIdentity p k)) P) := by
    rw [subfieldIdentity]
    simp only [wittVectorEqArithmeticAction, wittVectorEqAevalIdentity_2]
  have h := MulCompatibleAddSubgroups.mvPolynomialLeSupport (mvPolynomialInProof_14 k fun v : V n => -(finsuppStrictBound i v : ℤ)) (monotoneMvPolynomial _) (algebraMapMemMvPolynomial _)
    (fun v : V n => -(wittVector_8 p i v : ℤ)) (fun v => (c v.1).coeff v.2) (-(μ : ℤ))
    (ev k (arithmeticActionImpl B (aevalIdentity p k)) P) (fun v _ => by
      convert mvPolynomialChart_2 (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl using 2
      by_cases hvImpl : v.1 = i <;> simp [wittVector_8, hvImpl]) (mvPolynomialIffSupport.1 (mvPolynomialIff_3.2 hP))
  rw [e1]
  exact mvPolynomialIff_3.1 h
end WittVectorDegrees
