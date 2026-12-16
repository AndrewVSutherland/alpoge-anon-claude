module

public import P.BinaryFormInterpolation.RationalMapPullbacks.SubmoduleSystemLeAdd
public import P.BinaryFormInterpolation.RationalMapPullbacks.ValMkTransport
public import P.BinaryFormInterpolation.RationalMapPullbacks.DEqZero

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace NatDegreeMulLeReflectMulTheory
open ArithmeticProofFramework Polynomial

section Vec
variable {A : ArithmeticGaussianGeometry}

def coeffInProof (e : ℕ) (Q : ℚ[X]) (y : A.M.W) : Fin e → A.M.W := fun r => Q.coeff r • y

theorem coeffEqArithmeticAction (p : ℚ × ℚ) {Q : ℚ[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : A.M.W) :
    coeffInProof (e + 1) (natDegreeLinearLe p * Q) y = arithmeticAction A.M.W (BinaryForms.linearMulMatrix p.1 p.2 e) (coeffInProof e Q y) := by
  funext ⟨r, hr⟩
  rw [arithmeticActionEqSub_2]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [coeffInProof, mul_smul, natDegreeLinearLe, he]
  · by_cases h : r + 1 < e
    · simp [coeffInProof, coeffIdentity_12, add_smul, mul_smul, h]
    · simp [coeffInProof, coeffIdentity_12, mul_smul, h,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem coeffIdentity_95 (y : A.M.W) : coeffInProof 1 (1 : ℚ[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [coeffInProof]

variable {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (w : Fin k)

theorem coeffIff_4 {e₁ e₂ : ℕ} (h : e₁ = e₂) {Q : ℚ[X]} {y : A.M.W} {b : ℤ} :
    coeffInProof e₁ Q y ∈ (subInProof_26 E w b e₁).1 ↔ coeffInProof e₂ Q y ∈ (subInProof_26 E w b e₂).1 := by
  subst h
  rfl

theorem coeffMembership_2 {y : A.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    coeffInProof 1 (1 : ℚ[X]) y ∈ (subInProof_26 E w a 1).1 := by
  rw [coeffIdentity_95, subInProof_26, supportMonomialEqOne, SubmoduleSystem.Sub.matrixEqS, BinaryForms.iffEquivIdentity]
  intro j
  fin_cases j
  simpa using hy

theorem coeffMemAdd_6 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : coeffInProof e Q y ∈ (subInProof_26 E w b e).1) (p : ℚ × ℚ) :
    coeffInProof (e + 1) (natDegreeLinearLe p * Q) y ∈ (subInProof_26 E w b (e + 1)).1 := by
  rw [coeffEqArithmeticAction p hQ]
  exact SubmoduleSystem.Sub.iffIffConst.1 (submoduleSystemLeAdd E w b e p.1 p.2) (SubmoduleSystem.Sub.specIffTop.2 ⟨_, hx, rfl⟩)

theorem coeffMemAdd_8 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : coeffInProof e Q y ∈ (subInProof_26 E w b e).1) :
    coeffInProof (e + 1) (natDegreeLinearLe (E.g w 0 0, E.g w 0 1) * Q) y ∈ (subInProof_26 E w (b + 1) (e + 1)).1 := by
  rw [coeffEqArithmeticAction _ hQ]
  rw [← submoduleSystemIdentity_11 E w b e] at hx
  exact SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hx

theorem coeffMemAdd_3 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : coeffInProof e Q y ∈ (subInProof_26 E w b e).1) (p : ℚ × ℚ) (j : ℕ) :
    coeffInProof (e + j) (natDegreeLinearLe p ^ j * Q) y ∈ (subInProof_26 E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (natDegreeLinearLe p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegreeLeJ p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (natDegreeLinearLe p ^ j) (natDegreeLinearLe p), mul_assoc, ← Nat.add_assoc]
    exact coeffMemAdd_6 E w hd ih p

theorem coeffMemAdd_2 {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : coeffInProof e Q y ∈ (subInProof_26 E w b e).1) (j : ℕ) :
    coeffInProof (e + j) (natDegreeLinearLe (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (subInProof_26 E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (natDegreeLinearLe (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegreeLeJ _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (natDegreeLinearLe _ ^ j) (natDegreeLinearLe _), mul_assoc, ← Nat.add_assoc]
    have := coeffMemAdd_8 E w hd ih
    push_cast
    rwa [← add_assoc]

theorem coeffMemSum {e : ℕ} {Q : ℚ[X]} (hQ : Q.natDegree < e) {y : A.M.W} {b : ℤ}
    (hx : coeffInProof e Q y ∈ (subInProof_26 E w b e).1) (S : Finset (Fin k)) (q : Fin k → ℚ × ℚ) (f : Fin k → ℕ) :
    coeffInProof (e + ∑ u ∈ S, f u) ((∏ u ∈ S, natDegreeLinearLe (q u) ^ f u) * Q) y ∈ (subInProof_26 E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (coeffIff_4 E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, natDegreeLinearLe (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegreeLeSum S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (coeffIff_4 E w (by omega)).1 (coeffMemAdd_3 E w hd ih (q a) (f a))

end Vec

end NatDegreeMulLeReflectMulTheory

end ZeroFreeHalfPlane
