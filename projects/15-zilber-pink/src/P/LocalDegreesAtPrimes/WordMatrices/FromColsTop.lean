module

public import P.LocalDegreesAtPrimes.WordMatrices.FullWord

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace WordFromColsTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
  [Fintype κ'] {a : ℝ}

section monotoneL
variable {X X' : submoduleAddSubmonoid A σ} {t : X.matrixSymplecticGroup Unit} {t' : X'.matrixSymplecticGroup Unit}

def singleIdentity_2 (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : X.matrixSymplecticGroup ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem singleIdentityEqMul (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) :
    singleIdentity_2 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  funext J; ext j i; simp [singleIdentity_2, Matrix.mul_apply]

omit [Fintype ρ] in
theorem MatrixFilterCondition.singleIdentity_2 (h : MatrixFilterCondition a X' t' X t) (v : ρ → ℤ) : MatrixFilterCondition a X' (singleIdentity_2 v t') X (singleIdentity_2 v t) := by
  rw [singleIdentityEqMul, singleIdentityEqMul]; exact h.mul _

theorem FilterExpCondition.singleIdentity_2 (h : FilterExpCondition σ a t) (v : ρ → ℤ) : FilterExpCondition σ a (singleIdentity_2 v t) := by
  rw [singleIdentityEqMul]; exact (FilterExpCondition.mul (by simpa using kGt σ 1) (pGt _) h).mono (by simp)

theorem topMatrix_5 [DecidableEq ρ] {φ : ℝ} {s : X.matrixSymplecticGroup ρ} (h : ∀ j, MatrixFilterCondition a (submoduleAddSubmonoid.top A σ Unit)
    (singleIdentity_2 (X := submoduleAddSubmonoid.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixInProof_241 σ Unit φ)) X s) :
    MatrixFilterCondition a (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) X s := by
  refine zero_add a ▸ (MatrixFilterCondition.ofForall (X := submoduleAddSubmonoid.matrixGt_2 fun _ : ρ => submoduleAddSubmonoid.top A σ Unit) (fun _ => Sigma.fst)
    fun J x _ => ⟨submoduleAddSubmonoid.matrixGtIff.2 fun _ => xMemSub _, ?_⟩).trans' (MatrixFilterCondition.matrixGt_2 h)
  funext k
  simp [arithmeticActionEqSum, detNeZero_2, singleIdentity_2, matrixIdentity_384, Matrix.one_apply, Fintype.sum_sigma, ite_smul]

end monotoneL

theorem topSingleIdentity (v : ρ → ℤ) (φ : ℝ) :
    MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (singleIdentity_2 (X := submoduleAddSubmonoid.top A σ Unit) v (matrixInProof_241 σ Unit φ)) (submoduleAddSubmonoid.top A σ ρ)
      (matrixInProof_241 σ ρ φ) := by
  refine ⟨_, pGt (σ := σ) (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ =>
    ⟨xMemSub _, ?_⟩⟩
  rw [arithmeticActionIdentity_34]; funext k; simp [arithmeticActionEqSum, singleIdentity_2, matrixIdentity_384, mul_smul, smul_comm _ (expInProof_19 _ _)]

variable {X : κ → submoduleAddSubmonoid A σ} {X' : κ' → submoduleAddSubmonoid A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {t' : ∀ i, (X' i).matrixSymplecticGroup Unit}

def evalEqZero_3 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (submoduleAddSubmonoid.matrixGt_2 X).matrixSymplecticGroup ρ :=
  detNeZero_2 fun i => singleIdentity_2 (v · i) (t i)
abbrev matrixGtTop (ρ : Type) [Fintype ρ] (X : κ → submoduleAddSubmonoid A σ) : submoduleAddSubmonoid A σ := (submoduleAddSubmonoid.matrixGt_2 X).xGtFromCols (submoduleAddSubmonoid.top A σ ρ)
def subInProof (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (matrixGtTop ρ X).matrixSymplecticGroup ρ :=
  fun J => fromCols (evalEqZero_3 v t J) (matrixInProof_241 σ ρ φ J)

theorem inlIff_6 {J : ℕ} {x} :
    x ∈ ((matrixGtTop ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  directSumSubmodulesIffInl.trans ((and_iff_left (xMemSub _)).trans submoduleAddSubmonoid.matrixGtIff)

theorem matrixGt_43 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    MatrixFilterCondition 0 (submoduleAddSubmonoid.matrixGt_2 X) (evalEqZero_3 v t) (matrixGtTop ρ X) (subInProof φ v t) := MatrixFilterCondition.fromColsGt _ _ _ _

theorem topMatrix_4 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) (matrixGtTop ρ X) (subInProof φ v t) := MatrixFilterCondition.fromColsGt_2 _ _ _ _

theorem singleIdentity_46 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    MatrixFilterCondition 0 (X i) (singleIdentity_2 (v · i) (t i)) (matrixGtTop ρ X) (subInProof φ v t) :=
  (MatrixFilterCondition.mvPolynomialIdentity_12 X _ i).trans (matrixGt_43 φ v)

theorem fullInProof_3 (φ : ℝ) (v : Matrix ρ κ ℤ) : FullImpl (matrixGtTop ρ X) (subInProof φ v t) :=
  (topMatrix_4 φ v).submoduleMembership_2 (fullTop φ)

theorem matrixGt_10 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : submoduleAddSubmonoid A σ} {s : Y.matrixSymplecticGroup ρ}
    (h : ∀ i, MatrixFilterCondition a (X i) (singleIdentity_2 (v · i) (t i)) Y s) (h' : MatrixFilterCondition a (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) Y s) :
    MatrixFilterCondition a (matrixGtTop ρ X) (subInProof φ v t) Y s := (MatrixFilterCondition.matrixGt_2 h).xGtFromCols h'

theorem topMatrix_3 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, FilterExpCondition σ c (t i)) (hc : -c ≤ φ) :
    MatrixFilterCondition 0 (matrixGtTop ρ X) (subInProof φ v t) (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ (-c)) :=
  matrixGt_10 (fun i => ((h i).singleIdentity_2 _).topMatrix) ((topMatrix_2 (-c) φ).mono (by linarith))

theorem matrixGtTopMatrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → MatrixFilterCondition a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    MatrixFilterCondition a (matrixGtTop ρ X') (subInProof φ' (v * q) t') (matrixGtTop ρ X) (subInProof φ v t) := by
  refine matrixGt_10 (fun i' => ?_) (((topMatrix_2 φ φ').mono hφ).trans (topMatrix_4 φ v))
  rw [show singleIdentity_2 ((v * q) · i') (t' i') = fun J => ∑ i, (q i i' : ℚ) • singleIdentity_2 (v · i) (t' i') J by
    funext J; ext j b
    simp only [singleIdentity_2, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine MatrixFilterCondition.mprInProof _ fun i => ?_
  by_cases hq : q i i' = 0
  · simpa [hq] using MatrixFilterCondition.aevalIff
  · exact (((MatrixFilterCondition.squareAlt (xGt σ _) fun _ => rfl).trans' ((h i i' hq).singleIdentity_2 _)).trans
      (singleIdentity_46 φ v i)).mono (by simp)

theorem fromColsGtInl [DecidableEq ρ] {X : κ ⊕ ρ → submoduleAddSubmonoid A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {φ φ' : ℝ}
    (hφ : φ ≤ φ') (v : Matrix ρ κ ℤ)
    (h : ∀ j, MatrixFilterCondition 0 (X (.inr j)) (t (.inr j)) (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ))
    (h' : ∀ j, MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    MatrixFilterCondition 0 (matrixGtTop ρ X) (subInProof φ' (fromCols v 1) t) (matrixGtTop ρ fun i => X (.inl i))
      (subInProof φ v fun i => t (.inl i)) ∧
    MatrixFilterCondition 0 (matrixGtTop ρ fun i => X (.inl i)) (subInProof φ v fun i => t (.inl i)) (matrixGtTop ρ X)
      (subInProof φ' (fromCols v 1) t) :=
  ⟨matrixGt_10 (Sum.rec (singleIdentity_46 φ v) fun j =>
      (((h j).singleIdentity_2 _).trans (topSingleIdentity _ φ)).trans (topMatrix_4 φ v))
      (((topMatrix_2 φ φ').mono (by linarith)).trans (topMatrix_4 φ v)),
    matrixGt_10 (fun k => singleIdentity_46 φ' (fromCols v 1) (.inl k))
      (topMatrix_5 fun j => ((h' j).singleIdentity_2 _).trans (singleIdentity_46 φ' (fromCols v 1) (.inr j)))⟩

theorem filterConditionIntegralIdentity (d : ArakelovDegree A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    FilterCondition_4 σ (integralIdentity d (matrixGtTop ρ X) (subInProof φ (p * v) t)) (integralIdentity d (matrixGtTop ρ X) (subInProof φ v t)) := by
  set P := (Int.castRingHom ℚ).mapMatrix p
  have hP : P * (Int.castRingHom ℚ).mapMatrix p' = 1 := by rw [← map_mul, hp, _root_.map_one]
  have hB : MatrixFilterCondition 0 (matrixGtTop ρ X) (subInProof φ (p * v) t) (matrixGtTop ρ X) fun J => P * subInProof φ v t J := by
    refine matrixGt_10 (fun i => ?_) (MatrixFilterCondition.trans ⟨_, pGt (σ := σ)
      ((Int.castRingHom ℚ).mapMatrix p'), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
      ((topMatrix_4 φ v).mul fun _ => P))
    · rw [show singleIdentity_2 ((p * v) · i) (t i) = fun J => P * singleIdentity_2 (v · i) (t i) J by
        funext J; ext j b; simp [P, singleIdentity_2, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      exact (singleIdentity_46 φ v i).mul _
    · rw [arithmeticActionIdentity, arithmeticActionIdentity_34, arithmeticActionIdentity_34, _root_.map_smul, ← arithmeticActionIdentity, hP, arithmeticActionEqEval]
  refine (hB.integralIdentity_7 d (fullInProof_3 φ _)).trans fun ε hε => ?_
  filter_upwards [fullInProof_3 (t := t) φ v, lamBound_2 σ] with J hJImpl pos
  have hd : P.det = 1 := by rw [← RingHom.map_det, det, _root_.map_one]
  simp only [integralIdentity, d.mulEqLog ((matrixGtTop ρ X).word J) hJImpl (hd ▸ one_ne_zero), hd]
  simp; positivity

theorem integralIdentityIdentity_16 (d : ArakelovDegree A) {X : κ ⊕ κ' → submoduleAddSubmonoid A σ} (t : ∀ i, (X i).matrixSymplecticGroup Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    integralIdentity d (matrixGtTop (ρ ⊕ ρ') X) (subInProof φ (fromBlocks v w 0 v') t) J =
      integralIdentity d ((matrixGtTop ρ fun i => X (.inl i)).xGtFromCols (matrixGtTop ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (subInProof φ v (fun i => t (.inl i)) J) (fromCols (evalEqZero_3 w (fun i => t (.inr i)) J) 0) 0
          (subInProof φ v' (fun i => t (.inr i)) J)) J := by
  let f : ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ') →
      (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ')
    | .inl (.inl ⟨k, b⟩) => .inl ⟨.inl k, b⟩ | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl ⟨k, b⟩) => .inl ⟨.inr k, b⟩ | .inr (.inr j) => .inr (.inr j)
  let g : (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ') →
      ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ')
    | .inl ⟨.inl k, b⟩ => .inl (.inl ⟨k, b⟩) | .inl ⟨.inr k, b⟩ => .inr (.inl ⟨k, b⟩)
    | .inr (.inl j) => .inl (.inr j) | .inr (.inr j) => .inr (.inr j)
  let e : _ ≃ _ := ⟨f, g, by rintro ((⟨_, _⟩ | _) | (⟨_, _⟩ | _)) <;> rfl,
    by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl⟩
  refine submoduleSystemSubEq d e (submoduleSystemDirectSumSubmodules ((matrixGtTop ρ _).word J) ((matrixGtTop ρ' _).word J)) (fun x => ?_) ?_
  · rw [inlIff_6, directSumSubmodulesIffInl, inlIff_6, inlIff_6]
    exact ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, fun h => Sum.rec h.1 h.2⟩
  · rintro (k | k) ((⟨c, b⟩ | j) | (⟨c, b⟩ | j)) <;>
      simp [e, f, subInProof, evalEqZero_3, detNeZero_2, singleIdentity_2, matrixIdentity_384] <;> split_ifs <;> simp_all

end WordFromColsTheory
end ArithmeticProofFramework
