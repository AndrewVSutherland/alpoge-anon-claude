module
public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.TaylorMatrix.TaylorXPowTaylorPowTheory

open ArtinLSeries.NodeInterpolation.TaylorMatrix Polynomial

def supportCoeff_6 (N : ℕ) (f : ℤ[X]) : ℤ := ∑ n ∈ Finset.range N, |f.coeff n|

theorem supportCoeffNonneg_7 (N : ℕ) (f : ℤ[X]) : 0 ≤ supportCoeff_6 N f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem supportCoeffBound_12 (N : ℕ) (f g : ℤ[X]) : supportCoeff_6 N (f + g) ≤ supportCoeff_6 N f + supportCoeff_6 N g := by
  unfold supportCoeff_6
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact abs_add_le _ _

theorem supportCoeffIdentity_12 (N : ℕ) (a : ℤ) (f : ℤ[X]) : supportCoeff_6 N (C a * f) = |a| * supportCoeff_6 N f := by
  unfold supportCoeff_6
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul, abs_mul]

theorem supportCoeffBound_45 (N : ℕ) (f : ℤ[X]) : supportCoeff_6 N (X * f) ≤ supportCoeff_6 N f := by
  unfold supportCoeff_6
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, add_zero, Finset.sum_range_succ]
    simp_rw [coeff_X_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem supportCoeffLeOne_10 (N : ℕ) : supportCoeff_6 N 1 ≤ 1 := by
  unfold supportCoeff_6
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp [coeff_one]

def SupportCoeffCondition_2 (N : ℕ) (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ f : ℤ[X], supportCoeff_6 N (p * f) ≤ c * supportCoeff_6 N f

theorem oneMulInProof_3 (N : ℕ) : SupportCoeffCondition_2 N 1 1 := fun f => by rw [one_mul, one_mul]

theorem SupportCoeffCondition_2.mul {N : ℕ} {p q : ℤ[X]} {c d : ℤ} (hp : SupportCoeffCondition_2 N p c) (hq : SupportCoeffCondition_2 N q d)
    (hc : 0 ≤ c) : SupportCoeffCondition_2 N (p * q) (c * d) := fun f => by
  rw [mul_assoc, mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (hq f) hc)

theorem SupportCoeffCondition_2.mono {N : ℕ} {p : ℤ[X]} {c c' : ℤ} (hp : SupportCoeffCondition_2 N p c) (h : c ≤ c') :
    SupportCoeffCondition_2 N p c' := fun f =>
  (hp f).trans (mul_le_mul_of_nonneg_right h (supportCoeffNonneg_7 N f))

theorem SupportCoeffCondition_2.pow {N : ℕ} {p : ℤ[X]} {c : ℤ} (hp : SupportCoeffCondition_2 N p c) (hc : 0 ≤ c) (e : ℕ) :
    SupportCoeffCondition_2 N (p ^ e) (c ^ e) := by
  induction e with
  | zero => simpa using oneMulInProof_3 N
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp (pow_nonneg hc e)

theorem SupportCoeffCondition_2.inlMemInr {N : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (c : ι → ℤ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hp : ∀ i ∈ s, SupportCoeffCondition_2 N (p i) (c i)) :
    SupportCoeffCondition_2 N (∏ i ∈ s, p i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using oneMulInProof_3 N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hp i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s))

theorem addMulOneMul (N : ℕ) (a : ℤ) : SupportCoeffCondition_2 N (X + C a) (1 + |a|) := fun f => by
  rw [add_mul, add_mul, one_mul, ← supportCoeffIdentity_12]
  exact (supportCoeffBound_12 N _ _).trans (add_le_add (supportCoeffBound_45 N f) le_rfl)

variable {k : ℕ} (node : Fin k → ℤ)

theorem taylorEqNode (r : ℤ) : taylor r (polynomialNode_2 node) = ∏ w, (X + C (r - node w)) := by
  rw [taylor_apply, polynomialNode_2, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem matrixLePow_24 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |matrixInProof_55 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) := by
  have hHImpl : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hLogEqLogLeLog_2 : (0 : ℤ) ≤ 2 * H + 1 := by linarith
  have hlinImpl : ∀ (N : ℕ) (a : ℤ), |a| ≤ 2 * H → SupportCoeffCondition_2 N (X + C a) (2 * H + 1) :=
    fun N a ha => (addMulOneMul N a).mono (by linarith)
  obtain ⟨⟨m, hm⟩, v⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := y
  have hvImpl := abs_le.1 (hn v)
  have hf : ∀ w ∈ (Finset.univ : Finset (Fin k)),
      SupportCoeffCondition_2 (m + 1) (X + C (node v - node w)) (2 * H + 1) := by
    intro w _
    apply hlinImpl
    have hw := abs_le.1 (hn w)
    rw [abs_le]
    constructor <;> linarith
  have hP := SupportCoeffCondition_2.inlMemInr (N := m + 1) Finset.univ (fun w => X + C (node v - node w))
    (fun _ => (2 * H + 1 : ℤ)) (fun _ _ => hLogEqLogLeLog_2) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hB : SupportCoeffCondition_2 (m + 1) (taylor (node v) (X ^ i * polynomialNode_2 node ^ j))
      ((2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j) := by
    rw [taylor_mul, taylor_X_pow, taylor_pow, taylorEqNode]
    exact ((hlinImpl _ _ (by rw [abs_le]; constructor <;> linarith)).pow hLogEqLogLeLog_2 i).mul
      (hP.pow (pow_nonneg hLogEqLogLeLog_2 k) j) (pow_nonneg hLogEqLogLeLog_2 i)
  have hc : (0 : ℤ) ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j := by positivity
  have hcoeff : |(taylor (node v) (X ^ i * polynomialNode_2 node ^ j)).coeff m|
      ≤ supportCoeff_6 (m + 1) (taylor (node v) (X ^ i * polynomialNode_2 node ^ j)) :=
    Finset.single_le_sum (f := fun n => |(taylor (node v) (X ^ i * polynomialNode_2 node ^ j)).coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ m)
  have h1 := hB 1
  rw [mul_one] at h1
  have hidx : i + k * j ≤ 6 * k * b := by
    have h := Nat.mul_le_mul_left k (show j + 1 ≤ 2 * b by omega)
    nlinarith
  calc |matrixInProof_55 node b (⟨m, hm⟩, v) (⟨j, hj⟩, ⟨i, hi⟩)|
      = |(taylor (node v) (X ^ i * polynomialNode_2 node ^ j)).coeff m| := rfl
    _ ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j :=
      hcoeff.trans (h1.trans (mul_le_of_le_one_right hc (supportCoeffLeOne_10 _)))
    _ = (2 * H + 1) ^ (i + k * j) := by rw [pow_add, pow_mul]
    _ ≤ (4 * H : ℤ) ^ (i + k * j) := pow_le_pow_left₀ hLogEqLogLeLog_2 (by linarith) _
    _ ≤ (4 * H : ℤ) ^ (6 * k * b) := pow_le_pow_right₀ (by linarith) hidx

end ArtinLSeries.NodeInterpolation.TaylorMatrix.TaylorXPowTaylorPowTheory
