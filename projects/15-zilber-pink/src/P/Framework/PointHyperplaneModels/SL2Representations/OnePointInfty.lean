module
public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory

variable {k : Type} [Field k] {ι : Type}

def detLog (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def natDegreeNeEval (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def elimOnePoint (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def AevalNormCondition (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ detLog b D q

theorem detLogEqReflect (D : ℕ) (q : k[X]) : detLog OnePoint.infty D q = reflect D q := rfl
theorem detLogEqAdd (c : k) (D : ℕ) (q : k[X]) : detLog (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem onePointEqOne : natDegreeNeEval (OnePoint.infty : OnePoint k) = 1 := rfl
theorem onePointEqSub (c : k) : natDegreeNeEval (c : OnePoint k) = X - C c := rfl

theorem detLogEqZero (b : OnePoint k) (D : ℕ) : detLog b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec <;> simp only [detLogEqReflect, detLogEqAdd, reflect_zero, zero_comp]

theorem detLogIdentity (b : OnePoint k) (D : ℕ) (p q : k[X]) : detLog b D (p - q) = detLog b D p - detLog b D q := by
  induction b using OnePoint.rec <;> simp only [detLogEqReflect, detLogEqAdd, reflect_sub, sub_comp]

theorem detLogIdentity_4 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : detLog b D (C a * q) = C a * detLog b D q := by
  induction b using OnePoint.rec <;>
    simp only [detLogEqReflect, detLogEqAdd, reflect_C_mul, mul_comp, C_comp]

theorem locInProof_23 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    detLog b (D + E) (p * q) = detLog b D p * detLog b E q := by
  induction b using OnePoint.rec <;> simp only [detLogEqReflect, detLogEqAdd, reflect_mul p q hp hq, mul_comp]

theorem detLogEqOne_2 (b : OnePoint k) : detLog b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec <;> simp only [detLogEqReflect, detLogEqAdd, reflect_one, pow_zero, one_comp]

theorem detLogIdentity_3 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    detLog b m (p ^ m) = detLog b 1 p ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, detLogEqOne_2]
  | succ m ih =>
    rw [pow_succ, pow_succ, locInProof_23 b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem monicInProof_12 (b : OnePoint k) : (natDegreeNeEval b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem natDegreeLeOne_3 (b : OnePoint k) : (natDegreeNeEval b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;>
    simp only [onePointEqOne, onePointEqSub, natDegree_one, natDegree_X_sub_C, zero_le_one, le_refl]

theorem natDegreeLeM_2 (b : OnePoint k) (m : ℕ) : (natDegreeNeEval b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (natDegreeLeOne_3 b)

theorem detLogEqX (b : OnePoint k) : detLog b 1 (natDegreeNeEval b) = X := by
  induction b using OnePoint.rec <;>
    simp only [onePointEqOne, onePointEqSub, detLogEqReflect, detLogEqAdd, reflect_one, pow_one, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]

theorem natDegreeLeE (b : OnePoint k) (e : ℕ) : (elimOnePoint b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;>
    [exact natDegree_X_pow_le e; exact (natDegree_one (R := k)).trans_le (Nat.zero_le e)]

theorem detLogEqOne (b : OnePoint k) (e : ℕ) : detLog b e (elimOnePoint b e) = 1 := by
  induction b using OnePoint.rec with
  | infty =>
    show reflect e (X ^ e) = 1
    rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  | coe c => exact one_comp

theorem isCoprimeDetLog {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (detLog b' 1 (natDegreeNeEval b)) := by
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => rw [onePointEqOne, detLogEqAdd, one_comp]; exact isCoprime_one_right
  | coe c =>
    induction b' using OnePoint.rec with
    | infty =>
      have hX : reflect 1 (X : k[X]) = 1 := by
        rw [← pow_one (X : k[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
      rw [onePointEqSub, detLogEqReflect, reflect_sub, reflect_C, hX]
      exact ⟨C c, 1, by ring⟩
    | coe c' =>
      have hd : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      rw [onePointEqSub, detLogEqAdd, sub_comp, X_comp, C_comp]
      refine ⟨-C (c' - c)⁻¹, C (c' - c)⁻¹, ?_⟩
      have e : -C (c' - c)⁻¹ * X + C (c' - c)⁻¹ * (X + C c' - C c) = C ((c' - c)⁻¹ * (c' - c)) := by
        simp only [C_mul, C_sub]; ring
      rw [e, inv_mul_cancel₀ hd, C_1]

theorem onePoint_18 (b : OnePoint k) (D : ℕ) (q : k[X]) : AevalNormCondition b D 0 q := by
  rw [AevalNormCondition, pow_zero]; exact one_dvd _

theorem placeAeval (b : OnePoint k) (D m : ℕ) : AevalNormCondition b D m (0 : k[X]) := by
  rw [AevalNormCondition, detLogEqZero]; exact dvd_zero _

theorem AevalNormCondition.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : AevalNormCondition b D m q) (hm : m' ≤ m) :
    AevalNormCondition b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem AevalNormCondition.intermediateFieldGt {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AevalNormCondition b D m p) (hq : AevalNormCondition b D m q) :
    AevalNormCondition b D m (p - q) := by
  rw [AevalNormCondition, detLogIdentity]; exact dvd_sub hp hq

theorem AevalNormCondition.polynomialNatAbs {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : AevalNormCondition b D m q) : AevalNormCondition b D m (C a * q) := by
  rw [AevalNormCondition, detLogIdentity_4]; exact hq.mul_left _

theorem AevalNormCondition.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : AevalNormCondition b D m p) (hq : AevalNormCondition b E m' q) : AevalNormCondition b (D + E) (m + m') (p * q) := by
  rw [AevalNormCondition, locInProof_23 b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem onePoint_25 (b : OnePoint k) (m : ℕ) : AevalNormCondition b m m (natDegreeNeEval b ^ m) := by
  rw [AevalNormCondition, detLogIdentity_3 b (natDegreeLeOne_3 b), detLogEqX]

private theorem vAddEqNatDegree_2 (D : ℕ) (q : k[X]) : vAdd OnePoint.infty D q = D - q.natDegree := rfl
private theorem vAddEqRootMultiplicity (c : k) (D : ℕ) (q : k[X]) : vAdd (c : OnePoint k) D q = rootMultiplicity c q := rfl
private theorem mulCompDvd {p q : k[X]} (r : k[X]) (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩

theorem vAddIff {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    AevalNormCondition b D m q ↔ m ≤ vAdd b D q := by
  induction b using OnePoint.rec with
  | infty =>
    rw [AevalNormCondition, detLogEqReflect, vAddEqNatDegree_2, X_pow_dvd_iff]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    rw [AevalNormCondition, detLogEqAdd, vAddEqRootMultiplicity, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := mulCompDvd (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := mulCompDvd (X + C c) H
      simpa [pow_comp] using h1

theorem aevalIff_9 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    AevalNormCondition b D m q ↔ q = 0 ∨ m ≤ vAdd b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact placeAeval b D m
  · simp only [h0, false_or]; exact vAddIff h0 hq

theorem vAddIdentity_2 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : vAdd b (D + E) (p * q) = vAdd b D p + vAdd b E q := by
  induction b using OnePoint.rec <;>
    simp only [vAddEqNatDegree_2, vAddEqRootMultiplicity, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

theorem AevalNormCondition.existsCoeffHp {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AevalNormCondition b D m p) (hq : AevalNormCondition b D m q)
    (hp' : ¬ AevalNormCondition b D (m + 1) p) : ∃ a : k, AevalNormCondition b D (m + 1) (q - C a * p) := by
  obtain ⟨p', epImpl⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 : p'.coeff 0 ≠ 0 := fun h => hp' (by rw [AevalNormCondition, epImpl, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  have hx : X ∣ q' - C (q'.coeff 0 / p'.coeff 0) * p' := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h0, sub_self]
  rw [AevalNormCondition, detLogIdentity, detLogIdentity_4, epImpl, eq, pow_succ,
    show X ^ m * q' - C (q'.coeff 0 / p'.coeff 0) * (X ^ m * p') =
      X ^ m * (q' - C (q'.coeff 0 / p'.coeff 0) * p') by ring]
  exact mul_dvd_mul_left _ hx

theorem AevalNormCondition.dEqNatDegree {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : AevalNormCondition b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = natDegreeNeEval b ^ m * r := by
  have hm := (vAddIff h0 hq).1 h
  induction b using OnePoint.rec with
  | infty =>
    rw [vAddEqNatDegree_2] at hm
    exact ⟨D - m, q, by omega, by omega, by rw [onePointEqOne, one_pow, one_mul]⟩
  | coe c =>
    rw [vAddEqRootMultiplicity, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hr : r ≠ 0 := right_ne_zero_of_mul h0
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) hr
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, by rw [onePointEqSub]⟩

theorem AevalNormCondition.locDvdOfDvdMulLeft {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : AevalNormCondition b' (m + e) m' (natDegreeNeEval b ^ m * r)) : AevalNormCondition b' e m' r := by
  rw [AevalNormCondition, locInProof_23 b' (natDegreeLeM_2 b m) hr, detLogIdentity_3 b' (natDegreeLeOne_3 b)] at h
  exact ((isCoprimeDetLog hb).pow).dvd_of_dvd_mul_left h

def onePoint_17 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, natDegreeNeEval (b v) ^ m v

theorem valueNeZero_86 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : onePoint_17 m N b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (monicInProof_12 (b v)).ne_zero

theorem natDegreeLeSum_2 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (onePoint_17 m N b).natDegree ≤ ∑ v ∈ N, m v := by
  exact le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ => natDegreeLeM_2 (b v) (m v))

theorem mulEqElimSplit (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    onePoint_17 (fun v => 2 * n v) N b = elimSplit n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

theorem sumMembership_21 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (hvImpl : v ∈ N) :
    AevalNormCondition (b v) (∑ w ∈ N, m w) (m v) (onePoint_17 m N b) := by
  classical
  have h := AevalNormCondition.mul (natDegreeLeM_2 (b v) (m v)) (natDegreeLeSum_2 m (N.erase v) b) (onePoint_25 (b v) (m v))
    (onePoint_18 (b v) _ (onePoint_17 m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m hvImpl, onePoint_17, Finset.mul_prod_erase N (fun w => natDegreeNeEval (b w) ^ m w) hvImpl] at h

theorem dEqNatDegree_2 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, AevalNormCondition (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = onePoint_17 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [onePoint_17]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, hD, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).dEqNatDegree h0 hq
    have hb' : Set.InjOn b s := hb.mono (by simp)
    have h1 : ∀ w ∈ s, AevalNormCondition (b w) e1 (m w) r1 := fun w hw => by
      have hNeInProof : b a ≠ b w := fun e => ha (by
        rw [hb (by simp) (by simp [hw]) e]; exact hw)
      have := h w (Finset.mem_insert_of_mem hw)
      rw [hD] at this
      exact AevalNormCondition.locDvdOfDvdMulLeft hNeInProof hr1 this
    obtain ⟨e, r, he, hr, rfl⟩ := ih hb' (right_ne_zero_of_mul h0) hr1 h1
    refine ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, ?_⟩
    simp only [onePoint_17, Finset.prod_insert ha, mul_assoc]

end ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory
