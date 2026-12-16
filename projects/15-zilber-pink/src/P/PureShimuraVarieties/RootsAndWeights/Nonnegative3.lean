import P.PureShimuraVarieties.RootsAndWeights.ValuationBoundLeInduction

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT
open Matrix Finset PureShimura.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {u v p q : ι → ℤ} {P : (ι → ℤ) → Prop}

variable (M) in
def ratFuncEqTop (i : ι) (v : ι → ℤ) : ι → ℤ := v - Pi.single i ((v ᵥ* M) i)
theorem singleInProof_3 (i : ι) : SubmonoidMatrixSubmoduleIdealData M (Pi.single i 1) := ⟨i, 0, .z, (sub_zero _).symm⟩
theorem singleIdentity_171 (i j : ι) (m : ι → ℤ) : Pi.single i 1 - (m + Pi.single j ((M i - m ᵥ* M) j)) = ratFuncEqTop M j (Pi.single i 1 - m) := by
  rw [ratFuncEqTop, sub_vecMul, single_one_vecMul, sub_add_eq_sub_sub]; rfl
theorem singleIdentitySingle (h : SubmonoidMatrixSubmoduleIdealData M v) (j : ι) : SubmonoidMatrixSubmoduleIdealData M (ratFuncEqTop M j v) :=
  let ⟨i, m, o, e⟩ := h; ⟨i, _, o.s m j, e ▸ (singleIdentity_171 i j m).symm⟩
theorem subZeroSingle (a : ∀ i, P (Pi.single i 1)) (c : ∀ v i, P v → P (ratFuncEqTop M i v)) (h : SubmonoidMatrixSubmoduleIdealData M v) : P v := by
  obtain ⟨i, m, o, rfl⟩ := h
  induction o with
  | z => exact (sub_zero (Pi.single i 1 : ι → ℤ)).symm ▸ a i
  | s m j _ ih => exact (singleIdentity_171 i j m).symm ▸ c _ j ih
theorem matrixMatrixMembership (t : ∀ i, M i i = 2) (h : SubmonoidMatrixSubmoduleIdealData M v) : SubmonoidMatrixSubmoduleIdealData M (-v) := subZeroSingle (P := fun v => SubmonoidMatrixSubmoduleIdealData M (-v))
  (fun i => by convert singleIdentitySingle (singleInProof_3 (M := M) i) i using 1; ext j; by_cases q : j = i <;> simp [ratFuncEqTop, q, t])
  (fun v i k => by convert singleIdentitySingle k i using 1; rw [ratFuncEqTop, ratFuncEqTop, neg_vecMul, Pi.neg_apply, Pi.single_neg]; abel) h
theorem vIdentity_46 (t : ∀ i, M i i = 2) (i : ι) : ratFuncEqTop M i (ratFuncEqTop M i v) = v := by
  ext j; by_cases q : j = i <;> simp [ratFuncEqTop, q, t, sub_vecMul]; ring
theorem singleIdentity_24 (i : ι) : ratFuncEqTop M i v ⬝ᵥ p = v ⬝ᵥ p - (v ᵥ* M) i * p i := by rw [ratFuncEqTop, sub_dotProduct, single_dotProduct]
theorem oneBound_83 (h : TwoNegCondition_2 M p) (i : ι) : |p i| ≤ 1 := by simpa using h _ (singleInProof_3 i)
theorem conMulLeftCancelEq (h : TwoNegPosLieSubalgebraData M) (s : Mᵀ = M) {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ι → R}
    (e : ∀ i j, (M i j : R) * d j = M j i * d i) (i j : ι) : d j = d i :=
  (h.con {j | d j = d i} ⟨i, rfl⟩ fun a k b z => (mul_left_cancel₀ (Int.cast_ne_zero.2 z)
    ((e a b).trans (congrArg (fun x : ℤ => (x : R) * d a) (congrFun₂ s a b)))).trans k).ge trivial
variable (M) in
structure AevalIffSymPosSingleDotProductData (N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ) : Prop where
  aevalIff_3 : TwoNegPosLieSubalgebraData M
  sym : Mᵀ = M
  pos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v
  bindEqAdd : ∀ p, ∃ (δ : ℤ) (v : ι → ℤ), 0 < δ ∧ M *ᵥ v = δ • p
  mvPolynomialNeAeval : ∀ p q, N p q = N q p
  rtImpl : ∀ v p, N (M *ᵥ v) p = (v ⬝ᵥ p : ℤ)
theorem existsPosNeIff (h : TwoNegPosLieSubalgebraData M) (s : Mᵀ = M) : ∃ N, AevalIffSymPosSingleDotProductData M N := by
  obtain ⟨d, d1, d2⟩ := h.pos
  have psImpl : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v := fun v n => by
    obtain ⟨i, -⟩ := Function.ne_iff.1 n
    have := d2.dotProduct_mulVec_pos n
    rw [show d = fun _ => d i from funext (conMulLeftCancelEq h s (fun a b => by simpa using d2.1.apply b a) i), ← mulVec_mulVec,
      diagonal_const_mulVec, mulVec_smul, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left (d1 i)).1 this
  have dt : M.det ≠ 0 := fun z => let ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 z; by simpa [e] using psImpl v n
  have cm : ∀ p q, p ⬝ᵥ adjugate M *ᵥ q = q ⬝ᵥ adjugate M *ᵥ p := fun p q => by
    rw [dotProduct_mulVec, ← mulVec_transpose, adjugate_transpose, s, dotProduct_comm]
  refine ⟨LinearMap.mk₂ ℤ (fun p q => (p ⬝ᵥ adjugate M *ᵥ q : ℤ) / M.det) (by simp [add_div]) (fun c m n => by
    rw [smul_dotProduct]; simp [mul_div_assoc]) (by simp [mulVec_add, add_div]) (fun c m n => by
    rw [mulVec_smul, dotProduct_smul]; simp [mul_div_assoc]), h, s, psImpl, fun p => ⟨_, M.det • adjugate M *ᵥ p,
    mul_self_pos.2 dt, by rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mul_smul]⟩,
    fun p q => congrArg (fun x : ℤ => (x : ℚ) / M.det) (cm p q), fun v p => ?_⟩
  rw [LinearMap.mk₂_apply, cm, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_comm, smul_eq_mul,
    Int.cast_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 dt)]
variable (M) in
def matrixInProof_55 (a b : ℤ) : Prop := ∃ (θ : ι → ℤ) (Y : ι → ι → ℤ), θ ⬝ᵥ M *ᵥ θ = 2 ∧
  ∀ i, 1 ≤ θ i ∧ (θ i = 1 → M *ᵥ Y i = (12 : ℤ) • Pi.single i 1 ∧ a ≤ Y i i ∧ Y i i ≤ b)

namespace AevalIffSymPosSingleDotProductData
variable {N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ} (h : AevalIffSymPosSingleDotProductData M N)
include h
theorem zModMatrix (v : ι → ℤ) : v ᵥ* M = M *ᵥ v := by rw [← mulVec_transpose, h.sym]
theorem supportEqUpdate (u v : ι → ℤ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by rw [dotProduct_mulVec, h.zModMatrix, dotProduct_comm]
theorem row (i : ι) : M *ᵥ Pi.single i 1 = M i := by rw [← h.zModMatrix, single_one_vecMul]; rfl
theorem valuePosCastPosEq (v p : ι → ℤ) : N p (M *ᵥ v) = (v ⬝ᵥ p : ℤ) := (h.mvPolynomialNeAeval _ _).trans (h.rtImpl v p)
theorem valuePos_20 (n : p ≠ 0) : 0 < N p p := by
  obtain ⟨δ, v, d, e⟩ := h.bindEqAdd p
  have a := h.rtImpl v (M *ᵥ v)
  have b : (0 : ℚ) < (v ⬝ᵥ M *ᵥ v : ℤ) := Int.cast_pos.2 (h.pos v fun z => smul_ne_zero d.ne' n (by rw [← e, z, mulVec_zero]))
  rw [← a, e, map_smul, map_smul, LinearMap.smul_apply] at b
  exact (smul_pos_iff_of_pos_left d).1 ((smul_pos_iff_of_pos_left d).1 b)
theorem aevalIff (n : N p p ≤ 0) : p = 0 := by_contra fun z => (h.valuePos_20 z).not_ge n
theorem nonnegativeInProof (p : ι → ℤ) : 0 ≤ N p p := le_of_not_gt fun n => by simp [h.aevalIff n.le] at n
theorem sNeMass (a b : ℤ) (p q : ι → ℤ) : N (a • p + b • q) (a • p + b • q) = a ^ 2 * N p p + 2 * a * b * N p q + b ^ 2 * N q q := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.mvPolynomialNeAeval q p]
  simp only [zsmul_eq_mul]
  ring
theorem reflImpl (a : v ⬝ᵥ M *ᵥ v = 2) : N (p - (v ⬝ᵥ p) • M *ᵥ v) (p - (v ⬝ᵥ p) • M *ᵥ v) = N p p := by
  have := h.sNeMass 1 (-(v ⬝ᵥ p)) p (M *ᵥ v)
  rw [one_smul, neg_smul, ← sub_eq_add_neg, h.rtImpl, h.valuePosCastPosEq, a] at this
  rw [this]; push_cast; ring
theorem eeImpl (i : ι) : Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single i 1 = 2 := by rw [h.row, single_dotProduct, h.aevalIff_3.two, one_mul]
theorem subIdentity_175 (i : ι) : v ⬝ᵥ (p - p i • M i) = ratFuncEqTop M i v ⬝ᵥ p := by
  rw [singleIdentity_24, dotProduct_sub, dotProduct_smul, ← h.row, h.supportEqUpdate, single_dotProduct, h.zModMatrix, one_mul, smul_eq_mul, mul_comm]
theorem cardEqT (i : ι) (u v : ι → ℤ) : ratFuncEqTop M i u ⬝ᵥ M *ᵥ ratFuncEqTop M i v = u ⬝ᵥ M *ᵥ v := by
  nth_rw 2 [← vIdentity_46 (v := u) h.aevalIff_3.two i]
  rw [← h.subIdentity_175 (v := ratFuncEqTop M i u), ← h.row, ← mulVec_smul, ← mulVec_sub, ← Pi.single_smul, smul_eq_mul, mul_one, ← h.zModMatrix v]; rfl
theorem nonnegativeTransEqEq (r : SubmonoidMatrixSubmoduleIdealData M v) : v ⬝ᵥ M *ᵥ v = 2 := subZeroSingle (P := fun v => v ⬝ᵥ M *ᵥ v = 2) h.eeImpl (fun v i k => (h.cardEqT i v v).trans k) r
theorem pderivGtComapIdentity (n : N p p < 2) : TwoNegCondition_2 M p := fun v r => by
  have := (h.nonnegativeInProof _).trans_eq (h.sNeMass 2 (-(v ⬝ᵥ p)) p (M *ᵥ v))
  rw [h.rtImpl, h.valuePosCastPosEq, h.nonnegativeTransEqEq r] at this
  have k : (v ⬝ᵥ p) ^ 2 < 2 ^ 2 := by rify; qify at this; exact_mod_cast (by push_cast at this; linarith : ((v ⬝ᵥ p : ℤ) : ℚ) ^ 2 < 4)
  exact Int.lt_add_one_iff.1 (abs_lt_of_sq_lt_sq k zero_le_two)
theorem starIdentity (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : 2 ≤ u ⬝ᵥ M *ᵥ v) : u = v := by_contra fun n => by
  have := h.pos _ (sub_ne_zero.2 n)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h.supportEqUpdate v u] at this
  omega
theorem vIdentity_2 (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : u ⬝ᵥ M *ᵥ v ≤ -2) : -u = v :=
  h.starIdentity (by simpa [mulVec_neg] using a) b (by rw [neg_dotProduct]; omega)
theorem natAbsStrongInductionOn (a : v ⬝ᵥ M *ᵥ v = 2) : SubmonoidMatrixSubmoduleIdealData M v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (M *ᵥ v) i)
    (sum_const_zero.trans_lt (two_pos.trans_eq a.symm))
  by_cases q : 2 ≤ (M *ᵥ v) i
  · exact h.starIdentity (h.eeImpl i) a (by simpa using q) ▸ singleInProof_3 i
  by_cases q' : (M *ᵥ v) i ≤ -2
  · exact h.vIdentity_2 (h.eeImpl i) a (by simpa using q') ▸ matrixMatrixMembership h.aevalIff_3.two (singleInProof_3 i)
  have l : (ratFuncEqTop M i v i).natAbs < (v i).natAbs := by
    rw [ratFuncEqTop, Pi.sub_apply, Pi.single_eq_same, h.zModMatrix]
    obtain k | k | k : (M *ᵥ v) i = 1 ∨ (M *ᵥ v) i = 0 ∨ (M *ᵥ v) i = -1 := by omega
    all_goals rw [k] at p ⊢; omega
  refine vIdentity_46 (v := v) h.aevalIff_3.two i ▸ singleIdentitySingle (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, l⟩) ((h.cardEqT i v v).trans a) rfl) i
  by_cases k : j = i
  exacts [k ▸ l.le, by simp [ratFuncEqTop, k]]
theorem rangeInclusionSingleIdentity (c : ∀ v i, P v → P (ratFuncEqTop M i v)) {i : ι} (a : P (Pi.single i 1)) (r : SubmonoidMatrixSubmoduleIdealData M v) : P v := by
  refine subZeroSingle (fun j => (h.aevalIff_3.con {j | P (Pi.single j 1)} ⟨i, a⟩ fun i a j z => ?_).ge trivial) c r
  by_cases d : i = j
  · exact d ▸ a
  have k : ∀ i j, i ≠ j → M i j ≤ -1 → M i j = -1 := fun i j d l => by_contra fun n => by
    simpa [d] using congrFun (h.vIdentity_2 (h.eeImpl i) (h.eeImpl j) (by rw [h.supportEqUpdate, h.row, single_dotProduct]; omega)) i
  have := nullConditionAdjugate h.aevalIff_3 d z
  refine (congrArg P (funext fun l => ?_)).mp (c _ i (c _ j a))
  simp only [ratFuncEqTop, sub_vecMul, single_vecMul, Pi.sub_apply, Pi.smul_apply, row_apply, h.aevalIff_3.two, k i j d this.1,
    k j i (Ne.symm d) this.2, Pi.single_apply, smul_eq_mul]
  split_ifs <;> omega
theorem mvPolynomialEqAdjoin (c : ∀ p i, P (p - p i • M i) → P p) (a : ∀ p, TwoNegCondition_2 M p → 0 ≤ p → P p) (m : TwoNegCondition_2 M p) : P p := by
  obtain ⟨δ, ρ, d, e⟩ := h.bindEqAdd 1
  induction k : (∑ i, |ρ i| - ρ ⬝ᵥ p).toNat using Nat.strong_induction_on generalizing p with | _ n ih => ?_
  by_cases z : 0 ≤ p
  · exact a p m z
  obtain ⟨i, l⟩ := not_forall.1 z
  have m' : TwoNegCondition_2 M (p - p i • M i) := fun v r => h.subIdentity_175 i ▸ m _ (singleIdentitySingle r i)
  have b : ρ ⬝ᵥ (p - p i • M i) ≤ ∑ i, |ρ i| := sum_le_sum fun j _ => (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (oneBound_83 m' j)))
  refine c p i (ih _ ?_ m' rfl)
  have := mul_neg_of_pos_of_neg d (not_le.1 l)
  rw [h.subIdentity_175, singleIdentity_24, h.zModMatrix, e, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at b ⊢
  omega
theorem trdegEqCardinal {a b : ℤ} (t : matrixInProof_55 M a b) (m : TwoNegCondition_2 M p) : N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b := by
  obtain ⟨θ, Y, t1, t2⟩ := t
  refine h.mvPolynomialEqAdjoin (P := fun p => N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b) (fun p i k => ?_) (fun p m z => ?_) m
  · have := h.reflImpl (p := p) (h.eeImpl i)
    rw [single_dotProduct, one_mul, h.row] at this
    exact this ▸ k
  refine (em (p = 0)).imp (fun e => by simp [e]) fun n => ?_
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have l := (abs_le.1 (m θ (h.natAbsStrongInductionOn t1))).2
  have g : ∀ j, p j ≤ θ j * p j := fun j => le_mul_of_one_le_left (z j) (t2 j).1
  have p1 : p i = 1 := (abs_le.1 (oneBound_83 m i)).2.antisymm ((z i).lt_of_ne' n)
  obtain rfl : p = Pi.single i 1 := funext fun j => by
    by_cases q : j = i
    · rw [q, p1, Pi.single_eq_same]
    · have := (add_le_sum (f := fun j => θ j * p j) (fun j _ => (z j).trans (g j)) (mem_univ j) (mem_univ i) q).trans l
      rw [Pi.single_eq_of_ne q]
      exact le_antisymm (by linarith [g i, g j]) (z j)
  obtain ⟨y1Impl, y2⟩ := (t2 i).2 (le_antisymm (by simpa using l) (t2 i).1)
  have := h.rtImpl (Y i) (Pi.single i 1)
  rw [y1Impl, map_smul, LinearMap.smul_apply, zsmul_eq_mul, dotProduct_single, mul_one, Int.cast_ofNat] at this
  rw [this]; exact_mod_cast y2
theorem singleEqSub (ϖ m : ι → ℤ) (i : ι) : ϖ - (m + Pi.single i ((ϖ - m ᵥ* M) i)) ᵥ* M = ϖ - m ᵥ* M - (ϖ - m ᵥ* M) i • M i := by
  rw [add_vecMul, single_vecMul, sub_add_eq_sub_sub]; rfl
theorem neIffSubIdentity (t : KeepKeepData M q p) (n : p ≠ 0) : TwoNegCondition_2 Mᵀ q := fun v r => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  simpa using h.rangeInclusionSingleIdentity (P := fun v => ∀ m, SingleLieSubalgebraCases M q m → |v ⬝ᵥ (q - m ᵥ* M)| ≤ 1) (i := i) (fun v j k m o => by
    rw [← h.subIdentity_175, ← h.singleEqSub]; exact k _ (o.s m j)) (fun m o => by
    have a := t _ _ (o.s m i) o
    have b := t _ _ o (o.s m i)
    rw [add_sub_cancel_left, single_dotProduct] at a
    rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at b
    rw [single_dotProduct, one_mul]
    exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs n)).trans ((abs_mul _ _).symm.trans_le (abs_le'.2 ⟨a, b⟩)))
    (h.sym ▸ r) 0 .z
end AevalIffSymPosSingleDotProductData

end PureShimura.LT
