import P.PureShimuraVarieties.RootsAndWeights.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : submoduleZMod_13 r} {s : Finset (submoduleZMod_13 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem matrixEqN {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]
theorem n2Impl (a : ℤ) : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
variable (A col) in
def bbImpl (v u : submoduleZMod_13 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i
theorem colEqOne : bbImpl A col v u * bbImpl A col v u = 1 := n2Impl _
theorem colIdentity_9 : mvPolynomialPolynomial_3 A ϖ col (u + v) m = mvPolynomialPolynomial_3 A ϖ col u m * mvPolynomialPolynomial_3 A ϖ col v m := by
  simp only [mvPolynomialPolynomial_3, Pi.add_apply, add_mul, sum_add_distrib, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
theorem SubmoduleMatrixCondition.existsCharZeroIsAlgClosed (h : SubmoduleMatrixCondition A I v) : SubmoduleMatrixCondition A I (-v) := ⟨by simpa [mulVec_neg] using h.1, fun i a => by simp [h.2 i a]⟩
theorem SubmoduleMatrixCondition.mono {I' : Finset (Fin r)} (h : SubmoduleMatrixCondition A I v) (l : I ⊆ I') : SubmoduleMatrixCondition A I' v := ⟨h.1, fun i a => h.2 i fun b => a (l b)⟩
theorem SubmoduleMatrixCondition.ex (h : SubmoduleMatrixCondition A I v) : ∃ i ∈ I, 0 < v i * (A *ᵥ v) i := by
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (A *ᵥ v) i)
    (by rw [sum_const_zero]; exact two_pos.trans_eq h.1.symm)
  exact ⟨i, by_contra fun n => by simp [h.2 i n] at p, p⟩
theorem SubmoduleMatrixCondition.primrecSucc (h : SubmoduleMatrixCondition A I v) : primrecSucc I v = 0 := sum_eq_zero fun i a => h.2 i (mem_compl.1 a)
theorem primrecSuccIdentity_7 : primrecSucc I (u + v) = primrecSucc I u + primrecSucc I v := sum_add_distrib
theorem idealMembership_3 (h : SubmoduleMatrixCondition A I v) : submoduleZMod_4 A ϖ s col v ∈ ofRealIdentity_4 A ϖ s col I := Submodule.subset_span (.inl ⟨v, h, rfl⟩)
variable (A ϖ s) in
def matrixCardIdentity (v : submoduleZMod_13 r) : PrimrecConstCondition s := ringHomEqSupport fun p => v ⬝ᵥ wt A ϖ p
theorem singleEqDiagonal_3 : matrixCardIdentity A ϖ s (Pi.single i 1) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by simp [matrixCardIdentity, ringHomEqSupport]
theorem colMembership (h : ∀ i ∉ I, v i = 0) : matrixCardIdentity A ϖ s v ∈ ofRealIdentity_4 A ϖ s col I := by
  rw [show matrixCardIdentity A ϖ s v = ∑ i, (v i : ℂ) • diagonal fun p : s => (wt A ϖ p i : ℂ) from Matrix.ext fun p q => by
    by_cases e : p = q <;> simp [matrixCardIdentity, ringHomEqSupport, e, dotProduct, Matrix.sum_apply]]
  refine sum_mem fun i _ => ?_
  by_cases a : i ∈ I
  exacts [Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, a, rfl⟩)), by simp [h i a]]
theorem colLeP {P : Submodule ℂ (PrimrecConstCondition s)} (a : ∀ v, SubmoduleMatrixCondition A I v → submoduleZMod_4 A ϖ s col v ∈ P) (b : ∀ i ∈ I, matrixCardIdentity A ϖ s (Pi.single i 1) ∈ P) :
    ofRealIdentity_4 A ϖ s col I ≤ P := Submodule.span_le.2 (by
  rintro _ (⟨v, h, rfl⟩ | ⟨i, h, rfl⟩)
  exacts [a v h, Set.mem_of_eq_of_mem singleEqDiagonal_3.symm (b i h)])
theorem diagonalEqSubmoduleZMod {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d' q) :
    diagonal d * submoduleZMod_4 A ϖ s col v = submoduleZMod_4 A ϖ s col v * diagonal d' := Matrix.ext fun p q => by
  simp only [diagonal_mul, mul_diagonal, submoduleZMod_4, of_apply]
  split_ifs with e
  exacts [h p q e ▸ mul_comm _ _, by simp]
theorem submoduleZModIdentity_7 {d : s → ℤ} {c : ℤ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d q + c) :
    ringHomEqSupport d * submoduleZMod_4 A ϖ s col v - submoduleZMod_4 A ϖ s col v * ringHomEqSupport d = (c : ℂ) • submoduleZMod_4 A ϖ s col v := by
  rw [ringHomEqSupport, diagonalEqSubmoduleZMod (d' := fun q => d q + c) fun p q e => by rw [h p q e, Int.cast_add], ← mul_sub, diagonal_sub]
  simp [← smul_eq_mul_diagonal]

namespace submoduleInProof_90
variable (w : submoduleInProof_90 A ϖ s col)
include w
theorem zModMatrix (v : submoduleZMod_13 r) : v ᵥ* A = A *ᵥ v := by rw [← mulVec_transpose, w.sym]
theorem supportEqUpdate (u v : submoduleZMod_13 r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, w.zModMatrix, dotProduct_comm]
theorem expInProof_15 (m v : submoduleZMod_13 r) : wt A ϖ (m + v) = wt A ϖ m - A *ᵥ v := by rw [wt, wt, add_vecMul, w.zModMatrix v, sub_sub]
theorem existsFderivContDiff (v : submoduleZMod_13 r) (i : Fin r) (c : ℤ) : v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i := by rw [w.supportEqUpdate, single_dotProduct]
theorem aevalEqSupport (i : Fin r) (c : ℤ) : (A *ᵥ Pi.single i c) i = 2 * c := by simp [w.two]
theorem sNeMass (u v : submoduleZMod_13 r) : (u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w.supportEqUpdate v u]; ring
theorem singleInProof_10 (a : i ∈ I) {c : ℤ} (h : ∀ i ∉ I, v i = 0) (n : v ⬝ᵥ A *ᵥ v + 2 * (c * (A *ᵥ v) i) + c * (2 * c) = 2) :
    SubmoduleMatrixCondition A I (v + Pi.single i c) := ⟨by rwa [w.sNeMass, w.existsFderivContDiff, w.existsFderivContDiff, w.aevalEqSupport], fun j b => by simp [h j b, ne_of_mem_of_not_mem a b]⟩
theorem singleInProof_3 (a : i ∈ I) : SubmoduleMatrixCondition A I (Pi.single i 1) := by simpa using w.singleInProof_10 (v := 0) (c := 1) a (by simp) (by simp)
theorem adjoinEqTop {P : submoduleZMod_13 r → Prop} (z : P 0) (h : ∀ m ∈ s, ∀ i, wt A ϖ m i = 1 → P m → P (m + Pi.single i 1)) : ∀ m ∈ s, P m := by
  classical
  by_contra! n
  obtain ⟨m, a, b⟩ := exists_min_image {m ∈ s | ¬ P m} (fun m => ∑ i, m i) (n.imp fun m => mem_filter.2)
  obtain ⟨a, c⟩ := mem_filter.1 a
  obtain ⟨i, e⟩ := w.totalDegreeIffEval m a fun e => c (e ▸ z)
  have k := e ▸ w.ratFuncEqTop m a i
  have := b _ (mem_filter.2 ⟨k, fun q => c (by
    simpa [add_assoc, ← Pi.single_add] using h _ k i (by rw [w.expInProof_15, Pi.sub_apply, w.aevalEqSupport, e]; rfl) q)⟩)
  simp [sum_add_distrib] at this
theorem differentiableGtEval (a : m ∈ s) (b : m + v ∈ s) : 2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v := by
  have k := w.adjoinEqTop (P := fun m => 2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m) (by simp) fun m _ i e q => by
    rw [wt, w.zModMatrix, Pi.sub_apply] at e
    rw [w.sNeMass, w.existsFderivContDiff, w.existsFderivContDiff, w.aevalEqSupport, add_dotProduct, single_dotProduct]
    omega
  have := k _ b
  rw [w.sNeMass, add_dotProduct, w.supportEqUpdate m v] at this
  rw [wt, w.zModMatrix, dotProduct_sub]
  linarith [k _ a]
theorem rangeInclusionSingleIdentity {P : submoduleZMod_13 r → Prop} (z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → P (Pi.single i c)) (h : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 →
    ∀ v, SubmoduleMatrixCondition A I v → c * (A *ᵥ v) i = -1 → P v → P (v + Pi.single i c)) (a : SubmoduleMatrixCondition A I v) : P v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, b, p⟩ := a.ex
  obtain ⟨c, c1, c2, c3Impl⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ 0 < c * (A *ᵥ v) i ∧ (v i + -c).natAbs < (v i).natAbs := by
    rcases mul_pos_iff.1 p with p | p
    exacts [⟨1, .inl rfl, by omega, by omega⟩, ⟨-1, .inr rfl, by omega, by omega⟩]
  have k : v = v + Pi.single i (-c) + Pi.single i c := by simp [add_assoc, ← Pi.single_add]
  rw [k]
  by_cases q : v + Pi.single i (-c) = 0
  · rw [q, zero_add]; exact z i b c c1
  have := w.pos _ q
  rw [w.sNeMass, w.existsFderivContDiff, w.existsFderivContDiff, w.aevalEqSupport, a.1] at this
  have t := w.singleInProof_10 (c := -c) b a.2 (by rw [a.1]; rcases c1 with rfl | rfl <;> omega)
  refine h i b c c1 _ t ?_ (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, by simpa using c3Impl⟩) t rfl)
  · rw [mulVec_add, Pi.add_apply, w.aevalEqSupport]
    rcases c1 with rfl | rfl <;> omega
  · by_cases q : j = i
    exacts [by simpa [q] using c3Impl.le, by simp [q]]
theorem cardLeMinpoly (h : SubmoduleMatrixCondition A I v) : ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s) := by
  have z : ∀ i c, c = 1 ∨ c = -1 → ∀ m ∈ s, c * wt A ϖ m i ≤ 1 ∧ (c * wt A ϖ m i = 1 → m + Pi.single i c ∈ s) := fun i c a m b => by
    have := abs_le.1 (w.valuationLePow m b i)
    exact ⟨by rcases a with rfl | rfl <;> omega, fun e => (by rcases a with rfl | rfl <;> omega : wt A ϖ m i = c) ▸ w.ratFuncEqTop m b i⟩
  refine w.rangeInclusionSingleIdentity (P := fun v => ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s))
    (fun i _ c a => by simpa only [single_dotProduct] using z i c a) (fun i _ c a v _ e ih m b => ?_) h
  rw [add_dotProduct, single_dotProduct]
  have k := ih m b
  rcases (z i c a m b).1.eq_or_lt with q | q
  · have := ih _ ((z i c a m b).2 q)
    rw [w.expInProof_15, dotProduct_sub, w.existsFderivContDiff, add_right_comm, add_assoc] at this
    exact ⟨by omega, fun t => this.2 (by omega)⟩
  · exact ⟨by omega, fun t => add_assoc m _ _ ▸ (z i c a _ (k.2 (by omega))).2 (by rw [w.expInProof_15, Pi.sub_apply, mul_sub]; omega)⟩
theorem up (h : SubmoduleMatrixCondition A I v) (a : m ∈ s) : (m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1) ∧ -1 ≤ v ⬝ᵥ wt A ϖ m ∧ v ⬝ᵥ wt A ϖ m ≤ 1 :=
  ⟨⟨fun b => by have := w.differentiableGtEval a b; rw [h.1] at this; omega, (w.cardLeMinpoly h m a).2⟩,
    by have := (w.cardLeMinpoly h.existsCharZeroIsAlgClosed m a).1; rw [neg_dotProduct] at this; omega, (w.cardLeMinpoly h m a).1⟩
theorem colIdentity_2 : mvPolynomialPolynomial_3 A ϖ col v (m + u) = mvPolynomialPolynomial_3 A ϖ col v m * bbImpl A col v u := by
  rw [mvPolynomialPolynomial_3, mvPolynomialPolynomial_3, bbImpl, ← zpow_add₀ (by norm_num)]
  exact matrixEqN ⟨-∑ i ∈ col, v i * (A *ᵥ u) i, by simp only [w.expInProof_15, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring⟩
theorem colIdentity_24 : bbImpl A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * bbImpl A col v u := by
  rw [bbImpl, bbImpl, ← zpow_add₀ (by norm_num)]
  refine matrixEqN ((congrArg Even (?_ : _ = ∑ i, ∑ j, u i * (A i j * v j) * ((if i ∈ col then 1 else 0) -
    (1 + if j ∈ col then 1 else 0)))).mpr (even_sum _ fun i _ => even_sum _ fun j _ => ?_))
  · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_one, mul_zero, mulVec, dotProduct, mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    congr 2
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← congrFun₂ w.sym j i, transpose_apply]; ring)
  by_cases e : i = j
  · rw [e, w.two]
    exact ((even_two.mul_right _).mul_left _).mul_right _
  by_cases z : A i j = 0
  · simp [z]
  · refine Even.mul_left ?_ _
    simp only [w.col i j e z]
    by_cases q : j ∈ col <;> simp [q]
theorem XXImpl (p q : s) : (submoduleZMod_4 A ϖ s col u * submoduleZMod_4 A ϖ s col v) p q =
    if p.1 + u ∈ s then bbImpl A col v u * submoduleZMod_4 A ϖ s col (u + v) p q else 0 := by
  rw [mul_apply]
  split_ifs with a
  · rw [sum_eq_single ⟨_, a⟩ (fun k _ n => by simp [submoduleZMod_4, mt Subtype.ext n]) (by simp)]
    simp only [submoduleZMod_4, of_apply, if_true, add_assoc, w.colIdentity_2, colIdentity_9]
    split_ifs <;> ring
  · exact sum_eq_zero fun k _ => by simp [submoduleZMod_4, ne_of_mem_of_not_mem k.2 a]
theorem colIdentity (a : SubmoduleMatrixCondition A I u) (b : SubmoduleMatrixCondition A I v) (c : -1 ≤ u ⬝ᵥ A *ᵥ v) : submoduleZMod_4 A ϖ s col u * submoduleZMod_4 A ϖ s col v - submoduleZMod_4 A ϖ s col v * submoduleZMod_4 A ϖ s col u =
    (if u ⬝ᵥ A *ᵥ v = -1 then bbImpl A col v u else 0) • submoduleZMod_4 A ϖ s col (u + v) := Matrix.ext fun p q => by
  by_cases e : q.1 = p.1 + (u + v)
  · have := w.differentiableGtEval p.2 (e ▸ q.2)
    obtain ⟨a1, a2, a3⟩ := w.up a p.2
    obtain ⟨b1Impl, b2Impl, b3Impl⟩ := w.up b p.2
    rw [w.sNeMass, a.1, b.1, add_dotProduct] at this
    simp only [Matrix.sub_apply, w.XXImpl, a1, b1Impl, add_comm v u, w.colIdentity_24 (u := u) (v := v), Matrix.smul_apply, smul_eq_mul]
    obtain h | h : u ⬝ᵥ A *ᵥ v = -1 ∨ u ⬝ᵥ A *ᵥ v = 0 := by omega
    all_goals simp only [h]; split_ifs <;> first | omega | contradiction | simp
  · simp only [Matrix.sub_apply, w.XXImpl, add_comm v u]
    simp [submoduleZMod_4, e]
theorem submoduleZModEqCol : (submoduleZMod_4 A ϖ s col v)ᵀ = bbImpl A col (-v) v • submoduleZMod_4 A ϖ s col (-v) := Matrix.ext fun p q => by
  simp only [submoduleZMod_4, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_add_neg_iff_add_eq, eq_comm (a := p.1)]
  split_ifs with e
  · rw [← e, w.colIdentity_2, mul_left_comm, colEqOne, mul_one]
    exact matrixEqN ⟨_, by simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, sub_neg_eq_add]; rfl⟩
  · simp
theorem submoduleZModIdentity_11 (h : SubmoduleMatrixCondition A I v) : submoduleZMod_4 A ϖ s col v * (submoduleZMod_4 A ϖ s col v)ᵀ = inlGtInr {p | v ⬝ᵥ wt A ϖ p.1 = 1} ∧
    (submoduleZMod_4 A ϖ s col v)ᵀ * submoduleZMod_4 A ϖ s col v = inlGtInr {p | v ⬝ᵥ wt A ϖ p.1 = -1} ∧ submoduleZMod_4 A ϖ s col v * submoduleZMod_4 A ϖ s col v = 0 := by
  have z : submoduleZMod_4 A ϖ s col 0 = 1 := Matrix.ext fun p q => by simp [submoduleZMod_4, mvPolynomialPolynomial_3, one_apply, eq_comm]
  have k : bbImpl A col v (-v) = bbImpl A col (-v) v := by simp [bbImpl, mulVec_neg]
  refine ⟨Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases e : p = q <;> simp [w.submoduleZModEqCol, w.XXImpl, z, (w.up h q.2).1, inlGtInr, e, colEqOne]
  · by_cases e : p = q <;> simp [w.submoduleZModEqCol, w.XXImpl, z, (w.up h.existsCharZeroIsAlgClosed q.2).1, inlGtInr, e, colEqOne, k, neg_eq_iff_eq_neg]
  · have : q.1 ≠ p.1 + (v + v) := fun e => by
      have := w.differentiableGtEval p.2 (e ▸ q.2)
      rw [w.sNeMass, h.1, add_dotProduct] at this
      have := (w.up h p.2).2.2
      omega
    rw [w.XXImpl]
    simp [submoduleZMod_4, this]
theorem submoduleZModIdentity_14 (h : SubmoduleMatrixCondition A I v) : submoduleZMod_4 A ϖ s col v * (submoduleZMod_4 A ϖ s col v)ᵀ - (submoduleZMod_4 A ϖ s col v)ᵀ * submoduleZMod_4 A ϖ s col v = matrixCardIdentity A ϖ s v := by
  rw [(w.submoduleZModIdentity_11 h).1, (w.submoduleZModIdentity_11 h).2.1, inlGtInr, inlGtInr, diagonal_sub]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨-, a, b⟩ := w.up h p.2
  simp only [mem_filter, mem_univ, true_and]
  generalize v ⬝ᵥ wt A ϖ p.1 = x at a b
  interval_cases x <;> simp
theorem submoduleZModIdentity : matrixCardIdentity A ϖ s u * submoduleZMod_4 A ϖ s col v - submoduleZMod_4 A ϖ s col v * matrixCardIdentity A ϖ s u = ((u ⬝ᵥ A *ᵥ v : ℤ) : ℂ) • submoduleZMod_4 A ϖ s col v :=
  submoduleZModIdentity_7 fun p q e => by rw [e, w.expInProof_15, dotProduct_sub, sub_add_cancel]
theorem submoduleZModMemCol (h : SubmoduleMatrixCondition A I v) : (submoduleZMod_4 A ϖ s col v)ᵀ ∈ ofRealIdentity_4 A ϖ s col I := w.submoduleZModEqCol ▸ Submodule.smul_mem _ _ (idealMembership_3 h.existsCharZeroIsAlgClosed)
theorem submoduleZModEqSingle (p q : s) : submoduleZMod_4 A ϖ s col (Pi.single i 1) p q = if q.1 = p.1 + Pi.single i 1 then 1 else 0 := by
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  have := (w.up (w.singleInProof_3 (mem_univ i)) p.2).1.1 (e ▸ q.2)
  rw [single_dotProduct, one_mul] at this
  rw [mvPolynomialPolynomial_3, sum_eq_zero fun j _ => by by_cases q : j = i <;> simp [q, this], zpow_zero]
theorem expBound_6 (i : Fin r) : ∃ m ∈ s, wt A ϖ m i = 1 := by
  classical
  have := (w.con.2 {i | ∃ m ∈ s, wt A ϖ m i ≠ 0} (subset_univ _) ((Function.ne_iff.1 w.z.2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, 0, w.z.1, by simpa [wt] using h⟩) fun i a j _ z => by
      obtain ⟨m, b, c⟩ := (mem_filter.1 a).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun n => ?_⟩
      push Not at n
      have := n _ (w.ratFuncEqTop m b i)
      simp [w.expInProof_15, n m b, c, ← congrFun₂ w.sym j i, z] at this).ge (mem_univ i)
  obtain ⟨m, a, b⟩ := (mem_filter.1 this).2
  have := abs_le.1 (w.valuationLePow m a i)
  by_cases e : wt A ϖ m i = 1
  exacts [⟨m, a, e⟩, ⟨_, w.ratFuncEqTop m a i, by rw [w.expInProof_15, Pi.sub_apply, w.aevalEqSupport]; omega⟩]
theorem submoduleZModNeZero (i : Fin r) : submoduleZMod_4 A ϖ s col (Pi.single i 1) ≠ 0 := fun z => by
  obtain ⟨m, a, e⟩ := w.expBound_6 i
  exact one_ne_zero (((w.submoduleZModEqSingle _ _).trans (if_pos rfl)).symm.trans (congrFun₂ z ⟨m, a⟩ ⟨_, e ▸ w.ratFuncEqTop m a i⟩))
end submoduleInProof_90

end PureShimura.MinusculeWeights
