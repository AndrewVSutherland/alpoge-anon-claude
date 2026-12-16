import Mathlib
import P.SpecialClosureComplexity.AdicRootDecompositions.RelativeInequalityAt
import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunTraceMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix

section hslInProof_5
variable {K : Type} [Field K] (v : Val K)

theorem oneBound_250 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (v.sumLeMul _ _).trans (max_le ih (by simp))

theorem oneBound_430 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using oneBound_250 v k
  · simpa using oneBound_250 v k

theorem traceLeR_3 {M : ℕ} {r : ℝ} (hr : 0 ≤ r) {A : FlipCondition M K} (h : matrixInProof_25 v r A) : v.ν A.trace ≤ r := by
  show v.ν (∑ i, A i i) ≤ r
  exact logBound_12 _ hr fun i _ => h i i

theorem subringSingle_2 {M : ℕ} (k : Fin M) : subringInProof v 1 (Pi.single k (1 : K)) := by
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem bBound_47 {M : ℕ} {x : MatrixMvPolynomialCondition M K} (hx : x ≠ 0) (β : K) {B : ℝ} (h : ∀ σ, 0 ≤ σ → subringInProof v σ x → subringInProof v (B * σ) (β • x)) :
    v.ν β ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx (funext hc)
  have hNeInProof : (Finset.univ : Finset (Fin M)).Nonempty := ⟨p, Finset.mem_univ _⟩
  set σ := Finset.univ.sup' hNeInProof fun k => v.ν (x k)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' hNeInProof fun k => v.ν (x k)
  have hσ : subringInProof v σ x := fun k => Finset.le_sup' (fun k => v.ν (x k)) (Finset.mem_univ k)
  have hCardEqLeAddRight : 0 < σ := lt_of_lt_of_le (v.ν.pos hp) (hσ p)
  have := h σ hCardEqLeAddRight.le hσ q
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hq] at this
  exact le_of_mul_le_mul_right this hCardEqLeAddRight

end hslInProof_5

section hslInProof_3
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] (v : Val K)

theorem matrixInProof_765 {s : ℝ} (hs : 0 ≤ s) {x : MatrixMvPolynomialCondition n K} (hx : subringInProof v s x) : matrixInProof_25 v s (ad L K x) := by
  intro i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact logBound_12 _ hs fun k _ => by
    rw [map_mul]
    exact (mul_le_mul (hx k) (oneBound_430 v _) (v.ν.nonneg _) hs).trans (by rw [mul_one])

theorem castRingHomIdentity_18 : isKillingDistinct L K = (Int.castRingHom K).mapMatrix (Matrix.of fun i j => (L.c i * L.c j).trace) := by
  ext i j; simp [isKillingDistinct]

theorem detLeOne_2 : v.ν (isKillingDistinct L K).det ≤ 1 := by
  rw [castRingHomIdentity_18, ← RingHom.map_det]; exact oneBound_430 v _

theorem adjugateLeOne_2 (i j : Fin n) : v.ν ((isKillingDistinct L K).adjugate i j) ≤ 1 := by
  rw [castRingHomIdentity_18, ← RingHom.map_adjugate]; exact oneBound_430 v _

variable {c : ℕ} {b : ℝ}

theorem bBound_18 (h : SubringLamCondition L v c b) : 1 ≤ b ∧ 0 < v.ν (isKillingDistinct L K).det ∧ (v.ν (isKillingDistinct L K).det)⁻¹ ≤ b ∧
    ∀ m : ℕ, 0 < m → m ≤ 2 * c → (v.ν (m : K))⁻¹ ≤ b := by
  obtain ⟨-, h2⟩ := h
  rw [map_mul] at h2
  have hF := oneBound_250 v (2 * c).factorial
  have hD := detLeOne_2 (L := L) v
  have hF0 := v.ν.nonneg ((2 * c).factorial : K)
  have hD0 := v.ν.nonneg (isKillingDistinct L K).det
  have hb : 0 ≤ b := by
    by_contra hb; push_neg at hb
    have : b * (v.ν ((2 * c).factorial : K) * v.ν (isKillingDistinct L K).det) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg hF0 hD0)
    linarith
  have hAdjoinMembership : 0 < v.ν (isKillingDistinct L K).det := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h2; linarith
  refine ⟨?_, hAdjoinMembership, ?_, ?_⟩
  · nlinarith [mul_le_one₀ hF hD0 hD]
  · rw [inv_le_iff_one_le_mul₀ hAdjoinMembership]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hF)) hD0]
  · intro m hm hmcImpl
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hmcImpl
    have hmp : 0 < v.ν (m : K) := by
      have : v.ν ((2 * c).factorial : K) * v.ν (isKillingDistinct L K).det > 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have hF' : 0 < v.ν ((2 * c).factorial : K) := pos_of_mul_pos_left this hD0
      rw [hk, Nat.cast_mul, map_mul] at hF'
      exact pos_of_mul_pos_left hF' (v.ν.nonneg _)
    rw [hk, Nat.cast_mul, map_mul] at h2
    have hk1Impl := oneBound_250 v k
    rw [inv_le_iff_one_le_mul₀ hmp]
    calc (1 : ℝ) ≤ b * (v.ν (m : K) * v.ν (k : K) * v.ν (isKillingDistinct L K).det) := h2
      _ ≤ b * (v.ν (m : K) * 1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_mul (mul_le_mul_of_nonneg_left hk1Impl (v.ν.nonneg _)) hD hD0 (by positivity)
      _ = b * v.ν (m : K) := by ring

theorem subringInProof_401 (h : SubringLamCondition L v c b) {y : MatrixMvPolynomialCondition n K} {s : ℝ} (hs : 0 ≤ s) (hy : subringInProof v s (isKillingDistinct L K *ᵥ y)) : subringInProof v (b * s) y := by
  obtain ⟨hb, hAdjoinMembership, hDb, -⟩ := bBound_18 v h
  have h1 : (isKillingDistinct L K).det • y = (isKillingDistinct L K).adjugate *ᵥ (isKillingDistinct L K *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, mulVecDotProductEq_13, one_mulVec]
  have h2 : subringInProof v (1 * s) ((isKillingDistinct L K).adjugate *ᵥ (isKillingDistinct L K *ᵥ y)) :=
    matrixInProof_25.inlIdentity (fun i j => adjugateLeOne_2 v i j) hy zero_le_one hs
  intro l
  have := h2 l
  rw [← h1, one_mul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  have uniformPoints_2 : v.ν (y l) ≤ s / v.ν (isKillingDistinct L K).det := by rw [le_div_iff₀ hAdjoinMembership]; linarith
  calc v.ν (y l) ≤ s / v.ν (isKillingDistinct L K).det := uniformPoints_2
    _ = (v.ν (isKillingDistinct L K).det)⁻¹ * s := by ring
    _ ≤ b * s := mul_le_mul_of_nonneg_right hDb hs

end hslInProof_3

section hslInProof_4
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) (v : Val K)

theorem kIdentity_12 {c : ℕ} {a : MatrixMvPolynomialCondition n K} (ha : a ∈ T) (hz : Zd L c a) (j : Fin R.m) : ∃ k : ℤ, R.α j a = k := by
  by_contra hk
  push_neg at hk
  have logHeightLeFinrank : R.z j ∈ Module.End.eigenspace (ad L K a).mulVecLin (R.α j a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ((R.mulEqDiagonal_2 a ha).2 j).1]
  have hinImpl : R.z j ∈ ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ := by
    have : R.z j ∈ (⊤ : Submodule K (MatrixMvPolynomialCondition n K)) := Submodule.mem_top
    rw [← hz] at this
    have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L a i) ≤
        ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun μ (_ : μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c)) =>
        Module.End.eigenspace (ad L K a).mulVecLin μ) (k : K) ⟨k, hk, rfl⟩ le_rfl
    exact hle this
  have hnot : R.α j a ∉ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c) := by
    rintro ⟨k, -, hk'⟩; exact hk k hk'.symm
  have hd := (Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin).disjoint_biSup hnot
  have := Submodule.disjoint_def.1 hd _ logHeightLeFinrank hinImpl
  exact valueNeZero_133 R j this

theorem sumIdentity_781 {s : MatrixMvPolynomialCondition n K} (hs : s ∈ T) : ad L K s = ∑ j, R.α j s • R.π j := by
  refine aEqB_70 fun y => ?_
  rw [sumIdentity_354 R hs, Matrix.sum_mulVec]
  simp only [mulVecDotProductEq_13]

theorem subringInProof_252 {c : ℕ} {b : ℝ} (ok : SubringLamCondition L v c b) (hπ : ∀ i, matrixInProof_25 v b (R.π i)) {a : MatrixMvPolynomialCondition n K} (ha : a ∈ T)
    (hz : Zd L c a) : subringInProof v (b * b) a := by
  obtain ⟨hb, -⟩ := bBound_18 v ok
  refine subringInProof_401 v ok (by linarith) fun k => ?_
  have e1 : (isKillingDistinct L K *ᵥ a) k = Pi.single k 1 ⬝ᵥ isKillingDistinct L K *ᵥ a := by rw [single_dotProduct, one_mul]
  rw [e1, PureShimura.L.traceIdentity, sumIdentity_781 R ha, Finset.mul_sum, Matrix.trace_sum]
  refine logBound_12 _ (by linarith) fun j _ => ?_
  obtain ⟨m, hm⟩ := kIdentity_12 R ha hz j
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, map_mul, hm]
  have h1 := traceLeR_3 v (by linarith : (0 : ℝ) ≤ 1 * b)
    (matrixInProof_25.mul (matrixInProof_765 (L := L) v zero_le_one (subringSingle_2 v k)) (hπ j) zero_le_one (by linarith))
  calc v.ν (m : K) * v.ν (ad L K (Pi.single k 1) * R.π j).trace ≤ 1 * (1 * b) :=
        mul_le_mul (oneBound_430 v m) h1 (v.ν.nonneg _) zero_le_one
    _ = b := by ring

end hslInProof_4

section hslInProof_2
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {K : Type} [Field K] [CharZero K]

def toFunTrace (L : LieLattice n) (e : FlipCondition n K) (b : MatrixMvPolynomialCondition n K) : MatrixMvPolynomialCondition n K →ₗ[K] K where
  toFun a := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
  map_add' x y := by simp only [mulVec_add, PureShimura.L.addIdentity_2, add_mul, Matrix.trace_add]
  map_smul' c x := by
    simp only [mulVec_smul, PureShimura.L.matrixMapSmulEq, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem traceIdentity_103 (e : FlipCondition n K) (a b : MatrixMvPolynomialCondition n K) :
    toFunTrace L e b a = (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := rfl

theorem mulVecMulVecTraceIdentityEq_3 {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (a b : MatrixMvPolynomialCondition n K) :
    toFunTrace L e b a = toFunTrace L e a b := by
  have hA := hcomImpl _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  rw [traceIdentity_103, traceIdentity_103, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]

theorem mulVecMulVecTraceIdentityEq {e : FlipCondition n K} (he : e * e = e) (a b : MatrixMvPolynomialCondition n K) : toFunTrace L e (e *ᵥ b) a = toFunTrace L e b a := by
  have h2 : e *ᵥ (e *ᵥ b) = e *ᵥ b := by rw [mulVec_mulVec, he]
  rw [traceIdentity_103, traceIdentity_103, h2]

theorem mulVecMulVecTraceIdentityEq_2 {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (x y b : MatrixMvPolynomialCondition n K) : toFunTrace L e b (ad L K (e *ᵥ x) *ᵥ y) = -toFunTrace L e (ad L K (e *ᵥ x) *ᵥ b) y := by
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := hcomImpl _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (mulVecMulVecEq_2 hX z).symm
  rw [traceIdentity_103, traceIdentity_103, h2, h2, PureShimura.L.mulIdentity_3, PureShimura.L.mulIdentity_3]
  set X := ad L K (e *ᵥ x)
  set Y := ad L K (e *ᵥ y)
  set Z := ad L K (e *ᵥ b)
  have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
    rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [key]; ring

theorem valueEqZero_972 {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) {e : FlipCondition n K} (he : e * e = e)
    (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    (∀ s ∈ T, toFunTrace L e s (R.z i) = 0) ∧ ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.valuationSubringInProof_2 i → toFunTrace L e (R.z j) (R.z i) = 0 := by
  have qIdentity := valuationSubringEq R he hcomImpl hT hi
  have hc2Impl : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 i).1, subEqIffEqAddEq]
  have hinv := mulVecMulVecTraceIdentityEq_2 (L := L) he hcomImpl
  have hs := mulVecMulVecTraceIdentityEq_3 (L := L) he hcomImpl
  have h0 : ∀ a, toFunTrace L e 0 a = 0 := fun a => by rw [hs, map_zero]
  constructor
  · intro s hs'
    have h := hinv (R.c i) (R.z i) s
    rw [qIdentity, hc2Impl, (R.mulEqDiagonal_2 _ (tMembership_8 R i)).1 s hs', h0, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · intro j hj hj2
    obtain ⟨s, hs', hNeInProof⟩ : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.valuationSubringInProof_2 i) fun s hs => by rw [((R.mulEqDiagonal_2 s hs).2 i).2]; linear_combination hc s hs)
    have uniformPoints := tMembership_5 R hT hs'
    have h := hinv s (R.z i) (R.z j)
    rw [((R.mulEqDiagonal_2 _ uniformPoints).2 i).1, ((R.mulEqDiagonal_2 _ uniformPoints).2 j).1, uniformPointsTMembershipEq R hcomImpl hT hi hs', uniformPointsTMembershipEq R hcomImpl hT hj hs', map_smul,
      smul_eq_mul, ← hs (R.α j s • R.z j) (R.z i), map_smul, smul_eq_mul, hs (R.z j) (R.z i)] at h
    have h2 : (R.α i s + R.α j s) * toFunTrace L e (R.z j) (R.z i) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left hNeInProof

theorem traceIdentity_55 {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) (j : Fin R.m) (M : FlipCondition n K) :
    ∃ β : K, R.π j *ᵥ (M *ᵥ R.z j) = β • R.z j ∧ (R.π j * M).trace = β := by
  obtain ⟨p, hp⟩ : ∃ p, R.z j p ≠ 0 := by
    by_contra hc; push_neg at hc; exact valueNeZero_133 R j (funext hc)
  obtain ⟨r, hrd⟩ : ∃ r : MatrixMvPolynomialCondition n K, r = fun q => R.π j p q / R.z j p := ⟨_, rfl⟩
  have hr : ∀ y, R.π j *ᵥ y = (r ⬝ᵥ y) • R.z j := by
    intro y
    obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
    have hcp : c = (R.π j *ᵥ y) p / R.z j p := by
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
    rw [hc, hcp]
    congr 1
    simp only [hrd, dotProduct, mulVec, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hπ : R.π j = Matrix.vecMulVec (R.z j) r := by
    refine aEqB_70 fun y => ?_
    rw [hr]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨r ⬝ᵥ (M *ᵥ R.z j), hr _, ?_⟩
  rw [hπ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem mulVecSumMulVecAddEq {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) {e : FlipCondition n K} (he : e * e = e)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) (y : MatrixMvPolynomialCondition n K) :
    R.π i *ᵥ (e *ᵥ y) = e *ᵥ (R.π i *ᵥ y) := by
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  have hpj : ∀ j, R.π i *ᵥ (e *ᵥ (R.π j *ᵥ y)) = if i = j then e *ᵥ (R.π j *ᵥ y) else 0 := by
    intro j
    obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
    rw [hc, mulVec_smul, mulVec_smul]
    rcases mulVecSmulMulVecMulVecEq R he hT j with h | h
    · rw [h, subEqIffEqAddEq_2]; split_ifs <;> simp
    · rw [h, mulVec_zero]; simp
  rw [hd, mulVec_add, valueEqZero_248 R i (tMembership_5 R hT (R.dec y).1), zero_add, mulVec_sum]
  simp_rw [hpj]
  simp

end hslInProof_2

section submonoidSubgroupSubalgebra
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (MatrixMvPolynomialCondition n K)}
  (R : MemLineSpanInclData L T) (v : Val K)

theorem subringInProof_258 {M : ℕ} {s s' : ℝ} {x : MatrixMvPolynomialCondition M K} (h : subringInProof v s x) (hs : s ≤ s') : subringInProof v s' x := fun i => (h i).trans hs

theorem vecMulTransposeDotProductMulVecEq_4 {M : ℕ} {e' A : FlipCondition M K} (h : e'ᵀ * A = A * e') (u x : MatrixMvPolynomialCondition M K) :
    (e' *ᵥ u) ⬝ᵥ A *ᵥ x = u ⬝ᵥ A *ᵥ (e' *ᵥ x) := by
  rw [← vecMul_transpose e' u, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec]

theorem subringInProof_408 {c : ℕ} {b : ℝ} (amInProof : SubringLamCondition L' v c b) {u : MatrixMvPolynomialCondition n' K} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k, v.ν (u ⬝ᵥ isKillingDistinct L' K *ᵥ Pi.single k 1) ≤ s) : subringInProof v (b * s) u :=
  subringInProof_401 v amInProof hs fun k => by
    have e1 : (isKillingDistinct L' K *ᵥ u) k = u ⬝ᵥ isKillingDistinct L' K *ᵥ Pi.single k 1 := by
      rw [PureShimura.L.traceIdentityTraceMulCommEq, single_dotProduct, one_mul]
    rw [e1]; exact h k

theorem subgroupInProof_73 {c : ℕ} {b : ℝ} (amInProof : SubringLamCondition L' v c b) (hc : 2 * n ≤ c) {e : FlipCondition n K} {e' : FlipCondition n' K}
    {φ : Matrix (Fin n') (Fin n) K} (hp : matrixInProof_9 L L' e e' φ) (hslImpl : R.submoduleInProof_25 e) (heImpl : matrixInProof_25 v b e') (hgd : R.TwoFamGenSymData v φ b) :
    R.subgroupInProof_3 v e φ (b ^ 6) := by
  obtain ⟨hb, -, -, hm⟩ := bBound_18 v amInProof
  have hb0Impl : (0 : ℝ) ≤ b := by linarith
  have hbbImpl : (0 : ℝ) ≤ b * b := mul_nonneg hb0Impl hb0Impl
  have hinj := aEqZero_18 hp
  obtain ⟨q, q', hq0Impl, hq4, -, -, hqqImpl⟩ := powEqTrace R hp hslImpl
  have hp' := hp
  obtain ⟨⟨he, -, hcomImpl, -, -⟩, ⟨hChartMembership_4, hHpInProof_3, -, -, -⟩, hpe, hr, hpa⟩ := hp'
  obtain ⟨hT, hHsl, -⟩ := hslImpl
  have hqb : (v.ν (q : K))⁻¹ ≤ b := hm q hq0Impl (by omega)
  have h2b : (v.ν (2 : K))⁻¹ ≤ b := by
    have := hm 2 (by norm_num) (by have := amInProof.1; omega)
    simpa using this
  have hψ : ∀ w y, φ *ᵥ (ad L K (e *ᵥ w) *ᵥ y) = ad L' K (φ *ᵥ w) *ᵥ (φ *ᵥ y) := fun w y => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hκ : ∀ a w, v.ν ((φ *ᵥ a) ⬝ᵥ isKillingDistinct L' K *ᵥ (φ *ᵥ w)) ≤ b * v.ν (toFunTrace L e w a) := by
    intro a w
    have h := hqqImpl a w
    have hConstantCoeffEqZero_2 : (q : K) ≠ 0 := by exact_mod_cast hq0Impl.ne'
    have e1 : (φ *ᵥ a) ⬝ᵥ isKillingDistinct L' K *ᵥ (φ *ᵥ w) = (q' : K) * toFunTrace L e w a / q := by
      rw [eq_div_iff hConstantCoeffEqZero_2, mul_comm, h, traceIdentity_103]
    rw [e1, map_div₀, map_mul, div_eq_mul_inv]
    calc v.ν (q' : K) * v.ν (toFunTrace L e w a) * (v.ν (q : K))⁻¹ ≤ 1 * v.ν (toFunTrace L e w a) * b :=
          mul_le_mul (mul_le_mul_of_nonneg_right (oneBound_250 v q') (v.ν.nonneg _)) hqb (inv_nonneg.2 (v.ν.nonneg _))
            (mul_nonneg zero_le_one (v.ν.nonneg _))
      _ = b * v.ν (toFunTrace L e w a) := by ring
  have hku : ∀ u, e' *ᵥ u = u → ∀ k, ∃ w, subringInProof v b (φ *ᵥ w) ∧
      u ⬝ᵥ isKillingDistinct L' K *ᵥ Pi.single k 1 = u ⬝ᵥ isKillingDistinct L' K *ᵥ (φ *ᵥ w) := by
    intro u hu k
    have hmem : e' *ᵥ Pi.single k 1 ∈ LinearMap.range φ.mulVecLin := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hw' : φ *ᵥ w = e' *ᵥ Pi.single k 1 := hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw']; exact subringInProof_258 v (matrixInProof_25.inlIdentity heImpl (subringSingle_2 v k) hb0Impl zero_le_one) (by rw [mul_one])
    · rw [hw', ← vecMulTransposeDotProductMulVecEq_4 hHpInProof_3, hu]
  have hrgImpl : ∀ a, e' *ᵥ (φ *ᵥ a) = φ *ᵥ a := by
    intro a
    have : φ *ᵥ a ∈ LinearMap.range e'.mulVecLin := by rw [← hr]; exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := this
    have hy' : e' *ᵥ y = φ *ᵥ a := hy
    rw [← hy', mulVec_mulVec, hChartMembership_4]
  have hDepBound : ∀ j y s, 0 ≤ s → subringInProof v s (φ *ᵥ y) → subringInProof v (b * s) (φ *ᵥ (R.π j *ᵥ y)) := hgd
  refine ⟨?_, ?_⟩
  · intro i hi j k
    by_cases hx0 : v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k) = 0
    · rw [hx0, mul_zero]; exact pow_nonneg hb0Impl 6
    have hxp : 0 < v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k) := lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hx0)
    have qIdentity := valuationSubringEq R he hcomImpl hT hi
    have hc2Impl : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 i).1, subEqIffEqAddEq]
    obtain ⟨q0, hExistsTrace, -, -⟩ := existsTrace (ad L K (R.c i) * ad L K (R.c i) * e) 4
      (tIdentity_22 _ (mulVecMulVec R he hcomImpl hT hHsl hi))
    have hcc : toFunTrace L e (R.c i) (R.c i) = q0 := by rw [traceIdentity_103, qIdentity]; exact hExistsTrace
    have pairInProof_27 : (2 : K) * toFunTrace L e (R.z (R.valuationSubringInProof_2 i)) (R.z i) = q0 := by
      have h := mulVecMulVecTraceIdentityEq_2 (L := L) he hcomImpl (R.z i) (R.z (R.valuationSubringInProof_2 i)) (R.c i)
      have e0 : ad L K (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i) = R.c i := rfl
      have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by rw [PureShimura.L.mulVecDotProductEq, hc2Impl, neg_smul]
      rw [hi, e0, e1, mulVecMulVecTraceIdentityEq_3 he hcomImpl (R.z (R.valuationSubringInProof_2 i)) ((-2 : K) • R.z i), map_smul, smul_eq_mul] at h
      linear_combination -h + hcc
    have hX : v.ν (toFunTrace L e (R.z (R.valuationSubringInProof_2 i)) (R.z i)) ≤ b := by
      have hRootNeValuation : (2 : K) ≠ 0 := two_ne_zero
      have : toFunTrace L e (R.z (R.valuationSubringInProof_2 i)) (R.z i) = (q0 : K) / 2 := by rw [eq_div_iff hRootNeValuation, mul_comm, pairInProof_27]
      rw [this, map_div₀, div_eq_mul_inv]
      calc v.ν (q0 : K) * (v.ν (2 : K))⁻¹ ≤ 1 * b := mul_le_mul (oneBound_250 v q0) h2b (inv_nonneg.2 (v.ν.nonneg _)) zero_le_one
        _ = b := one_mul b
    have hl : ∀ l, v.ν ((φ *ᵥ R.z i) ⬝ᵥ isKillingDistinct L' K *ᵥ Pi.single l 1) ≤
        b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k)) := by
      intro l
      obtain ⟨w, hw, hw2Impl⟩ := hku _ (hrgImpl _) l
      rw [hw2Impl]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ hb0Impl)
      obtain ⟨μ, hμ⟩ := existsSubmoduleMemSpanSingleton_2 R (R.valuationSubringInProof_2 i) (e *ᵥ w)
      have hsum : toFunTrace L e w (R.z i) = μ * toFunTrace L e (R.z (R.valuationSubringInProof_2 i)) (R.z i) := by
        rw [← mulVecMulVecTraceIdentityEq he, mulVecMulVecTraceIdentityEq_3 he hcomImpl (R.z i) (e *ᵥ w)]
        have distInProof_13 : e *ᵥ w = (e *ᵥ w - ∑ j, R.π j *ᵥ (e *ᵥ w)) + ∑ j, R.π j *ᵥ (e *ᵥ w) := by abel
        rw [distInProof_13, map_add, map_sum, mulVecMulVecTraceIdentityEq_3 he hcomImpl _ (R.z i), (valueEqZero_972 R he hcomImpl hT hi).1 _ (R.dec _).1, zero_add,
          Finset.sum_eq_single (R.valuationSubringInProof_2 i)]
        · rw [hμ, map_smul, smul_eq_mul, mulVecMulVecTraceIdentityEq_3 he hcomImpl (R.z (R.valuationSubringInProof_2 i)) (R.z i)]
        · intro j _ hj
          obtain ⟨hEigenspace_3, hFinsuppIdentity⟩ := existsSubmoduleMemSpanSingleton_2 R j (e *ᵥ w)
          rw [hFinsuppIdentity, map_smul, smul_eq_mul, mulVecMulVecTraceIdentityEq_3 he hcomImpl (R.z j) (R.z i)]
          rcases mulVecSmulMulVecMulVecEq R he hT j with hj' | hj'
          · rw [(valueEqZero_972 R he hcomImpl hT hi).2 j hj' hj, mul_zero]
          · rw [traceIdentity_103, hj', PureShimura.L.valueEqZero]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, map_mul]
      have arithmeticEffectiveForm_60 : v.ν μ * v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k) ≤ b * b := by
        have hy2 : subringInProof v b (φ *ᵥ (e *ᵥ w)) := by rw [mulVec_mulVec, hpe]; exact hw
        have := hDepBound (R.valuationSubringInProof_2 i) (e *ᵥ w) b hb0Impl hy2 k
        rwa [hμ, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      have hμ' : v.ν μ ≤ b * b / v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k) := by rw [le_div_iff₀ hxp]; exact arithmeticEffectiveForm_60
      calc v.ν μ * v.ν (toFunTrace L e (R.z (R.valuationSubringInProof_2 i)) (R.z i)) ≤ (b * b / v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k)) * b :=
            mul_le_mul hμ' hX (v.ν.nonneg _) (div_nonneg hbbImpl hxp.le)
        _ = b * (b * b) / v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k) := by ring
    have hu := subringInProof_408 v amInProof (mul_nonneg hb0Impl (div_nonneg (mul_nonneg hb0Impl hbbImpl) hxp.le)) hl j
    calc v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k)
        ≤ b * (b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k))) * v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k) :=
          mul_le_mul_of_nonneg_right hu hxp.le
      _ = b * (b * (b * (b * b))) * ((v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k))⁻¹ * v.ν ((φ *ᵥ R.z (R.valuationSubringInProof_2 i)) k)) := by ring
      _ = b ^ 5 := by rw [inv_mul_cancel₀ hxp.ne']; ring
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
  · intro s hs r hr0 hEvalEqZero_3
    have uniformPoints := tMembership_5 R hT hs
    have hMulVecMulVecIdentity_3 : e *ᵥ (e *ᵥ s) = e *ᵥ s := by rw [mulVec_mulVec, he]
    have depGt_2 : 0 ≤ r * (b * b) := mul_nonneg hr0 hbbImpl
    have hk : ∀ k, v.ν ((φ *ᵥ (e *ᵥ s)) ⬝ᵥ isKillingDistinct L' K *ᵥ Pi.single k 1) ≤ b * (r * (b * b)) := by
      intro k
      obtain ⟨w, hw, hw2Impl⟩ := hku _ (hrgImpl _) k
      rw [hw2Impl]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ hb0Impl)
      rw [traceIdentity_103, hMulVecMulVecIdentity_3, sumIdentity_781 R uniformPoints, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine logBound_12 _ depGt_2 fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, map_mul, Matrix.mul_assoc (R.π j)]
      obtain ⟨β, hAddBound_15, hBBound_7⟩ := traceIdentity_55 R j (ad L K (e *ᵥ w) * e)
      rw [hBBound_7]
      rcases mulVecSmulMulVecMulVecEq R he hT j with hj | hj
      · rw [uniformPointsTMembershipEq R hcomImpl hT hj hs]
        refine mul_le_mul (hEvalEqZero_3 j hj) ?_ (v.ν.nonneg _) hr0
        refine bBound_47 v (fun h0 => valueNeZero_133 R j (hinj _ hj h0)) β fun σ hσ hx => ?_
        rw [← mulVec_mulVec, hj] at hAddBound_15
        have e2 : β • (φ *ᵥ R.z j) = φ *ᵥ (R.π j *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hAddBound_15, mulVec_smul]
        rw [e2]
        have h3 : subringInProof v (b * σ) (φ *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hψ]; exact matrixInProof_25.inlIdentity (matrixInProof_765 v hb0Impl hw) hx hb0Impl hσ
        exact subringInProof_258 v (hDepBound j _ _ (mul_nonneg hb0Impl hσ) h3) (le_of_eq (by ring))
      · have filterInProof_54 : β = 0 := by
          rw [← mulVec_mulVec, hj, mulVec_zero, mulVec_zero] at hAddBound_15
          exact (smul_eq_zero.1 hAddBound_15.symm).resolve_right (valueNeZero_133 R j)
        rw [filterInProof_54, map_zero, mul_zero]; exact depGt_2
    intro k'
    refine ((subringInProof_408 v amInProof (mul_nonneg hb0Impl depGt_2) hk) k').trans ?_
    calc b * (b * (r * (b * b))) = b ^ 4 * r := by ring
      _ ≤ b ^ 6 * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hr0

end submonoidSubgroupSubalgebra

theorem hslHsm : ExpLieCondition := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, amInProof⟩, ⟨hps, hslImpl, -⟩, ⟨hbe, hSubEqMvPolynomial, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := hslImpl
  obtain ⟨hT, -, -⟩ := hsl'
  have hHasFPowerSeriesAtIdentity := hps
  obtain ⟨hsmImpl, -, -, -, -⟩ := hHasFPowerSeriesAtIdentity
  have hsmImpl_2 := hsmImpl
  obtain ⟨he, -, hcomImpl, -, -⟩ := hsmImpl_2
  obtain ⟨hb, -⟩ := bBound_18 v ok
  have hb0Impl : (0 : ℝ) ≤ b := by linarith
  refine ⟨subgroupInProof_73 R v amInProof (by omega) hps hslImpl hSubEqMvPolynomial hgd,
    subgroupInProof_73 R v ok (by omega) ⟨hsmImpl, hsmImpl, he, rfl, fun a => ?_⟩ hslImpl hbe ?_, ?_⟩
  · exact (hcomImpl _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show subringInProof v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← mulVecSumMulVecAddEq R he hT j y]
    exact matrixInProof_25.inlIdentity (hπ j) hy hb0Impl hs
  · intro a ha hz
    exact subringInProof_258 v (subringInProof_252 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])

end PureShimura.AdicIndexBounds
