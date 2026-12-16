import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val
import P.SpecialClosureComplexity.AdicRootDecompositions.Erase
import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunMapOne

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] (v : Val K)

theorem oneBound_470 (a : ℕ) : v.ν (a : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) v.sumLeMul

theorem oneBound_272 (a : ℤ) : v.ν (a : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [Int.cast_natCast]; exact oneBound_470 v m
  · simp only [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg]; exact oneBound_470 v m

theorem detIdentity_81 (L : LieLattice n) : (isKillingDistinct L K).det = (((isKillingDistinct L ℤ).det : ℤ) : K) := (Int.cast_det (isKillingDistinct L ℤ)).symm

theorem oneLeB_2 {c : ℕ} {b : ℝ} (h : SubringLamCondition L v c b) : 1 ≤ b := by
  have h1 := h.2
  have h2 : v.ν ((2 * c).factorial * (isKillingDistinct L K).det) ≤ 1 := by
    rw [detIdentity_81]; exact_mod_cast oneBound_272 v (((2 * c).factorial : ℤ) * (isKillingDistinct L ℤ).det)
  have h3 := v.ν.nonneg ((2 * c).factorial * (isKillingDistinct L K).det)
  rcases le_or_gt b 0 with hb | hb
  · nlinarith
  · nlinarith

theorem bBound_41 {c : ℕ} {b : ℝ} (h : SubringLamCondition L v c b) {a : ℕ} (ha : a ∣ (2 * c).factorial) : v.ν ((a : K)⁻¹) ≤ b := by
  obtain ⟨q, hq⟩ := ha
  have h1 := h.2
  rw [hq, detIdentity_81, Nat.cast_mul, map_mul, map_mul] at h1
  have e1 := oneBound_470 v (K := K) q
  have e2 := oneBound_272 v (K := K) (isKillingDistinct L ℤ).det
  have p0 := v.ν.nonneg (a : K)
  have p1 := v.ν.nonneg (q : K)
  have p2 := v.ν.nonneg (((isKillingDistinct L ℤ).det : ℤ) : K)
  have hb := oneLeB_2 L v h
  have ha1Impl : 1 ≤ b * v.ν (a : K) := by
    calc 1 ≤ b * (v.ν (a : K) * v.ν (q : K) * v.ν (((isKillingDistinct L ℤ).det : ℤ) : K)) := h1
      _ ≤ b * (v.ν (a : K) * 1 * 1) := by gcongr
      _ = b * v.ν (a : K) := by ring
  have hpos : 0 < v.ν (a : K) := by
    rcases p0.lt_or_eq with p | p
    · exact p
    · rw [← p] at ha1Impl; simp at ha1Impl; linarith
  rw [map_inv₀, inv_le_iff_one_le_mul₀ hpos]
  linarith [mul_comm b (v.ν (a : K))]

theorem factorialLeB {c : ℕ} {b : ℝ} (h : SubringLamCondition L v c b) {i : ℕ} (hi : i ≤ 2 * c) : v.ν ((i.factorial : K)⁻¹) ≤ b :=
  bBound_41 L v h (Nat.factorial_dvd_factorial hi)

theorem bBound_37 {c : ℕ} {b : ℝ} (h : SubringLamCondition L v c b) {j : ℤ} (h0 : j ≠ 0) (hj : |j| ≤ c) : v.ν ((j : K)⁻¹) ≤ b := by
  have e0 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hd : j.natAbs ∣ (2 * c).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 h0) (by omega)
  have := bBound_41 L v h hd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using this
  · simpa [inv_neg, AbsoluteValue.map_neg] using this
end

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

theorem matrixMulVecEq_7 (a : K) (M : FlipCondition n K) (x : MatrixMvPolynomialCondition n K) : (a • M) *ᵥ x = a • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem iffEndMemEigenspaceIff_2 {H y : MatrixMvPolynomialCondition n K} {i : ℤ} : y ∈ wt L H i ↔ ad L K H *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem addMembership_18 {H x y : MatrixMvPolynomialCondition n K} {i j : ℤ} (hx : x ∈ wt L H i) (hy : y ∈ wt L H j) :
    ad L K x *ᵥ y ∈ wt L H (i + j) := by
  rw [iffEndMemEigenspaceIff_2] at *
  rw [PureShimura.L.arithmeticEqMvPolynomial (L := L), hx, hy, PureShimura.L.matrixMapSmulEq, matrixMulVecEq_7, mulVec_smul, ← add_smul]
  push_cast; rfl

theorem iSupMonoLe_2 (H : MatrixMvPolynomialCondition n K) {i j : ℤ} (h : i ≤ j) : lo L H i ≤ lo L H j :=
  iSup₂_mono' fun k hk => ⟨k, hk.trans h, le_rfl⟩

theorem leISupOfLeLe_3 (H : MatrixMvPolynomialCondition n K) (i : ℤ) : wt L H i ≤ lo L H i := le_iSup₂_of_le i le_rfl le_rfl

def toFunMapAdd_13 (y : MatrixMvPolynomialCondition n K) : MatrixMvPolynomialCondition n K →ₗ[K] MatrixMvPolynomialCondition n K where
  toFun x := ad L K x *ᵥ y
  map_add' a b := by simp [PureShimura.L.addIdentity_2, add_mulVec]
  map_smul' a b := by simp [PureShimura.L.matrixMapSmulEq, matrixMulVecEq_7]

theorem addMembership_12 {H x y : MatrixMvPolynomialCondition n K} {i j : ℤ} (hx : x ∈ lo L H i) (hy : y ∈ lo L H j) :
    ad L K x *ᵥ y ∈ lo L H (i + j) := by
  have key : ∀ k ≤ i, ∀ x ∈ wt L H k, ad L K x *ᵥ y ∈ lo L H (i + j) := by
    intro k hk x hx
    have : lo L H j ≤ (lo L H (i + j)).comap ((ad L K x).mulVecLin) := by
      refine iSup₂_le fun l hl => ?_
      intro z hz
      exact iSupMonoLe_2 L H (by omega : k + l ≤ i + j) (leISupOfLeLe_3 L H _ (addMembership_18 L hx hz))
    exact this hy
  have : lo L H i ≤ (lo L H (i + j)).comap (toFunMapAdd_13 L y) := iSup₂_le fun k hk z hz => key k hk z hz
  exact this hx

theorem matrixNegMulVecEq_2 (H : MatrixMvPolynomialCondition n K) (i : ℤ) : wt L (-H) i = wt L H (-i) := by
  ext y
  rw [iffEndMemEigenspaceIff_2, iffEndMemEigenspaceIff_2, PureShimura.L.matrixMapNegEq, Matrix.neg_mulVec, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

theorem eqTopIffISup {c : ℕ} {H : MatrixMvPolynomialCondition n K} (h : Zd L c H) : Zd L c (-H) := by
  refine eq_top_iff.2 (h.symm.le.trans (iSup₂_le fun i hi => ?_))
  have : wt L H i = wt L (-H) (-i) := by rw [matrixNegMulVecEq_2, neg_neg]
  rw [this]
  exact le_iSup₂_of_le (-i) (by simp only [Set.mem_Icc] at hi ⊢; omega) le_rfl

theorem aEqB_72 {A B : FlipCondition n K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

variable [CharZero K]

theorem iSupIndepInProof_2 (H : MatrixMvPolynomialCondition n K) : iSupIndep (wt L H) :=
  (Module.End.eigenspaces_iSupIndep (ad L K H).mulVecLin).comp Int.cast_injective

theorem xEqZero_57 {H x : MatrixMvPolynomialCondition n K} {i : ℤ} (h1 : x ∈ wt L H i) (h2 : x ∈ lo L H (i - 1)) : x = 0 := by
  have d := (iSupIndepInProof_2 L H).disjoint_biSup (x := i) (y := {j | j ≤ i - 1}) (by simp)
  exact (Submodule.disjoint_def.1 d) x h1 h2

theorem botIdentity_48 {c : ℕ} {H : MatrixMvPolynomialCondition n K} (hz : Zd L c H) {k : ℤ} (hk : k ∉ Set.Icc (-c : ℤ) c) : wt L H k = ⊥ := by
  have d := (iSupIndepInProof_2 L H).disjoint_biSup hk
  rw [show (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L H i) = ⊤ from hz, disjoint_top] at d
  exact d

theorem botIdentity_52 {c : ℕ} {H : MatrixMvPolynomialCondition n K} (hz : Zd L c H) {j : ℤ} (hj : j < -c) : lo L H j = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun k hk => ?_)
  rw [botIdentity_48 L hz (by simp only [Set.mem_Icc]; omega)]

theorem topIdentity_69 {c : ℕ} {H : MatrixMvPolynomialCondition n K} (hz : Zd L c H) : lo L H c = ⊤ :=
  eq_top_iff.2 (hz.symm.le.trans (iSup₂_le fun i hi => le_iSup₂_of_le i hi.2 le_rfl))

theorem powMemSub {H y : MatrixMvPolynomialCondition n K} (hy : y ∈ lo L H (-1)) (k : ℕ) {x : MatrixMvPolynomialCondition n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := addMembership_12 L hy ih
    convert this using 2; push_cast; ring

theorem powEqZero_53 {c : ℕ} {H y : MatrixMvPolynomialCondition n K} (hz : Zd L c H) (hy : y ∈ lo L H (-1)) : ad L K y ^ (2 * c + 1) = 0 := by
  refine aEqB_72 fun x => ?_
  have hx : x ∈ lo L H c := by rw [topIdentity_69 L hz]; trivial
  have := powMemSub L hy (2 * c + 1) hx
  rw [botIdentity_52 L hz (by push_cast; omega)] at this
  simpa using this
end

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem matrixMulVecEq_8 (q : ℚ) (M : FlipCondition n K) (x : MatrixMvPolynomialCondition n K) : (q • M) *ᵥ x = (q : K) • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, mul_assoc]

theorem sumIdentity_320 {ι : Type} (s : Finset ι) (M : ι → FlipCondition n K) (x : MatrixMvPolynomialCondition n K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem isNilpotentEqRange {A : FlipCondition n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) :
    IsNilpotent.exp A - 1 = ∑ i ∈ Finset.range (N - 1), ((i + 1).factorial : ℚ)⁻¹ • A ^ (i + 1) := by
  rw [IsNilpotent.exp_eq_sum hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]

theorem isNilpotentMembership {A : FlipCondition n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {W W' : Submodule K (MatrixMvPolynomialCondition n K)}
    (hW : ∀ i : ℕ, ∀ x ∈ W, A ^ (i + 1) *ᵥ x ∈ W') {x : MatrixMvPolynomialCondition n K} (hx : x ∈ W) : (IsNilpotent.exp A - 1) *ᵥ x ∈ W' := by
  rw [isNilpotentEqRange hN h1, sumIdentity_320]
  exact Submodule.sum_mem _ fun i _ => by rw [matrixMulVecEq_8]; exact W'.smul_mem _ (hW i x hx)

omit [CharZero K] in
theorem matrixInProof_493 {ι κ : Type} {A : Matrix ι κ K} {r s : ℝ} (h : matrixInProof_25 v r A) (hs : r ≤ s) : matrixInProof_25 v s A :=
  fun i j => (h i j).trans hs

omit [CharZero K] in
theorem subringInProof_126 {ι : Type} {x : ι → K} {r s : ℝ} (h : subringInProof v r x) (hs : r ≤ s) : subringInProof v s x :=
  fun i => (h i).trans hs

omit [CharZero K] in
theorem matrixInProof_721 {A : FlipCondition n K} {R : ℝ} (h : matrixInProof_25 v R A) (h0 : 0 ≤ R) (i : ℕ) : matrixInProof_25 v (R ^ i) (A ^ i) := by
  induction i with
  | zero => simpa using (matrixMatrix_2 : matrixInProof_25 v 1 (1 : FlipCondition n K))
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (pow_nonneg h0 i) h0

theorem matrixIsNilpotent {A : FlipCondition n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {R B b : ℝ} (hA : matrixInProof_25 v R A) (h0 : 0 ≤ R)
    (hAlgebraMapMemO : R ≤ B) (hB : 1 ≤ B) (hb : 0 ≤ b) (hf : ∀ i, i < N → v.ν ((i.factorial : K)⁻¹) ≤ b) :
    matrixInProof_25 v (b * B ^ N * R) (IsNilpotent.exp A - 1) := by
  rw [isNilpotentEqRange hN h1]
  intro j k
  rw [Matrix.sum_apply]
  refine logBound_12 _ (mul_nonneg (mul_nonneg hb (pow_nonneg (by linarith) _)) h0) fun i hi => ?_
  have hi' : i + 1 < N := by simp at hi; omega
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  have e1 : v.ν (((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K)) ≤ b := by push_cast; exact hf _ hi'
  have e2 := matrixInProof_721 v hA h0 (i + 1) j k
  have e3Impl : R ^ (i + 1) ≤ B ^ N * R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0 hAlgebraMapMemO i).trans (pow_le_pow_right₀ hB (by omega))) h0
  calc _ ≤ b * R ^ (i + 1) := mul_le_mul e1 e2 (v.ν.nonneg _) hb
    _ ≤ b * (B ^ N * R) := by gcongr
    _ = _ := by ring

omit [CharZero K] in
theorem matrixInProof_732 {y : MatrixMvPolynomialCondition n K} {R : ℝ} (h : subringInProof v R y) (h0 : 0 ≤ R) : matrixInProof_25 v R (ad L K y) := by
  intro j k
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine logBound_12 _ h0 fun i _ => ?_
  rw [map_mul]
  calc _ ≤ R * 1 := mul_le_mul (h i) (oneBound_272 v _) (v.ν.nonneg _) h0
    _ = R := mul_one R
end

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem powMemV_2 {V : Submodule K (MatrixMvPolynomialCondition n K)} (hV : Lie.Sub L V) {y : MatrixMvPolynomialCondition n K} (hy : y ∈ V) (k : ℕ) {x : MatrixMvPolynomialCondition n K}
    (hx : x ∈ V) : (ad L K y ^ k) *ᵥ x ∈ V := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV y hy _ ih

theorem addIdentity_789 (g : GL (Fin n) K) (x : MatrixMvPolynomialCondition n K) : g.1 *ᵥ x = x + (g.1 - 1) *ᵥ x := by
  rw [sub_mulVec, one_mulVec, add_sub_cancel]

theorem vMembership_41 {c : ℕ} {V : Submodule K (MatrixMvPolynomialCondition n K)} (hV : Lie.Sub L V) {H y : MatrixMvPolynomialCondition n K} (hz : Zd L c H)
    (hy : y ∈ V ⊓ lo L H (-1)) {g : GL (Fin n) K} (hg : matrixInProof_7 L y g) {x : MatrixMvPolynomialCondition n K} (hx : x ∈ V) : g.1 *ᵥ x ∈ V := by
  rw [addIdentity_789, hg.2]
  exact V.add_mem hx (isNilpotentMembership (powEqZero_53 L hz hy.2) (by omega) (fun i x hx => powMemV_2 L hV hy.1 _ hx) hx)

theorem subMembership_34 {c : ℕ} {H y : MatrixMvPolynomialCondition n K} (hz : Zd L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : matrixInProof_7 L y g)
    {i : ℤ} {x : MatrixMvPolynomialCondition n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  rw [addIdentity_789, add_sub_cancel_left, hg.2]
  refine isNilpotentMembership (powEqZero_53 L hz hy) (by omega) (W := lo L H i) (fun k x hx => ?_) hx
  exact iSupMonoLe_2 L H (by push_cast; omega) (powMemSub L hy (k + 1) hx)

theorem subMembershipAddMemMem {c : ℕ} {H y : MatrixMvPolynomialCondition n K} (hz : Zd L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : matrixInProof_7 L y g)
    {i : ℤ} {x : MatrixMvPolynomialCondition n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x ∈ lo L H i := by
  have := iSupMonoLe_2 L H (by omega : i - 1 ≤ i) (subMembership_34 L hz hy hg hx)
  simpa using (lo L H i).add_mem hx this

theorem matrixInProof_712 {y : MatrixMvPolynomialCondition n K} {g : GL (Fin n) K} (hg : matrixInProof_7 L y g) : matrixInProof_7 L (-y) g⁻¹ := by
  have hn : IsNilpotent (ad L K (-y)) := by rw [PureShimura.L.matrixMapNegEq]; exact hg.1.neg
  refine ⟨hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hg.2, PureShimura.L.matrixMapNegEq, ← IsNilpotent.exp_add_of_commute (Commute.neg_right (Commute.refl _)) hg.1 hg.1.neg,
    add_neg_cancel, IsNilpotent.exp_zero]

variable (c : ℕ) (V : Submodule K (MatrixMvPolynomialCondition n K)) (H : MatrixMvPolynomialCondition n K)
def SubringMatrixCondition_10 (r : ℝ) (s : List (GL (Fin n) K)) : Prop := ∀ g ∈ s, ∃ y ∈ V ⊓ lo L H (-1), subringInProof v r y ∧ matrixInProof_7 L y g
variable {c V H}

theorem prodMemV (hV : Lie.Sub L V) (hz : Zd L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : SubringMatrixCondition_10 L v V H r s)
    {x : MatrixMvPolynomialCondition n K} (hx : x ∈ V) : s.prod.1 *ᵥ x ∈ V := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    exact vMembership_41 L hV hz hy hg (ih (fun g' h' => hs g' (by simp [h'])) hx)

theorem prodMemSub_2 (hz : Zd L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : SubringMatrixCondition_10 L v V H r s) {i : ℤ}
    {x : MatrixMvPolynomialCondition n K} (hx : x ∈ lo L H i) : s.prod.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    have e : g.1 *ᵥ (s.prod.1 *ᵥ x) - x = g.1 *ᵥ (s.prod.1 *ᵥ x - x) + (g.1 *ᵥ x - x) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact (lo L H (i - 1)).add_mem (subMembershipAddMemMem L hz hy.2 hg ih') (subMembership_34 L hz hy.2 hg hx)

theorem prodMemSubgroup {r : ℝ} {s : List (GL (Fin n) K)} (hs : SubringMatrixCondition_10 L v V H r s) : s.prod ∈ subgroupInProof_27 L K :=
  (subgroupInProof_27 L K).list_prod_mem fun g hg => Subgroup.subset_closure (by
    obtain ⟨y, -, -, e⟩ := hs g hg; exact ⟨y, e⟩)

theorem reverseInProof {r : ℝ} {s : List (GL (Fin n) K)} (hs : SubringMatrixCondition_10 L v V H r s) :
    SubringMatrixCondition_10 L v V H r (s.map (·⁻¹)).reverse := by
  intro g hg
  simp only [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨y, hy, hl, he⟩ := hs g' hg'
  refine ⟨-y, ⟨V.neg_mem hy.1, (lo L H (-1)).neg_mem hy.2⟩, fun i => ?_, matrixInProof_712 L he⟩
  simpa [AbsoluteValue.map_neg] using hl i

theorem matrixProd (hz : Zd L c H) {b r : ℝ} (hok : SubringLamCondition L v c b) (h0 : 0 ≤ r) (hr : r ≤ b) {s : List (GL (Fin n) K)}
    (hs : SubringMatrixCondition_10 L v V H r s) : matrixInProof_25 v (b ^ ((2 * c + 3) * s.length) * r) (s.prod.1 - 1) := by
  have hb := oneLeB_2 L v hok
  induction s with
  | nil => intro i j; simpa using h0
  | cons g s ih =>
    obtain ⟨y, hy, hl, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    have e1 : matrixInProof_25 v (b * b ^ (2 * c + 1) * r) (g.1 - 1) := by
      rw [hg.2]
      exact matrixIsNilpotent v (powEqZero_53 L hz hy.2) (by omega) (matrixInProof_732 L v hl h0) h0 hr hb (by linarith)
        (fun i hi => factorialLeB L v hok (by omega))
    have e2 : matrixInProof_25 v (b ^ (2 * c + 3)) g.1 := by
      have : g.1 = (g.1 - 1) + 1 := by abel
      rw [this]
      refine matrixInProof_25.add (matrixInProof_493 v e1 ?_) (matrixInProof_493 v matrixMatrix_2 ?_)
      · calc b * b ^ (2 * c + 1) * r ≤ b * b ^ (2 * c + 1) * b := by gcongr
          _ = b ^ (2 * c + 3) := by ring
      · exact one_le_pow₀ hb
    rw [List.prod_cons, Units.val_mul, List.length_cons]
    have e : g.1 * s.prod.1 - 1 = g.1 * (s.prod.1 - 1) + (g.1 - 1) := by noncomm_ring
    rw [e]
    have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
    refine matrixInProof_25.add (matrixInProof_493 v (e2.mul ih' (by linarith [hp (2 * c + 3)]) (mul_nonneg (pow_nonneg (by linarith) _) h0)) ?_)
      (matrixInProof_493 v e1 ?_)
    · apply le_of_eq; rw [show (2 * c + 3) * (s.length + 1) = (2 * c + 3) + (2 * c + 3) * s.length by ring, pow_add]; ring
    · rw [show b * b ^ (2 * c + 1) = b ^ (2 * c + 2) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by have := Nat.zero_le s.length; nlinarith)) h0

theorem wEqOne_2 {c : ℕ} {H : MatrixMvPolynomialCondition n K} (hz : Zd L c H) {w : GL (Fin n) K} (hm : PureShimura.L.MvPolynomialIsHomogeneousCondition L w.1) (hH : w.1 *ᵥ H = H)
    (hl : ∀ i x, x ∈ lo L H i → w.1 *ᵥ x - x ∈ lo L H (i - 1)) : w = 1 := by
  have key : ∀ i, wt L H i ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) := by
    intro i x hx
    have h1 : w.1 *ᵥ x ∈ wt L H i := by
      rw [iffEndMemEigenspaceIff_2] at hx ⊢
      have := congrArg (· *ᵥ x) (hm H)
      simp only [← mulVec_mulVec, hH] at this
      rw [← this, hx, mulVec_smul]
    have h2 := xEqZero_57 L ((wt L H i).sub_mem h1 hx) (hl i x (leISupOfLeLe_3 L H i hx))
    simpa [sub_eq_zero] using h2
  have : (⊤ : Submodule K (MatrixMvPolynomialCondition n K)) ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) :=
    hz.symm.le.trans (iSup₂_le fun i _ => key i)
  refine Units.ext (aEqB_72 fun x => ?_)
  have := this (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using this
end

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem powMemAdd_6 {H y : MatrixMvPolynomialCondition n K} {j : ℤ} (hy : y ∈ lo L H j) (k : ℕ) {x : MatrixMvPolynomialCondition n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l + k * j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := addMembership_12 L hy ih
    convert this using 2; push_cast; ring

theorem isNilpotentEqZ {A : FlipCondition n K} {N : ℕ} (hN : A ^ N = 0) (h2 : 2 ≤ N) {x z : MatrixMvPolynomialCondition n K} (h1 : A *ᵥ x = z)
    (hz : A *ᵥ z = 0) : (IsNilpotent.exp A - 1) *ᵥ x = z := by
  rw [isNilpotentEqRange hN (by omega), sumIdentity_320]
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  rw [hM, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range M, (((i + 1 + 1).factorial : ℚ)⁻¹ • A ^ (i + 1 + 1)) *ᵥ x = 0 := by
    intro i _
    rw [matrixMulVecEq_8, pow_succ, ← mulVec_mulVec, h1, pow_succ, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  rw [Finset.sum_eq_zero this, zero_add, matrixMulVecEq_8]
  simp [h1]

theorem subMembership_51 {H : MatrixMvPolynomialCondition n K} {π : FlipCondition n K} {j : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L H i, (i ∈ ({j} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({j} : Set ℤ) → π *ᵥ y = 0))
    {e : MatrixMvPolynomialCondition n K} (he : e ∈ lo L H j) : π *ᵥ e ∈ wt L H j ∧ e - π *ᵥ e ∈ lo L H (j - 1) := by
  let W : Submodule K (MatrixMvPolynomialCondition n K) := (wt L H j).comap π.mulVecLin ⊓ (lo L H (j - 1)).comap (1 - π).mulVecLin
  have key : lo L H j ≤ W := by
    refine iSup₂_le fun l hl x hx => ?_
    simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec]
    rcases hl.lt_or_eq with hl | hl
    · rw [(hπ l x hx).2 (by simp; omega)]
      exact ⟨Submodule.zero_mem _, by simpa using iSupMonoLe_2 L H (by omega) (leISupOfLeLe_3 L H l hx)⟩
    · subst hl
      rw [(hπ l x hx).1 (Set.mem_singleton _)]; exact ⟨hx, by simp⟩
  have := key he
  simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec] at this
  exact this

theorem vMembership_10 {V : Submodule K (MatrixMvPolynomialCondition n K)} {A π : FlipCondition n K} (hA : ∀ x ∈ V, A *ᵥ x ∈ V)
    (hπ : π ∈ Algebra.adjoin ℚ {A}) {x : MatrixMvPolynomialCondition n K} (hx : x ∈ V) : π *ᵥ x ∈ V := by
  induction hπ using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hA x hx
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, matrixMulVecEq_8, one_mulVec]; exact V.smul_mem _ hx
  | add a b _ _ iha ihb => rw [add_mulVec]; exact V.add_mem (iha hx) (ihb hx)
  | mul a b _ _ iha ihb => rw [← mulVec_mulVec]; exact iha (ihb hx)

omit [CharZero K] in
theorem subringInProof_153 {x : MatrixMvPolynomialCondition n K} {r : ℝ} (h : subringInProof v r x) : subringInProof v r (-x) := fun i => by
  simpa [AbsoluteValue.map_neg] using h i

omit [CharZero K] in
theorem subringInProof_422 {x y : MatrixMvPolynomialCondition n K} {r : ℝ} (hx : subringInProof v r x) (hy : subringInProof v r y) : subringInProof v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (subringInProof_153 v hy)

omit [CharZero K] in
theorem subringInProof_386 {a : K} {x : MatrixMvPolynomialCondition n K} {s r : ℝ} (ha : v.ν a ≤ s) (h : subringInProof v r x) (hs : 0 ≤ s) :
    subringInProof v (s * r) (a • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul ha (h i) (v.ν.nonneg _) hs

theorem subringInProof_186 {V : Submodule K (MatrixMvPolynomialCondition n K)} {H : MatrixMvPolynomialCondition n K} {r r' : ℝ} {s : List (GL (Fin n) K)}
    (hs : SubringMatrixCondition_10 L v V H r s) (h : r ≤ r') : SubringMatrixCondition_10 L v V H r' s := fun g hg => by
  obtain ⟨y, hy, hl, he⟩ := hs g hg; exact ⟨y, hy, subringInProof_126 v hl h, he⟩

def ihaInProof_2 (c RangeStepCondition_2 d : ℕ) : ℕ := 3 + (2 + RangeStepCondition_2 + d) * (2 * c + 1) + RangeStepCondition_2 + 2 * d
def ihaInProof (c RangeStepCondition_2 k : ℕ) : ℕ := (ihaInProof_2 c RangeStepCondition_2)^[k] 0
end

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem prodIdentity_96 {c RangeStepCondition_2 : ℕ} {b r : ℝ} (hok : SubringLamCondition L v c b) {V : Submodule K (MatrixMvPolynomialCondition n K)} (hV : Lie.Sub L V)
    {h : MatrixMvPolynomialCondition n K} (hz : Zd L c (-h)) (hHV : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V)
    (hAdjoinMembership_4 : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K (-h)}, matrixInProof_25 v (b ^ RangeStepCondition_2) π ∧
      ∀ i, ∀ y ∈ wt L (-h) i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (h0 : 0 ≤ r) (hr : r ≤ b) {m : MatrixMvPolynomialCondition n K} (hm : m ∈ V ⊓ lo L (-h) (-1)) (hMLeR_2 : subringInProof v r m) :
    ∃ s : List (GL (Fin n) K), s.length = c ∧ SubringMatrixCondition_10 L v V (-h) (b ^ (1 + RangeStepCondition_2 + ihaInProof c RangeStepCondition_2 c) * r) s ∧
      s.prod.1 *ᵥ h = h + m := by
  have hb := oneLeB_2 L v hok
  have hc : 2 ≤ c := by have := hok.1; omega
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hF : ∀ d, d ≤ ihaInProof_2 c RangeStepCondition_2 d := fun d => by unfold ihaInProof_2; omega
  have hDs : ∀ k, ihaInProof c RangeStepCondition_2 (k + 1) = ihaInProof_2 c RangeStepCondition_2 (ihaInProof c RangeStepCondition_2 k) := fun k => by
    simp only [ihaInProof, Function.iterate_succ_apply']
  have hMaxBound_2 : ∀ k ≤ c, ihaInProof c RangeStepCondition_2 k ≤ ihaInProof c RangeStepCondition_2 c := fun k hk =>
    (monotone_nat_of_le_succ fun k => by rw [hDs]; exact hF _) hk
  have inv : ∀ k, k ≤ c → ∃ s : List (GL (Fin n) K), ∃ e, s.length = k ∧
      SubringMatrixCondition_10 L v V (-h) (b ^ (1 + RangeStepCondition_2 + ihaInProof c RangeStepCondition_2 c) * r) s ∧ e ∈ V ∧ e ∈ lo L (-h) (-(k : ℤ) - 1) ∧
      subringInProof v (b ^ ihaInProof c RangeStepCondition_2 k * r) e ∧ s.prod.1 *ᵥ h = h + m - e := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], m, rfl, fun g hg => by simp at hg, hm.1, by simpa using hm.2, by simpa [ihaInProof] using hMLeR_2, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, e, hs1, hs2Impl, he1, he2Impl, hExpIdentity_2, hBijectiveKerEqSpanEq⟩ := ih (by omega)
      set j : ℤ := -(k : ℤ) - 1 with hj
      obtain ⟨π, primrecSuccPolynomial, hAsIdealNotMem, hIha⟩ := hAdjoinMembership_4 {j}
      have hpvImpl : π *ᵥ e ∈ V := vMembership_10 hHV primrecSuccPolynomial he1
      obtain ⟨hAevalEqPow, hplImpl⟩ := subMembership_51 L hIha he2Impl
      have hlpImpl : subringInProof v (b ^ RangeStepCondition_2 * (b ^ ihaInProof c RangeStepCondition_2 k * r)) (π *ᵥ e) :=
        hAsIdealNotMem.inlIdentity hExpIdentity_2 (hp0 _) (mul_nonneg (hp0 _) h0)
      have hj0 : j ≠ 0 := by omega
      have hBBoundIdentity : v.ν ((j : K)⁻¹) ≤ b := bBound_37 L v hok hj0 (abs_le.2 ⟨by omega, by omega⟩)
      set p := π *ᵥ e with hSpanIdentity
      set y : MatrixMvPolynomialCondition n K := (j : K)⁻¹ • p with hydef
      have hJLeK : (j : K) ≠ 0 := Int.cast_ne_zero.2 hj0
      have hjy : (j : K) • y = p := by rw [hydef, smul_smul, mul_inv_cancel₀ hJLeK, one_smul]
      have hyw : y ∈ wt L (-h) j := (wt L (-h) j).smul_mem _ hAevalEqPow
      have hyv : y ∈ V := V.smul_mem _ hpvImpl
      have uniformPoints_2 : y ∈ lo L (-h) (-1) := iSupMonoLe_2 L (-h) (by omega) (leISupOfLeLe_3 L (-h) j hyw)
      set mvPowerSeries_7 := ihaInProof c RangeStepCondition_2 k
      set SingleSubAddCancelCondition : ℝ := b ^ (1 + RangeStepCondition_2 + mvPowerSeries_7) * r with natAddInProof_5
      have hLogBound_51 : subringInProof v SingleSubAddCancelCondition y := by
        have := subringInProof_386 v hBBoundIdentity hlpImpl (by linarith)
        refine subringInProof_126 v this (le_of_eq ?_)
        rw [natAddInProof_5, pow_add, pow_add, pow_one]; ring
      have hN := powEqZero_53 L hz uniformPoints_2
      let g : GL (Fin n) K := (IsNilpotent.isUnit_exp ⟨2 * c + 1, hN⟩).unit
      have hg : matrixInProof_7 L y g := ⟨⟨2 * c + 1, hN⟩, IsUnit.unit_spec _⟩
      have hyh : ad L K y *ᵥ h = p := by
        rw [PureShimura.L.mulVecDotProductEq, ← Matrix.neg_mulVec, ← PureShimura.L.matrixMapNegEq, (iffEndMemEigenspaceIff_2 L).1 hyw, hjy]
      have hyp : ad L K y *ᵥ p = 0 := by rw [← hjy, mulVec_smul, PureShimura.L.valueEqZero_5, smul_zero]
      have hgh : (g.1 - 1) *ᵥ h = p := by rw [hg.2]; exact isNilpotentEqZ hN (by omega) hyh hyp
      have hme : m - e ∈ lo L (-h) (-1) :=
        (lo L (-h) (-1)).sub_mem hm.2 (iSupMonoLe_2 L (-h) (by omega) he2Impl)
      have hX : (g.1 - 1) *ᵥ (m - e) ∈ lo L (-h) (j - 1) := by
        rw [hg.2]
        refine isNilpotentMembership hN (by omega) (W := lo L (-h) (-1)) (fun i x hx => ?_) hme
        refine iSupMonoLe_2 L (-h) ?_ (powMemAdd_6 L (leISupOfLeLe_3 L (-h) j hyw) (i + 1) hx)
        push_cast
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      have hXv : (g.1 - 1) *ᵥ (m - e) ∈ V := by
        rw [sub_mulVec, one_mulVec]
        have hIntegralIdentityStrictBound : m - e ∈ V := V.sub_mem hm.1 he1
        exact V.sub_mem (vMembership_41 L hV hz ⟨hyv, uniformPoints_2⟩ hg hIntegralIdentityStrictBound) hIntegralIdentityStrictBound
      set B : ℝ := b ^ (2 + RangeStepCondition_2 + mvPowerSeries_7) with hB
      have hAlgebraMapMemO : SingleSubAddCancelCondition ≤ B := by
        rw [natAddInProof_5, hB, show 2 + RangeStepCondition_2 + mvPowerSeries_7 = (1 + RangeStepCondition_2 + mvPowerSeries_7) + 1 by ring, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp0 _)
      have hgb : matrixInProof_25 v (b * B ^ (2 * c + 1) * SingleSubAddCancelCondition) (g.1 - 1) := by
        rw [hg.2]
        exact matrixIsNilpotent v hN (by omega) (matrixInProof_732 L v hLogBound_51 (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
          hAlgebraMapMemO (hp _) (by linarith) (fun i hi => factorialLeB L v hok (by omega))
      have hSubringIdentity_39 : subringInProof v (b ^ mvPowerSeries_7 * r) (m - e) :=
        subringInProof_422 v (subringInProof_126 v hMLeR_2 (by nlinarith [hp mvPowerSeries_7])) hExpIdentity_2
      have eqnsInProof_3 := hgb.inlIdentity hSubringIdentity_39 (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _))
        (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
      set F := ihaInProof_2 c RangeStepCondition_2 mvPowerSeries_7 with hArgIdentity
      have b1Impl : b ^ mvPowerSeries_7 * r ≤ b ^ F * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hF _)) h0
      have b2Impl : b ^ RangeStepCondition_2 * (b ^ mvPowerSeries_7 * r) ≤ b ^ F * r := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by rw [hArgIdentity]; unfold ihaInProof_2; omega)) h0
      have b3Impl : b * B ^ (2 * c + 1) * SingleSubAddCancelCondition * (b ^ mvPowerSeries_7 * r) ≤ b ^ F * r := by
        have : b * B ^ (2 * c + 1) * SingleSubAddCancelCondition * (b ^ mvPowerSeries_7 * r) ≤ b * B ^ (2 * c + 1) * SingleSubAddCancelCondition * (b ^ mvPowerSeries_7 * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp0 _))
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _)) (mul_nonneg (hp0 _) h0))
        refine this.trans (le_of_eq ?_)
        rw [hB, natAddInProof_5, hArgIdentity]; unfold ihaInProof_2
        rw [← pow_mul]
        ring
      refine ⟨g :: s, e - p - (g.1 - 1) *ᵥ (m - e), by simp [hs1], ?_, ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨y, ⟨hyv, uniformPoints_2⟩, subringInProof_126 v hLogBound_51 (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb (by have := hMaxBound_2 k (by omega); omega)) h0), hg⟩
        · exact hs2Impl g' hg'
      · exact V.sub_mem (V.sub_mem he1 hpvImpl) hXv
      · have e0 : (-((k + 1 : ℕ) : ℤ) - 1) = j - 1 := by rw [hj]; push_cast; ring
        rw [e0]
        exact (lo L (-h) (j - 1)).sub_mem hplImpl hX
      · rw [hDs]
        exact subringInProof_422 v (subringInProof_422 v (subringInProof_126 v hExpIdentity_2 b1Impl) (subringInProof_126 v hlpImpl b2Impl)) (subringInProof_126 v eqnsInProof_3 b3Impl)
      · rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec, hBijectiveKerEqSpanEq, addIdentity_789,
          show h + m - e = h + (m - e) by abel, mulVec_add, hgh]
        abel
  obtain ⟨s, e, hs1, hs2Impl, -, he2Impl, -, hBijectiveKerEqSpanEq⟩ := inv c le_rfl
  rw [botIdentity_52 L hz (by omega : -(c : ℤ) - 1 < -c), Submodule.mem_bot] at he2Impl
  exact ⟨s, hs1, hs2Impl, by rw [hBijectiveKerEqSpanEq, he2Impl, sub_zero]⟩
end

theorem etaleCoordinatesMax_2 (hG : FinrankValuationConditionCondition) (hE : MvPolynomialSubgroupCondition_2) : MvPolynomialSubringCondition_4 := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  obtain ⟨etaleCoordinates, hCE⟩ := hE c
  refine ⟨max (1 + RangeStepCondition_2 + ihaInProof c RangeStepCondition_2 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b hok V h r hz hh hV hDistLeMul h0 hr
  have hb := oneLeB_2 L v hok
  have hz' := eqTopIffISup L hz
  have hHV : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [PureShimura.L.matrixMapNegEq, Matrix.neg_mulVec]; exact V.neg_mem (hV h hDistLeMul x hx)
  have hAdjoinMembership_4 := inclInProof_2 n L K v b hok (-h) hz' (subringInProof_153 v hh)
  obtain ⟨hIdealIdentityNotMem, -, -⟩ := hCE n L K v b hok
  refine ⟨fun m hm hMLeR_2 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, hs2Impl, hEquivIdentity⟩ := prodIdentity_96 L v hok hV hz' hHV hAdjoinMembership_4 h0 hr hm hMLeR_2
    exact ⟨s.prod, ⟨s, hs1.le, rfl, subringInProof_186 L v hs2Impl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, hEquivIdentity⟩
  obtain ⟨s, hs1, rfl, hs2Impl⟩ := hu
  have hs2' : SubringMatrixCondition_10 L v V (-h) r s := hs2Impl
  have hinv : SubringMatrixCondition_10 L v V (-h) r (s.map (·⁻¹)).reverse := reverseInProof L v hs2'
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨prodMemSubgroup L v hs2', ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => prodMemSub_2 L v hz' hs2' hy, ?_⟩
  · refine matrixInProof_493 v (matrixProd L v hz' hok h0 hr hs2') (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => prodMemV L v hV hz' hs2' hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact prodMemV L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : SubringMatrixCondition_10 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ subgroupInProof_27 L K :=
        (subgroupInProof_27 L K).mul_mem ((subgroupInProof_27 L K).inv_mem (prodMemSubgroup L v hs2')) (prodMemSubgroup L v hs'')
      have hm : PureShimura.L.MvPolynomialIsHomogeneousCondition L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (hIdealIdentityNotMem hmem).1).1
      refine wEqOne_2 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := prodMemSub_2 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact prodMemSub_2 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact prodMemSub_2 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (iSupMonoLe_2 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)

theorem matrixAeval_4 : MvPolynomialSubringCondition_4 := etaleCoordinatesMax_2 matrixAeval subgroupClosureLe

end PureShimura.AdicIndexBounds
