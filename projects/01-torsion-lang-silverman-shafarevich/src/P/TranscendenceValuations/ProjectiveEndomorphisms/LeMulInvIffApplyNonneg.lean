import P.TranscendenceValuations.ProjectiveEndomorphisms.ValueGroupValuation
import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.B.CommuteDiagonalDiagonalMapTheory
open MvPolynomial Module ValuationHeightToolkit FunctionFieldHeights Arithmetic.V.EffectiveForm Height NumberField
open Arithmetic.V (PointImpl)
open Fintype (card)
noncomputable section

variable {σ τ L F : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem sumIffAeval {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := boxInProof (addBound_16 h) e le_rfl
theorem sq1Impl (g : ℕ) : (g + 65536) * (g + 65536) ≤ T 1 g := idealLeValuationBound (containsSpecialLinear 0 g)
attribute [local irreducible] T
theorem boundedDegree_10 (a : Bounded g P) (h : g ≤ g') : Bounded g' P := (fromBlocksIdentity σ σ g g' P P).1 h a
theorem mvPolynomialBound_3 (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ 0 0 0 0).2.2.1 i
theorem b1Impl : Bounded g (1 : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow
theorem boundedDegree_39 (a : Bounded g P) (b : Bounded g Q) : Bounded (g + 1) (P + Q) := (fromBlocksIdentity σ σ g g P Q).2.2.2.2.2.1 a b
theorem boundedDegree_11 (a : Bounded g P) (b : Bounded g' Q) : Bounded (g + g') (P * Q) := (fromBlocksIdentity σ σ g g' P Q).2.2.2.2.2.2.1 a b
theorem continuousAtEqHasStrictFDerivAt (a : Bounded g P) (i : σ) : Bounded (2 * g) (pderiv i P) := (fromBlocksIdentity σ σ g g P P).2.2.2.2.2.2.2.2.1 a i
theorem boundedDegreeRename_3 (a : Bounded g P) (e : σ → τ) : Bounded g (rename e P) := (fromBlocksIdentity σ τ g g P P).2.2.2.2.2.2.2.2.2.1 a e
variable [Field L] [Field F] {w : τ → L} {x y : L} {c d : F} {z : PointImpl L F}
theorem quotOfSize_10 (a : QuotOfSize g w x) (h : g ≤ g') : QuotOfSize g' w x := let ⟨p, q, a, b, e⟩ := a; ⟨p, q, boundedDegree_10 a h, boundedDegree_10 b h, e⟩
theorem quotOfSizeAeval_2 (a : Bounded g P) (e : σ → τ) : QuotOfSize g w (aeval (w ∘ e) P) := ⟨_, 1, boundedDegreeRename_3 a e, b1Impl, by simp, by simp [aeval_rename]⟩
theorem q1Impl : QuotOfSize g w 1 := ⟨1, 1, b1Impl, b1Impl, by simp, by simp⟩
theorem computableGtMul_2 : QuotOfSize g w x → QuotOfSize g' w y → QuotOfSize (g + g') w (x * y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, boundedDegree_11 a a', boundedDegree_11 b b', by rw [map_mul]; exact mul_ne_zero n n', by rw [map_mul, map_mul, mul_mul_mul_comm, e, e']⟩
theorem computableGt_4 (h : QuotOfSize g w x) : QuotOfSize g w x⁻¹ := by
  obtain rfl | n := eq_or_ne x 0
  · rwa [inv_zero]
  obtain ⟨p, q, a, b, m, e⟩ := h
  exact ⟨q, p, b, a, e ▸ mul_ne_zero m n, by rw [← e, mul_inv_cancel_right₀ n]⟩
theorem computableGt_50 : QuotOfSize g w x → QuotOfSize g w (-x) := fun ⟨p, q, a, b, n, e⟩ =>
  ⟨-p, q, (fromBlocksIdentity τ τ g g p p).2.2.2.2.1 a, b, n, by rw [mul_neg, e, map_neg]⟩
theorem computableGtAdd_2 : QuotOfSize g w x → QuotOfSize g' w y → QuotOfSize (g + g' + 1) w (x + y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, boundedDegree_39 (boundedDegree_11 a b') (boundedDegree_11 b a'), boundedDegree_10 (boundedDegree_11 b b') (Nat.le_succ _), by rw [map_mul]; exact mul_ne_zero n n', by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
theorem computableGtProd {f : σ → L} (h : ∀ i, QuotOfSize g w (f i)) (s : Finset σ) : QuotOfSize (s.card * g) w (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact q1Impl
  | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, mul_comm (f i)]; exact computableGtMul_2 ih (h i)
theorem computableGtPow_6 (h : QuotOfSize g w x) (n : ℕ) : QuotOfSize (n * g) w (x ^ n) := by simpa using computableGtProd (fun _ => h) (Finset.range n)
theorem computableGtSum_3 {f : σ → L} (h : ∀ i, QuotOfSize g w (f i)) (s : Finset σ) : QuotOfSize (s.card * (g + 1)) w (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, (fromBlocksIdentity τ τ _ 0 0 0).2.1, b1Impl, by simp, by simp⟩
  | cons i s n ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm (f i)]; exact computableGtAdd_2 ih (h i)
theorem quotOfSizeCard_6 [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} (h : ∀ i j, QuotOfSize g w (A i j)) :
    QuotOfSize ((card σ).factorial * (card σ * g + 1)) w A.det := by
  rw [Matrix.det_apply, ← Fintype.card_perm]
  refine computableGtSum_3 (fun s => ?_) _
  have := computableGtProd (fun i => h (s i) i) .univ
  rcases Int.units_eq_one_or s.sign with e | e <;> rw [e]
  exacts [by rwa [one_smul], by rw [Units.neg_smul, one_smul]; exact computableGt_50 this]
theorem mvPolynomialLeCard [Fintype σ] (h : MvPolynomialBoundedDegreeCondition_8) : ({H : MvPolynomial σ ℤ | Bounded g H} ×ˢ {H : MvPolynomial σ ℤ | Bounded g H}).encard ≤
    (T 8 (g + card σ) * T 8 (g + card σ) : ℕ) := by
  rw [Set.encard_prod, Nat.cast_mul]; exact mul_le_mul' (h σ g) (h σ g)
theorem cardLeN_4 {α : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) : ∃ _ : Fintype S, card S ≤ n :=
  have := (Set.finite_of_encard_le_coe h).fintype
  ⟨this, by rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h⟩
def submoduleAddSubmonoid (z : PointImpl L F) (x : L) (c : F) : Prop := ∃ a : z.A, a.1 = x ∧ z.φ a = c
theorem aevalIdentity_2 (h : x ∈ z.A) : submoduleAddSubmonoid z x (z.val x) := ⟨⟨x, h⟩, rfl, (ProjectiveDynamics.ArithmeticUnivCondition.evalIdentity_13 z ⟨x, h⟩).symm⟩
namespace submoduleAddSubmonoid
theorem val : submoduleAddSubmonoid z x c → z.val x = c := by rintro ⟨a, rfl, rfl⟩; exact ProjectiveDynamics.ArithmeticUnivCondition.evalIdentity_13 z a
theorem aevalIff : submoduleAddSubmonoid z 0 c → c = 0 := fun ⟨_, e, f⟩ => f.symm.trans ((congrArg z.φ (Subtype.ext e)).trans (map_zero _))
theorem mul : submoduleAddSubmonoid z x c → submoduleAddSubmonoid z y d → submoduleAddSubmonoid z (x * y) (c * d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul _ _ _⟩
theorem intermediateFieldGt : submoduleAddSubmonoid z x c → submoduleAddSubmonoid z y d → submoduleAddSubmonoid z (x - y) (c - d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub _ _ _⟩
theorem pow (n : ℕ) : submoduleAddSubmonoid z x c → submoduleAddSubmonoid z (x ^ n) (c ^ n) := by rintro ⟨a, rfl, rfl⟩; exact ⟨a ^ n, rfl, map_pow _ _ _⟩
theorem fderivIdentity (h : submoduleAddSubmonoid z x c) (n : x ≠ 0) (m : x⁻¹ ∈ z.A) : c ≠ 0 ∧ submoduleAddSubmonoid z x⁻¹ c⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  have := ProjectiveDynamics.ArithmeticUnivCondition.mvPolynomialIdentity z a n m
  exact ⟨left_ne_zero_of_mul_eq_one this, ⟨_, m⟩, rfl, eq_inv_of_mul_eq_one_right this⟩
theorem ev {ξ : σ → L} {t : σ → F} (h : ∀ l, submoduleAddSubmonoid z (ξ l) (t l)) (P : MvPolynomial σ ℤ) : submoduleAddSubmonoid z (aeval ξ P) (aeval t P) := by
  choose a e f using h
  exact ⟨aeval a P, _root_.funext e ▸ ProjectiveDynamics.ArithmeticUnivCondition.mvPolynomialIdentity_26 z.A.subtype a P, _root_.funext f ▸ ProjectiveDynamics.ArithmeticUnivCondition.mvPolynomialIdentity_26 z.φ a P⟩
theorem det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} {B : Matrix σ σ F} (h : ∀ i j, submoduleAddSubmonoid z (A i j) (B i j)) : submoduleAddSubmonoid z A.det B.det := by
  choose a e f using h
  exact ⟨(Matrix.of a).det, (z.A.subtype.map_det _).trans (congrArg _ (Matrix.ext e)), (z.φ.map_det _).trans (congrArg _ (Matrix.ext f))⟩
end submoduleAddSubmonoid
section
variable (f : AbsoluteValue F ℝ) {t : σ → F} {δ : ℝ}
theorem natAbsIdentity_39 (c : ℤ) : f c = f c.natAbs := by
  rcases Int.natAbs_eq c with e | e <;> conv_lhs => rw [e]
  exacts [by rw [Int.cast_natCast], by rw [Int.cast_neg, f.map_neg, Int.cast_natCast]]
theorem optionEquivLeftEqZero (h : ∀ l, f (t l) < δ) (d : δ ≤ 1) {α : σ →₀ ℕ} (n : α ≠ 0) : f (∏ l ∈ α.support, t l ^ α l) < δ := by
  classical
  obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 n
  rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow]
  refine ((mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun x => f x ≤ 1) (fun a b p q => (f.map_mul a b).trans_le
    (mul_le_one₀ p (f.nonneg _) q)) (map_one f).le fun i _ => ?_)).trans
    (pow_le_of_le_one (f.nonneg _) ((h l).le.trans d) (Finsupp.mem_support_iff.1 m))).trans_lt (h l)
  rw [map_pow]; exact pow_le_one₀ (f.nonneg _) ((h i).le.trans d)
theorem coeffEqSupport [DecidableEq σ] (e : aeval t P = 0) (n : P.coeff 0 ≠ 0) :
    f (P.coeff 0).natAbs = f (∑ α ∈ P.support.erase 0, P.coeff α * ∏ l ∈ α.support, t l ^ α l) := by
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  rw [← natAbsIdentity_39, ← f.map_neg]
  exact congrArg f (neg_eq_of_add_eq_zero_right (by simpa using e))
end
variable [NumberField F] {t : σ → F} (b : Bounded g P) (e : aeval t P = 0) (n : P.coeff 0 ≠ 0)
theorem nIdentity_3 (v : InfinitePlace F) (n : ℕ) : v n = n := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
theorem toFinsetLeFinrank {N : ℕ} (h : (N : F) ≠ 0) : ∑ w ∈ (heightOneSpectrumDistinct_2 h).toFinset, prodIdentity_5 w ≤ finrank ℚ F * Real.log N := by
  have e := infinitePlaceEqZero_6 h
  rw [finsum_eq_sum_of_support_subset (s := (heightOneSpectrumDistinct_2 h).toFinset) _ fun w k => (Set.Finite.mem_toFinset _).2 fun e => k (by
    simp only [e, Real.log_one])] at e
  simp only [nIdentity_3] at e
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at e
  rw [eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w k => neg_le_neg (Real.log_le_log (FinitePlace.pos_iff.2 h) ?_)
  obtain ⟨m, rfl⟩ := ((primeIff_2 w).2 N).1 ((oneBound_75 w N).lt_of_ne ((Set.Finite.mem_toFinset _).1 k))
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg w _) (oneBound_75 w m)
include b e n
theorem valuationBound_14 (v : InfinitePlace F) : ∃ l, ((2 ^ g).factorial : ℝ)⁻¹ ≤ v.1 (t l) := by
  classical
  by_contra! h
  have inlInr_2 : (0 : ℝ) < (2 ^ g).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h1 := (coeffEqSupport v.1 e n).trans_le ((v.1.sum_le _ _).trans (Finset.sum_le_sum fun α m => (v.1.map_mul _ _).trans_le (mul_le_mul
    ((natAbsIdentity_39 v.1 _).trans (nIdentity_3 v _)).le (optionEquivLeftEqZero v.1 h (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)))
    (Finset.ne_of_mem_erase m)).le (v.1.nonneg _) (Nat.cast_nonneg _))))
  have h2 := b.2.trans (Nat.self_le_factorial _)
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at h2
  rw [show v.1 _ = _ from nIdentity_3 v _, ← Finset.sum_mul, ← Nat.cast_sum, le_mul_inv_iff₀ inlInr_2, ← Nat.cast_mul, Nat.cast_le] at h1
  have := Int.natAbs_pos.2 n
  nlinarith
theorem valuationBound_39 (v : FinitePlace F) : ∃ l, v ((2 ^ g).factorial : ℕ) ≤ v.1 (t l) := by
  classical
  by_contra! h
  obtain ⟨m, k⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 n)
    ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 n)).trans b.2)
  refine ((coeffEqSupport v.1 e n).trans_lt (Finset.sum_induction _ (fun x => v x < v ((2 ^ g).factorial : ℕ))
    (fun x y p q => (v.add_le x y).trans_lt (max_lt p q)) ((map_zero v).trans_lt (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    fun α u => (map_mul v _ _).trans_lt ((mul_le_of_le_one_left (apply_nonneg v _) ((natAbsIdentity_39 v.1 _).trans_le (oneBound_75 v _))).trans_lt
      (optionEquivLeftEqZero v.1 h (oneBound_75 v _) (Finset.ne_of_mem_erase u))))).not_ge ?_
  rw [k, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (oneBound_75 v m)

omit b e n in
theorem matrixLoc (al : CharZeroFamCondition) (cd : MvPolynomialBoundedDegreeCondition_8) (subringInProof_18 : CharZeroFamCondition_2) : CharZeroNumberFieldCondition_2 := by
  intro L F τ κ ι ι' B κ' _ _ _ _ _ _ _ _ _ _ g r y w z a b g₀ j u C evalEqZero_3 coeffIffRange differentiableOnGtEval a0 g0Impl matrixInProof_10 qjImpl loc fs
  have s0 : r * g + g + (g + g) + g ≤ T 1 g := le_trans (by nlinarith) (sq1Impl g)
  generalize hs : r * g + g + (g + g) = s at s0
  have valuationLtIsAlgebraic : g ≤ s := by omega
  have mem : ∀ {x}, QuotOfSize s w x → x ∈ z.A := fun h => differentiableOnGtEval _ (quotOfSize_10 h (boxInProof ((Nat.le_add_right _ _).trans s0)))
  have inv := fun {x} (h : QuotOfSize g w x) n => (aevalIdentity_2 (mem (quotOfSize_10 h valuationLtIsAlgebraic))).fderivIdentity n (mem (computableGt_4 (quotOfSize_10 h valuationLtIsAlgebraic)))
  have q0 := matrixInProof_10 g₀ (.inl rfl)
  have q1Impl := fun i => matrixInProof_10 _ (.inr (.inl ⟨i, rfl⟩))
  have q2Impl := fun i => matrixInProof_10 _ (.inr (.inr ⟨i, rfl⟩))
  have key : ∀ (f : AbsoluteValue F ℝ) (δ : ℝ), 0 < δ → (∀ (σ : Type) (P : MvPolynomial σ ℤ) (t : σ → F), Bounded (T 33 g) P →
      aeval t P = 0 → P.coeff 0 ≠ 0 → ∃ l, δ ≤ f (t l)) → ∃ β, (∀ i, δ ≤ f (z.val (u β i)) ∧ δ ≤ (f (z.val (u β i)))⁻¹) ∧
      δ * ⨆ i, f (z.val g₀ * z.val (a i)) ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := fun f δ d0 h => by
    obtain ⟨_, c⟩ := cardLeN_4 (S := {x | QuotOfSize s w x ∧ f (z.val x) < δ}) (le_trans (Set.encard_le_encard (by
      rintro x ⟨⟨p, q, a, b, n, e⟩, -⟩
      exact ⟨(p, q), ⟨a, b⟩, (eq_div_of_mul_eq n ((mul_comm _ _).trans e)).symm⟩))
      ((Set.encard_image_le (fun p : _ × _ => aeval w p.1 / aeval w p.2) _).trans (mvPolynomialLeCard (g := s) cd)))
    have k1Impl : T 8 (s + card κ) ≤ T 10 g := sumIffAeval (le_trans (by have := evalEqZero_3.2.1; omega) s0)
    obtain ⟨O, o, k⟩ : ∃ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) ∧ ∀ x, QuotOfSize s w x → 1 ≤ O.valuation x → δ ≤ f (z.val x) := by
      by_contra! n
      obtain ⟨R, r1, r2, addBound⟩ := subringInProof_18 L τ {x | QuotOfSize s w x ∧ f (z.val x) < δ} (T 12 g) y (↑) ⟨evalEqZero_3.1, cMFieldProperties 2 10
        ((Le.subInProof_2 (cardLeMinpoly 10 (by have := evalEqZero_3.2.1; omega))).add (((Le.subInProof_2 k1Impl).mul (Le.subInProof_2 k1Impl)).lamInProof_2 c)), fun l =>
        (al L τ κ s y w l ⟨evalEqZero_3.1, evalEqZero_3.2.1.trans valuationLtIsAlgebraic, fun l => (evalEqZero_3.2.2 l).imp fun _ h => ⟨h.1, boundedDegree_10 h.2.1 valuationLtIsAlgebraic, h.2.2⟩⟩ l.2.1).imp fun _ h =>
          ⟨h.1, boundedDegree_10 h.2.1 (boxInProof ((unfoldContainsSpecialLinearLe le_rfl (Nat.le_add_right _ _)).trans k1Impl)), h.2.2⟩⟩
        fun O o => let ⟨x, p, q, t⟩ := n O o; ⟨⟨x, p, t⟩, q⟩
      obtain ⟨l, m⟩ := h _ R (fun l => z.val l.1) (boundedDegree_10 r1 (sumIffAeval le_rfl)) (submoduleAddSubmonoid.aevalIff (z := z) (by
        rw [← r2]; exact submoduleAddSubmonoid.ev (fun l => aevalIdentity_2 (mem l.2.1)) R)) addBound
      exact m.not_gt l.2.2
    obtain ⟨β, u1, primrecGtUnpair⟩ := loc O o
    obtain ⟨-, j1Impl, j2Impl⟩ := qjImpl β
    have p : 0 ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := mul_nonneg (f.nonneg _) (Real.iSup_nonneg fun _ => f.nonneg _)
    refine ⟨β, fun i => ⟨k _ (quotOfSize_10 (j2Impl i).2 valuationLtIsAlgebraic) (u1 i).ge, ?_⟩, (le_div_iff₀' d0).1 (Real.iSup_le (fun i => (le_div_iff₀' d0).2 ?_) (by positivity))⟩
    · rw [← map_inv₀, ← (inv (j2Impl i).2 (j2Impl i).1).2.val]
      exact k _ (computableGt_4 (quotOfSize_10 (j2Impl i).2 valuationLtIsAlgebraic)) (by rw [map_inv₀, u1, inv_one])
    obtain e | e := eq_or_ne (a i) 0
    · rwa [e, (aevalIdentity_2 z.A.zero_mem).aevalIff, mul_zero, map_zero, mul_zero]
    have v0 : 0 < O.valuation (g₀ * a i) := (Valuation.pos_iff _).2 (mul_ne_zero g0Impl e)
    have wittVector := ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)))).trans primrecGtUnpair
    obtain ⟨l, -, m⟩ := Finset.exists_mem_eq_sup (.univ : Finset ι') (Finset.nonempty_iff_ne_empty.2 fun c => v0.not_ge (by
      rwa [valueGroupInProof, c, Finset.sup_empty, bot_eq_zero, mul_zero] at wittVector)) fun i => O.valuation (b i)
    have := k _ (hs ▸ computableGtMul_2 (computableGtMul_2 (computableGtPow_6 j1Impl r) (q2Impl l)) (computableGtMul_2 (computableGt_4 q0) (computableGt_4 (q1Impl i)))) (by
      rw [← mul_inv, map_mul, map_inv₀, le_mul_inv_iff₀ v0, one_mul, map_mul _ (_ ^ r), map_pow, ← m]; exact wittVector)
    rw [((((aevalIdentity_2 (mem (quotOfSize_10 j1Impl valuationLtIsAlgebraic))).pow r).mul (aevalIdentity_2 (mem (quotOfSize_10 (q2Impl l) valuationLtIsAlgebraic)))).mul ((inv q0 g0Impl).2.mul (inv (q1Impl i) e).2)).val, ← mul_inv,
      map_mul, map_inv₀, le_mul_inv_iff₀ (f.pos (mul_ne_zero (inv q0 g0Impl).1 (inv (q1Impl i) e).1)), map_mul f (_ ^ r)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => f (z.val (b i))) (Finite.bddAbove_range _) l) (f.nonneg _))
  obtain ⟨N, hN⟩ : ∃ N, N = (2 ^ T 33 g).factorial := ⟨_, rfl⟩
  have inlInr_2 : 0 < N := hN ▸ Nat.factorial_pos _
  have submoduleMatrix : (0 : ℝ) < N := Nat.cast_pos.2 inlInr_2
  have N2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have hi := fun v : InfinitePlace F => key v.1 _ (inv_pos.2 submoduleMatrix) fun _ _ _ p q s => hN ▸ valuationBound_14 p q s v
  have hf := fun v : FinitePlace F => key v.1 _ (FinitePlace.pos_iff.2 N2) fun _ _ _ p q s => hN ▸ valuationBound_39 p q s v
  have h0 := fun β => And.intro (inv (qjImpl β).2.1 (qjImpl β).1).1 fun i => (inv ((qjImpl β).2.2 i).2 ((qjImpl β).2.2 i).1).1
  have a1 : (fun i => z.val g₀ * z.val (a i)) ≠ 0 := let ⟨i, e⟩ := Function.ne_iff.1 a0
    Function.ne_iff.2 ⟨i, mul_ne_zero (inv q0 g0Impl).1 (inv (q1Impl i) e).1⟩
  have m := logHeightBound_33 a1 (b := fun i => z.val (b i)) (fun e => by
      obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
      obtain ⟨β, -, h⟩ := hi v
      simp only [show ∀ i, z.val (b i) = 0 from congrFun e, map_zero, Real.iSup_const_zero, mul_zero] at h
      exact (mul_pos (inv_pos.2 submoduleMatrix) (valuePos_83 v.1 (fun _ => v.1.pos) a1)).not_ge h) _ _ h0 C
    (fun α β => by simpa using sumIdentityLeFinrank (F' := F) _ _ h0 C fs α β) r 0 N inlInr_2 (fun v => (hi v).imp fun _ h => (inv_mul_le_iff₀ submoduleMatrix).1 h.2)
    (fun v => (hf v).imp fun _ h => h.2) ∅ (heightOneSpectrumDistinct_2 N2).toFinset (fun _ h => absurd h (Finset.notMem_empty _)) fun v h => by
      obtain ⟨β, p, q⟩ := hf v
      rw [show v N = 1 from by_contra fun z => h ((Set.Finite.mem_toFinset _).2 z)] at p q
      exact ⟨β, fun i => le_antisymm ((one_le_inv₀ (one_pos.trans_le (p i).1)).1 (p i).2) (p i).1, (one_mul _).ge.trans q⟩
  rw [show logHeight (fun i => z.val g₀ * z.val (a i)) = _ from logHeight_smul_eq_logHeight (fun i => z.val (a i)) (inv q0 g0Impl).1] at m
  have l1 : (((2 + r) * N : ℕ) : ℝ) ≤ (T 50 g : ℕ) := Nat.cast_le.2 (hN ▸ cMFieldProperties 5 33
    (((Le.ackBound (j := 3)).add (Le.subInProof_2 (cardLeMinpoly 33 coeffIffRange))).mul (((Le.ackBound (j := 0)).pow (Le.subInProof_2 le_rfl)).primrecGtFactorial)))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at l1
  have l2Impl := mul_le_mul_of_nonneg_left (toFinsetLeFinrank N2) (Nat.cast_nonneg r)
  have expLeNorm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.log_le_self submoduleMatrix.le) (add_nonneg zero_le_two (Nat.cast_nonneg r))).trans
    l1) (Nat.cast_nonneg (finrank ℚ F))
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  linarith

end
end EffectiveElimination.B.CommuteDiagonalDiagonalMapTheory
