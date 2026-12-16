import P.TranscendenceValuations.ProjectiveEndomorphisms.Frame
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalHneTop
import P.TranscendenceValuations.ProjectiveLineMaps.UnfoldMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (MvPolynomialCarrier K N)}
open Height
variable [NumberField K] [NumberField L] {ι κ : Type} [Fintype ι] [Fintype κ] {U V : ℝ}

def varLocalHeight (x : ι → K) : ℝ := logHeight x / finrank ℚ K
theorem logIdentity_2 (x : MvPolynomialCarrier K N) : ht x = varLocalHeight x := rfl
theorem finrankStrictBound_2 (K : Type) [Field K] [NumberField K] : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
theorem valueNonneg_7 (x : ι → K) : 0 ≤ varLocalHeight x := div_nonneg (logHeight_nonneg x) (finrankStrictBound_2 K).le
theorem logHeightSmulEqLogHeightLogHeightEq (x : ι → K) {c : K} (h : c ≠ 0) : varLocalHeight (c • x) = varLocalHeight x := by rw [varLocalHeight, logHeight_smul_eq_logHeight x h, varLocalHeight]
theorem powEqMul_9 (x : ι → K) (n : ℕ) : varLocalHeight (x ^ n) = n * varLocalHeight x := by rw [varLocalHeight, logHeight_pow, mul_div_assoc, varLocalHeight]
theorem divEqDivIffNeEq (s : K →+* L) (x : ι → K) : varLocalHeight (s ∘ x) = varLocalHeight x := by
  rw [varLocalHeight, varLocalHeight, div_eq_div_iff (finrankStrictBound_2 L).ne' (finrankStrictBound_2 K).ne', mul_comm, mul_comm (logHeight x)]
  exact ProjectiveLineDynamics.M.unfoldMatrix K L ι s x
theorem valueEqZero_33 : varLocalHeight (0 : ι → K) = 0 := by rw [varLocalHeight, logHeight_zero, zero_div]
theorem mulLeAdd_4 (x : ι → K) (y : κ → K) : varLocalHeight (fun a : ι × κ => x a.1 * y a.2) ≤ varLocalHeight x + varLocalHeight y := by
  have z := add_nonneg (valueNonneg_7 x) (valueNonneg_7 y)
  obtain rfl | a := eq_or_ne x 0
  · simp only [Pi.zero_apply, zero_mul]; exact valueEqZero_33.trans_le z
  obtain rfl | b := eq_or_ne y 0
  · simp only [Pi.zero_apply, mul_zero]; exact valueEqZero_33.trans_le z
  rw [varLocalHeight, logHeight_fun_mul_eq a b, add_div]; rfl
theorem elimExactsLe {x : ι → K} {y : κ → K} (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : varLocalHeight y ≤ varLocalHeight x := by
  have : ∀ a, ∃ s : Fin 2 × ι ⊕ Unit, y a = Sum.elim (fun p => ![-1, 1] p.1 * x p.2) (0 : Unit → K) s := fun a => by
    rcases h a with h | ⟨b, h | h⟩
    exacts [⟨.inr (), h⟩, ⟨.inl (1, b), by simpa using h⟩, ⟨.inl (0, b), by simpa using h⟩]
  choose g hg using this
  have := mulLeAdd_4 ![-1, 1] x
  rw [show varLocalHeight ![(-1 : K), 1] = 0 by rw [varLocalHeight, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one, zero_div],
    zero_add] at this
  rw [show y = _ ∘ g from funext hg]
  exact (div_le_div_of_nonneg_right ((logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq _).le) (finrankStrictBound_2 K).le).trans this
theorem sumLeCard_27 [Nonempty κ] (A : ι × κ → K) (x : κ → K) :
    varLocalHeight (fun j => ∑ i, A (j, i) * x i) ≤ Fintype.card κ + varLocalHeight A + varLocalHeight x := by
  have := logHeight_linearMap_apply_le A x
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at this
  rw [varLocalHeight, varLocalHeight, varLocalHeight, add_assoc, ← add_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (finrankStrictBound_2 K)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (Fintype.card κ))) (finrankStrictBound_2 K).le]
theorem small {ρ W : Type} [AddCommGroup W] [Module K W] (R : ρ → κ → K) {J : ℝ} (J0Impl : 0 ≤ J) (hR : ∀ i, varLocalHeight (R i) ≤ J)
    (φ : (κ → K) →ₗ[K] W) (h : ∃ v, φ v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v, φ v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧ varLocalHeight v ≤ Fintype.card κ * J + Fintype.card κ ^ 2 := by
  classical
  obtain ⟨v, ⟨v1, v2⟩, aevalEqZero⟩ := (measure fun v : κ → K => (Finset.univ.filter fun a => v a ≠ 0).card).wf.has_min _ h
  obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := ProjectiveLineDynamics.logHeightDistinct (Sum.elim R fun a : {a // v a = 0} => Pi.single a.1 1) (J * finrank ℚ K)
    (mul_nonneg J0Impl (finrankStrictBound_2 K).le) (by
      rintro (i | a) <;> refine (div_le_iff₀ (finrankStrictBound_2 K)).1 ?_
      · exact hR i
      · refine le_trans (elimExactsLe (x := (0 : Unit → K) ^ 0) fun b => ?_) (by rwa [powEqMul_9, Nat.cast_zero, zero_mul])
        by_cases c : b = a <;> simp [c])
    ⟨v, fun z => v1 (by rw [z, map_zero]), by rintro (i | a); exacts [v2 i, by simp [a.2]]⟩
  have submoduleExpSym : ∀ a, v a = 0 → w a = 0 := fun a z => by simpa using w1Impl (.inr ⟨a, z⟩)
  refine ⟨w, fun z => ?_, fun i => w1Impl (.inl i), ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 finsuppStrictBound
    replace ha : w a ≠ 0 := ha
    refine aevalEqZero (v - (v a / w a) • w) ⟨by rwa [map_sub, map_smul, z, smul_zero, sub_zero], fun i => by
      rw [dotProduct_sub, dotProduct_smul, v2, show R i ⬝ᵥ w = 0 from w1Impl (.inl i), smul_zero, sub_zero]⟩
      (Finset.card_lt_card ⟨fun b => ?_, fun c => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt fun c => by simp [c, submoduleExpSym b c]
    · simpa [ha] using c (Finset.mem_filter.2 ⟨Finset.mem_univ a, mt (submoduleExpSym a) ha⟩)
  · have : Real.log ((Fintype.card κ).factorial : ℝ) ≤ Fintype.card κ ^ 2 :=
      (Real.log_le_log (by positivity) (show _ ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ by
        exact_mod_cast Nat.factorial_le_pow _)).trans (by
        rw [Real.log_pow, sq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [varLocalHeight, div_le_iff₀ (finrankStrictBound_2 K)]
    nlinarith [finrankStrictBound_2 K]
def aevalEqZero (K : Type) [Field K] (N m : ℕ) (μ : Fin (N + 1) → Fin (m + 1)) : ModelEmbZetaZetaData K N :=
  if ∑ i, (μ i : ℕ) = m then ∏ i, MvPolynomial.X i ^ (μ i : ℕ) else 0
omit [NumberField K] in
theorem isHomogeneousInProof_5 (μ) : (aevalEqZero K N m μ).IsHomogeneous m := by
  unfold aevalEqZero
  split_ifs with h
  · have := IsHomogeneous.prod (R := K) Finset.univ _ _ fun i _ => isHomogeneous_X_pow i (μ i : ℕ)
    rwa [h] at this
  · exact isHomogeneous_zero _ _ _
omit [NumberField K] in
theorem sumEqG_2 {G : ModelEmbZetaZetaData K N} (h : G.IsHomogeneous m) : ∃ c : _ → K, ∑ μ, c μ • aevalEqZero K N m μ = G := by
  rw [← Submodule.mem_span_range_iff_exists_fun, G.as_sum]
  refine Submodule.sum_mem _ fun ν z => ?_
  have d : ν.degree = m := by_contra fun w => mem_support_iff.1 z (h.coeff_eq_zero w)
  rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (d ▸ ν.le_degree i)⟩,
    if_pos (ν.degree_eq_sum.symm.trans d)⟩)
theorem evalLeMul (x : MvPolynomialCarrier K N) (h : x ≠ 0) : varLocalHeight (fun μ => eval x (aevalEqZero K N m μ)) ≤ m * ht x := by
  have := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => Fin (N + 1)) (x := fun _ => x) fun _ => h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [ht, ← mul_div_assoc, ← this]
  refine elimExactsLe fun μ => ?_
  unfold aevalEqZero
  split_ifs with c
  · let j : Fin m ≃ Σ i, Fin (μ i) := Fintype.equivOfCardEq (by simp [c])
    refine .inr ⟨fun a => (j a).1, .inl ?_⟩
    rw [j.prod_comp fun p => x p.1, Fintype.prod_sigma]
    simp
  · exact .inl (map_zero _)
def fderivEqZero (y : MvPolynomialCarrier K N) (b : κ → K) (i j : Fin (N + 1)) (q : Fin (N + 1) × κ) : K :=
  ((if q.1 = j then y i else 0) - if q.1 = i then y j else 0) * b q.2
omit [NumberField K] in
theorem sumIdentity_90 (y : MvPolynomialCarrier K N) (b : κ → K) (i j c) :
    fderivEqZero y b i j ⬝ᵥ c = y i * ∑ a, c (j, a) * b a - y j * ∑ a, c (i, a) * b a := by
  simp only [fderivEqZero, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, mul_comm (b _)]
theorem addBound_417 (y : MvPolynomialCarrier K N) (b : κ → K) (i j) : varLocalHeight (fderivEqZero y b i j) ≤ ht y + varLocalHeight b :=
  (mulLeAdd_4 (fun l => (if l = j then y i else 0) - if l = i then y j else 0) b).trans (add_le_add_left (elimExactsLe fun l => by
    split_ifs with a b b
    exacts [.inl (by rw [← a, ← b, sub_self]), .inr ⟨_, .inl (sub_zero _)⟩, .inr ⟨_, .inr (zero_sub _)⟩,
      .inl (sub_self _)]) _)
theorem rel (t : EncPrimrecCondition K N m) (B : κ → ModelEmbZetaZetaData K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPositionImpl (2 * m) X) {J : ℝ} (J0Impl : 0 ≤ J)
    (h : ∀ x ∈ X, ht (t.arithmeticActionImpl x) + varLocalHeight (fun a => eval x (B a)) ≤ J) : ∃ (c : Fin (N + 1) × κ → K) (r : K), r ≠ 0 ∧
      (∀ i, ∑ a, c (i, a) • B a = C r * t.F i) ∧
      varLocalHeight c ≤ ((N + 1) * Fintype.card κ) * J + ((N + 1) * Fintype.card κ) ^ 2 := by
  classical
  let φ : (Fin (N + 1) × κ → K) →ₗ[K] Fin (N + 1) → ModelEmbZetaZetaData K N :=
    .pi fun i => Fintype.linearCombination K B ∘ₗ LinearMap.funLeft K K (Prod.mk i)
  have hφ : ∀ c i, φ c i = ∑ a, c (i, a) • B a := fun c i => Fintype.linearCombination_apply _ _ _
  let R := fun p : X × Fin (N + 1) × Fin (N + 1) => fderivEqZero (t.arithmeticActionImpl p.1) (fun a => eval p.1.1 (B a)) p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = t.arithmeticActionImpl p.1 p.2.1 * eval p.1.1 (φ c p.2.2) - t.arithmeticActionImpl p.1 p.2.2 * eval p.1.1 (φ c p.2.1) :=
    fun p c => by simp only [R, sumIdentity_90, hφ, map_sum, smul_eval]
  choose c hc using s
  have e : φ (fun q => c q.1 q.2) = t.F := funext fun i => (hφ _ i).trans (hc i)
  obtain ⟨v, v1, v2, v3⟩ := small R J0Impl (fun p => (addBound_417 _ _ _ _).trans (h _ p.1.2)) φ
    ⟨_, fun z => t.arithmeticActionNeZero one_ne_zero (funext fun i => by rw [EncPrimrecCondition.arithmeticActionImpl, ← e, z]; exact map_zero _), fun p => by
      rw [hR, e]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨r, hr⟩ := t.mulIdentity_528 (G := φ v) (fun i => hφ v i ▸ IsHomogeneous.sum _ _ _ fun a _ =>
    (homogeneousSubmodule _ K m).smul_mem _ (hB a)) g fun x y i j =>
      sub_eq_zero.1 ((hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  exact ⟨v, r, fun z => v1 (funext fun i => by simp [hr, z]), fun i => (hφ v i).symm.trans (hr i), by simpa using v3⟩
theorem arithmeticActionLeEval [Nonempty κ] (t : EncPrimrecCondition K N m) (B : κ → ModelEmbZetaZetaData K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPositionImpl (2 * m) X) {J n : ℝ} (J0Impl : 0 ≤ J)
    (hn : (N + 1) * Fintype.card κ ≤ n) (h : ∀ x ∈ X, ht (t.arithmeticActionImpl x) + varLocalHeight (fun a => eval x (B a)) ≤ J) (z : MvPolynomialCarrier K N) :
    ht (t.arithmeticActionImpl z) ≤ varLocalHeight (fun a => eval z (B a)) + (n * J + 2 * n ^ 2) := by
  obtain ⟨c, r, tendstoGtAtTop, a, b⟩ := rel t B hB s g J0Impl h
  have := sumLeCard_27 c fun a => eval z (B a)
  rw [show (fun j => ∑ i, c (j, i) * eval z (B i)) = r • t.arithmeticActionImpl z from funext fun j => by
    simpa [smul_eval, EncPrimrecCondition.arithmeticActionImpl] using congrArg (eval z) (a j), logHeightSmulEqLogHeightLogHeightEq _ tendstoGtAtTop] at this
  have k1Impl : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have k2Impl : (Fintype.card κ : ℝ) ≤ (N + 1) * Fintype.card κ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  generalize ((N : ℝ) + 1) * Fintype.card κ = w at *
  rw [logIdentity_2]
  nlinarith
def coeffEqSupport (N e : ℕ) : ℕ := 4 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2
theorem SubmoduleCondition.arithmeticActionImpl {f : EncPrimrecCondition K N e} (h : f.IdealMvPolynomialBaseDenData X Y) (b : SubmoduleCondition V Y) : ∀ x ∈ X, ht (f.arithmeticActionImpl x) ≤ V := fun x y =>
  let ⟨_, c0, z⟩ := h x y
  (logHeightSmulEqLogHeightLogHeightEq _ c0).symm.trans_le (b _ z).2
theorem powLeAdd_2 {J : ℝ} (U0Impl : 0 ≤ U) (h : J ≤ 2 * (e + 1) * U) :
    ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) * J + 2 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2 ≤ coeffEqSupport N e * (U + 1) := by
  have a : (1 : ℝ) ≤ e + 1 := le_add_of_nonneg_left (by positivity)
  have b : (e : ℝ) + 1 ≤ (N + 1) ^ 2 * (e + 1) ^ (N + 1) := (le_self_pow₀ a N.succ_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)))
  rw [coeffEqSupport]
  push_cast
  generalize ((N : ℝ) + 1) ^ 2 * (e + 1) ^ (N + 1) = n at *
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b zero_le_two) U0Impl))
    (zero_le_one.trans (a.trans b)), mul_nonneg (sq_nonneg n) U0Impl]
theorem SubmoduleCondition.valueNonneg_3 (g : GeneralPositionImpl k X) (a : SubmoduleCondition U X) : 0 ≤ U :=
  let ⟨x, y, _⟩ := g.ex (oneNeZeroIsHomogeneousOne fun _ _ => trivial)
  (valueNonneg_7 x).trans (a x y).2
theorem arithmeticActionLeAdd {f : EncPrimrecCondition K N e} (h : f.IdealMvPolynomialBaseDenData X Y) (g : GeneralPositionImpl (2 * e) X) (a : SubmoduleCondition U X) (b : SubmoduleCondition U Y) {z : MvPolynomialCarrier K N}
    (z0 : z ≠ 0) : ht (f.arithmeticActionImpl z) ≤ e * ht z + coeffEqSupport N e * (U + 1) := by
  have U0Impl := a.valueNonneg_3 g
  have inlInr_2 := N.cast_nonneg (α := ℝ)
  have e0 := e.cast_nonneg (α := ℝ)
  refine (arithmeticActionLeEval f (aevalEqZero K N e) isHomogeneousInProof_5 (fun i => sumEqG_2 (f.hom i)) g (J := U + e * U) (by positivity) ?_ (fun x y =>
    add_le_add (b.arithmeticActionImpl h x y) ((evalLeMul x (a x y).1).trans (mul_le_mul_of_nonneg_left (a x y).2 e0))) z).trans
    (add_le_add (evalLeMul z z0) (powLeAdd_2 U0Impl (by nlinarith [mul_nonneg e0 U0Impl])))
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  nlinarith
theorem mulLeArithmeticAction {f : EncPrimrecCondition K N e} (matrixInProof_125 : ∀ i, MvPolynomial.X i ^ (m + e) ∈ Ideal.span (Set.range f.F)) (h : f.IdealMvPolynomialBaseDenData X Y)
    (g : GeneralPositionImpl (2 * (m + e)) X) (a : SubmoduleCondition U X) (b : SubmoduleCondition U Y) {z : MvPolynomialCarrier K N} (z0 : z ≠ 0) :
    e * ht z ≤ ht (f.arithmeticActionImpl z) + coeffEqSupport N (m + e) * (U + 1) := by
  have U0Impl := a.valueNonneg_3 g
  have e0 := e.cast_nonneg (α := ℝ)
  have k : ∀ x : MvPolynomialCarrier K N, x ≠ 0 → varLocalHeight (fun p : _ × Fin (N + 1) => eval x (aevalEqZero K N m p.1 * f.F p.2)) ≤
      m * ht x + ht (f.arithmeticActionImpl x) := fun x y => by
    simp only [map_mul]
    exact (mulLeAdd_4 (fun μ => eval x (aevalEqZero K N m μ)) (f.arithmeticActionImpl x)).trans (add_le_add_left (evalLeMul x y) _)
  have := arithmeticActionLeEval (EncPrimrecCondition.finrankEqSubmodule K N (m + e)) _ (fun p : _ × Fin (N + 1) => (isHomogeneousInProof_5 p.1).mul (f.hom p.2)) (fun i => by
      obtain ⟨q, q1Impl, q2Impl⟩ := mvPolynomialEqG_4 f.hom (isHomogeneous_X_pow i _) (matrixInProof_125 i)
      choose c hc using fun j => sumEqG_2 (q1Impl j)
      refine ⟨fun p => c p.2 p.1, Eq.trans ?_ q2Impl⟩
      simp only [Fintype.sum_prod_type_right, ← hc, Finset.sum_mul, smul_mul_assoc])
    g (J := (m + e : ℕ) * U + (m * U + U)) (by positivity) ?_ (fun x y => add_le_add (by
      rw [EncPrimrecCondition.arithmeticActionEqPow_3, logIdentity_2, powEqMul_9]
      exact mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) ((k x (a x y).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) (b.arithmeticActionImpl h x y)))) z |>.trans
    (add_le_add (k z z0) (powLeAdd_2 (N := N) (e := m + e) U0Impl (by push_cast; nlinarith [mul_nonneg e0 U0Impl])))
  · rw [EncPrimrecCondition.arithmeticActionEqPow_3, logIdentity_2, powEqMul_9, ← logIdentity_2, Nat.cast_add] at this
    linarith
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm (_ ^ _) ((N : ℝ) + 1), ← mul_assoc, ← sq]
    gcongr
    linarith
theorem SubmoduleCondition.map (a : SubmoduleCondition U X) (s : K →+* L) : SubmoduleCondition U ((s ∘ ·) '' X) := by
  rintro _ ⟨x, y, rfl⟩
  exact ⟨fun z => (a x y).1 (funext fun i => (map_eq_zero s).1 (congrFun z i)), (divEqDivIffNeEq s x).trans_le (a x y).2⟩
theorem powBoundInProof_757 {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (a : SubmoduleCondition U X) (z : MvPolynomialCarrier K N) :
    ht (u.1 *ᵥ z) ≤ ht z + 2 * (N + 1) ^ 4 * (U + 1) := by
  let S := {x ∈ X | ht (u.1 *ᵥ x) ≤ 0}
  have one : varLocalHeight ((0 : Unit → K) ^ 0) ≤ 0 := by rw [powEqMul_9, Nat.cast_zero, zero_mul]
  have fr : Frame ((u.1 *ᵥ ·) '' S) := ⟨h.1.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((elimExactsLe fun _ => .inr ⟨(), .inl (by simp)⟩).trans one)⟩, y.2⟩,
    fun i => (h.2 i).imp fun c w => ⟨w.1, w.2.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((elimExactsLe fun b => by by_cases n : b = i <;> simp [n]).trans ((logHeightSmulEqLogHeightLogHeightEq _ w.1).trans_le one))⟩, y.2⟩⟩⟩
  have U0Impl : 0 ≤ U := h.1.elim fun x y => (valueNonneg_7 x).trans (a x y.1).2
  let R := fun p : S × Fin (N + 1) × Fin (N + 1) => fderivEqZero (u.1 *ᵥ p.1.1) p.1.1 p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = (u.1 *ᵥ p.1.1) p.2.1 * (of (Function.curry c) *ᵥ p.1.1) p.2.2 -
      (u.1 *ᵥ p.1.1) p.2.2 * (of (Function.curry c) *ᵥ p.1.1) p.2.1 := fun p c => sumIdentity_90 _ _ _ _ _
  obtain ⟨v, v1, v2, v3⟩ := small R U0Impl (fun p => (addBound_417 _ _ _ _).trans
    ((add_le_add p.1.2.2 (a _ p.1.2.1).2).trans_eq (zero_add _))) LinearMap.id
    ⟨fun q => u.1 q.1 q.2, fun w => u.ne_zero (Matrix.ext fun i j => congrFun w (i, j)), fun p => by
      rw [hR]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨t, ht'⟩ := fr.matrixInProof_189 (RingHom.id K) (RingHom.id K) (A := of (Function.curry v) * u⁻¹.1) (by
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (EncPrimrecCondition.arithmeticActionIdentity_33 u x ▸ (EncPrimrecCondition.natDegreeNeEval u).arithmeticActionNeZero (a x y.1).1)
    replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
    refine ⟨(of (Function.curry v) *ᵥ x) i / (u.1 *ᵥ x) i, funext fun j => ?_⟩
    change (_ *ᵥ u.1 *ᵥ x) j = _ * (u.1 *ᵥ x) j
    rw [mulVec_mulVec, Units.inv_mul_cancel_right, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination (hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, one_mul] at ht'
  have := sumLeCard_27 v z
  rw [show (fun j => ∑ i, v (j, i) * z i) = t • u.1 *ᵥ z from (congrArg (· *ᵥ z) ht').trans (smul_mulVec _ _ _),
    logHeightSmulEqLogHeightLogHeightEq _ fun w => v1 (funext fun q => by simpa [w] using congrFun₂ ht' q.1 q.2)] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at v3 this
  push_cast at v3 this
  have n1 : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left N.cast_nonneg
  have n2Impl := le_self_pow₀ n1 four_ne_zero
  have toNNRealSubmodule := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ n1 (by norm_num : 2 ≤ 4)) U0Impl
  rw [logIdentity_2, logIdentity_2]
  nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans n1) 4) U0Impl]

end ProjectiveDynamics
