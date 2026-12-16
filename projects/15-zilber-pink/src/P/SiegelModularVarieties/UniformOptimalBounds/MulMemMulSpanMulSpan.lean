import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U.subalgebraInProof_2
open Submodule Module Finset

variable {K : Type} [Field K] [Algebra K ℂ]

def EvalBallCondition (K : Type) [Field K] [Algebra K ℂ] (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(span K (insert 1 S) ^ n) ∧ finrank K ↥(span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

theorem mulBoundInProof_440 (A : Submodule K ℂ) {B C : Submodule K ℂ} (h : B ≤ C) : A * B ≤ A * C :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_mul ha (h hb)

theorem isHomogeneousEqMatrix {U B Y : Submodule K ℂ} (h : U * Y ≤ B * Y) (n : ℕ) : U ^ n * Y ≤ B ^ n * Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
    refine (mulBoundInProof_440 _ h).trans ?_
    rw [mul_left_comm]
    exact mulBoundInProof_440 _ ih

theorem prodMemDep_2 {ι : Type} (A : Submodule K ℂ) (s : Finset ι) {f : ι → ℂ} {d : ι → ℕ} (h : ∀ i ∈ s, f i ∈ A ^ d i) :
    ∏ i ∈ s, f i ∈ A ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, pow_zero]; exact Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, pow_add]
    exact mul_mem_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem logHeightBound {U W : Submodule K ℂ} {b : ℂ} (b0Impl : b ≠ 0) (h : ∀ x ∈ U, b * x ∈ W) (hW : Module.Finite K W) {n : ℕ}
    (hn : finrank K W ≤ n) : Module.Finite K U ∧ finrank K U ≤ n := by
  have inj : Function.Injective ((LinearMap.mulLeft K b).restrict (p := U) (q := W) h) := fun x y e =>
    Subtype.ext (mul_left_cancel₀ b0Impl (congrArg Subtype.val e))
  exact ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans hn⟩

theorem one_mem' (S : Set ℂ) : (1 : ℂ) ∈ span K (insert 1 S) := subset_span (Set.mem_insert _ _)

theorem spanBound_2 (S : Set ℂ) {a b : ℕ} (h : a ≤ b) : span K (insert 1 S) ^ a ≤ span K (insert 1 S) ^ b :=
  pow_le_pow_right' (Submodule.one_le.2 (one_mem' S)) h

theorem spanBound_6 {S S' : Set ℂ} (h : S' ⊆ S) (n : ℕ) : span K (insert 1 S') ^ n ≤ span K (insert 1 S) ^ n :=
  pow_le_pow_left' (span_mono (Set.insert_subset_insert h)) n

theorem spanLeCard_2 {S : Set ℂ} {c r : ℕ} (h : EvalBallCondition K S c r) {ι : Type} [Fintype ι] (y : ι → ℂ) (e n : ℕ) :
    Module.Finite K ↥(span K (insert 1 S) ^ ((e + 1) * n) * span K (Set.range y)) ∧
      finrank K ↥(span K (insert 1 S) ^ ((e + 1) * n) * span K (Set.range y)) ≤
        c * Fintype.card ι * (e + 1) ^ r * (n + 1) ^ r := by
  obtain ⟨h1, h2⟩ := h ((e + 1) * n)
  generalize span K (insert 1 S) ^ ((e + 1) * n) = A at h1 h2 ⊢
  let φ : (ι → A) →ₗ[K] ℂ := ∑ i, LinearMap.mulRight K (y i) ∘ₗ A.subtype ∘ₗ LinearMap.proj i
  have le : A * span K (Set.range y) ≤ LinearMap.range φ := Submodule.mul_le.2 fun a ha b hb => by
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hb
    exact ⟨fun i => t i • ⟨a, ha⟩, by simp [φ, LinearMap.sum_apply, Finset.mul_sum]⟩
  refine logHeightBound one_ne_zero (fun x hx => by rw [one_mul]; exact le hx) inferInstance
    ((LinearMap.finrank_range_le φ).trans ?_)
  rw [Module.finrank_pi_fintype, sum_const, smul_eq_mul, card_univ, mul_assoc (c * _), ← mul_pow, mul_comm c, mul_assoc]
  exact Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)))

def optionEquivLeftEqZero (T : Finset ℂ) (a : T → ℕ) : ℂ := ∏ y : T, (y : ℂ) ^ a y

open Classical in
theorem singleEqPow (T : Finset ℂ) (a : T → ℕ) (y : T) (k : ℕ) : optionEquivLeftEqZero T (Pi.single y k + a) = (y : ℂ) ^ k * optionEquivLeftEqZero T a := by
  simp only [optionEquivLeftEqZero, Pi.add_apply, pow_add, prod_mul_distrib]
  rw [prod_eq_single y (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]

open Classical in
theorem spanIdentity_57 (T : Finset ℂ) (a : T → ℕ) (y : T) (k : ℕ) : ∑ z, (Pi.single y k + a : T → ℕ) z = k + ∑ z, a z := by
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true]

theorem spanBound_24 (T : Finset ℂ) (n : ℕ) :
    span K (insert 1 (T : Set ℂ)) ^ n ≤ span K {x | ∃ a, ∑ y, a y ≤ n ∧ x = optionEquivLeftEqZero T a} := by
  classical
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.2 (subset_span ⟨0, by simp, by simp [optionEquivLeftEqZero]⟩)
  | succ n ih =>
    rw [pow_succ']
    refine (mulBoundInProof_440 _ ih).trans ?_
    rw [span_mul_span]
    refine span_mono ?_
    rintro _ ⟨y, rfl | hy, _, ⟨a, ha, rfl⟩, rfl⟩
    · exact ⟨a, by omega, one_mul _⟩
    · exact ⟨Pi.single ⟨y, hy⟩ 1 + a, by rw [spanIdentity_57]; omega, by rw [singleEqPow, pow_one]⟩

theorem aevalMemDegree (T : Finset ℂ) {k : ℕ} {a : T → ℕ} (h : ∀ y, a y < k) :
    optionEquivLeftEqZero T a ∈ span K (Set.range fun a : T → Fin k => optionEquivLeftEqZero T fun y => a y) := subset_span ⟨fun y => ⟨a y, h y⟩, rfl⟩

theorem vEqAlgebraicIndependent (T : Finset ℂ) {r : ℕ} (h : T.card ≤ r) : EvalBallCondition K T 1 r := fun n => by
  classical
  refine logHeightBound one_ne_zero (W := span K (Set.range fun a : T → Fin (n + 1) => optionEquivLeftEqZero T fun y => a y)) (fun x hx => ?_)
    (Module.Finite.iff_fg.2 (fg_span (Set.finite_range _))) ((finrank_range_le_card _).trans ?_)
  · rw [one_mul]
    refine span_le.2 ?_ (spanBound_24 T n hx)
    rintro _ ⟨a, ha, rfl⟩
    exact aevalMemDegree T fun y => Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans ha)
  · simpa using Nat.pow_le_pow_right (Nat.succ_pos n) h

theorem intermediateFieldGt {S S' : Set ℂ} {c r : ℕ} (h : EvalBallCondition K S c r) (hS : S' ⊆ S) : EvalBallCondition K S' c r := fun n =>
  logHeightBound one_ne_zero (fun x hx => by rw [one_mul]; exact spanBound_6 hS n hx) (h n).1 (h n).2

theorem detIdentity_6 {S : Set ℂ} {c r e : ℕ} (h : EvalBallCondition K S c r) {y : ℂ} {P : Polynomial ℂ} (P0 : P ≠ 0) (colIdentityMemValuationSubring : P.natDegree ≤ e)
    (BinaryPolynomialImpl : P.eval y = 0) (subIff : ∀ k, P.coeff k ∈ span K (insert 1 S) ^ e) : EvalBallCondition K (insert y S) (c * (e + 1) ^ (r + 1)) r := by
  intro n
  set A := span K (insert 1 S) with hA
  set Y := span K (Set.range fun i : Fin P.natDegree => y ^ (i : ℕ)) with hY
  have hy : ∀ i < P.natDegree, y ^ i ∈ Y := fun i hi => subset_span ⟨⟨i, hi⟩, rfl⟩
  have d0 : 0 < P.natDegree := Polynomial.natDegree_pos_of_eval₂_root P0 (RingHom.id ℂ) BinaryPolynomialImpl fun _ h => h
  have ModelSpecCondition : ∀ k, P.coeff k ∈ A ^ (e + 1) := fun k => spanBound_2 S (Nat.le_succ e) (subIff k)
  have l1 : span K {P.leadingCoeff} * span K (insert 1 (insert y S)) * Y ≤ A ^ (e + 1) * Y := by
    rw [span_mul_span, hY, span_mul_span, span_le, ← hY]
    rintro _ ⟨_, ⟨_, rfl, z, hz, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    rw [Set.insert_comm] at hz
    rcases hz with rfl | hz
    · show _ * z * z ^ (i : ℕ) ∈ _
      rw [mul_assoc, ← pow_succ']
      rcases (Nat.succ_le_of_lt i.2).lt_or_eq with hi | hi
      · exact mul_mem_mul (ModelSpecCondition _) (hy _ hi)
      · rw [Polynomial.eval_eq_sum_range, sum_range_succ, add_eq_zero_iff_neg_eq] at BinaryPolynomialImpl
        rw [show (i : ℕ) + 1 = P.natDegree from hi, Polynomial.leadingCoeff, ← BinaryPolynomialImpl]
        exact neg_mem (sum_mem fun k hk => mul_mem_mul (ModelSpecCondition _) (hy _ (Finset.mem_range.1 hk)))
    · exact mul_mem_mul (by rw [pow_succ]; exact mul_mem_mul (subIff _) (subset_span hz)) (hy _ i.2)
  have l2Impl := isHomogeneousEqMatrix l1 n
  rw [← pow_mul] at l2Impl
  obtain ⟨f1, f2⟩ := spanLeCard_2 h (fun i : Fin P.natDegree => y ^ (i : ℕ)) e n
  refine logHeightBound (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.2 P0)) (fun x hx => l2Impl ?_) f1 (f2.trans ?_)
  · rw [← mul_one (_ * x), mul_pow]
    exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) n) hx) (pow_zero y ▸ hy 0 d0)
  · rw [Fintype.card_fin, pow_succ', ← mul_assoc]
    gcongr
    omega

theorem vanishingIdealIff {S : Set ℂ} {c r e : ℕ} (h : EvalBallCondition K S c r) (T : Finset ℂ) (hT : ∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧
    P.natDegree ≤ e ∧ P.eval y = 0 ∧ ∀ k, P.coeff k ∈ span K (insert 1 S) ^ e) :
    EvalBallCondition K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert y T hy ih =>
    obtain ⟨P, P0, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff⟩ := hT y (mem_insert_self _ _)
    rw [coe_insert, Set.union_insert, card_insert_of_notMem hy, pow_succ _ T.card, ← mul_assoc]
    exact detIdentity_6 (ih fun z hz => hT z (mem_insert_of_mem hz)) P0 colIdentityMemValuationSubring BinaryPolynomialImpl fun k => spanBound_6 Set.subset_union_left e (subIff k)

theorem cardInProof_30 {S : Set ℂ} {c r e : ℕ} (h : EvalBallCondition K S c r) (T : Finset ℂ)
    (hT : ∀ y ∈ T, y ^ 4 ∈ span K (insert 1 S) ^ e * span K (T : Set ℂ)) :
    EvalBallCondition K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r := fun n => by
  classical
  set A := span K (insert 1 S) with hA
  set Y := span K (Set.range fun a : T → Fin 4 => optionEquivLeftEqZero T fun y => a y) with hY
  have low : ∀ k (a : T → ℕ), (∀ y, a y < 4) → optionEquivLeftEqZero T a ∈ A ^ k * Y := fun k a ha =>
    one_mul (optionEquivLeftEqZero T a) ▸ mul_mem_mul (one_pow (M := ℂ) k ▸ pow_mem_pow _ (one_mem' S) k) (aevalMemDegree T ha)
  have l1 : ∀ k (a : T → ℕ), ∑ y, a y ≤ k → optionEquivLeftEqZero T a ∈ A ^ (e * k) * Y := fun k => by
    induction k with
    | zero => exact fun a ha => low _ a fun y =>
        ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans ha).trans_lt (by norm_num)
    | succ k ih =>
      intro a ha
      by_cases h4 : ∀ y, a y < 4
      · exact low _ a h4
      push Not at h4
      obtain ⟨y, hy⟩ := h4
      obtain ⟨a', rfl⟩ : ∃ a' : T → ℕ, a = Pi.single y 4 + a' := ⟨a - Pi.single y 4, funext fun z => by
        by_cases hz : z = y
        · subst hz; simp; omega
        · simp [hz]⟩
      have l : span K (T : Set ℂ) * span K {optionEquivLeftEqZero T a'} ≤ A ^ (e * k) * Y := by
        rw [span_mul_span, span_le]
        rintro _ ⟨z, hz, _, rfl, rfl⟩
        have := ih (Pi.single ⟨z, hz⟩ 1 + a') (by rw [spanIdentity_57] at ha ⊢; omega)
        rwa [singleEqPow, pow_one] at this
      rw [singleEqPow, mul_add, mul_one, add_comm, pow_add, mul_assoc]
      refine mulBoundInProof_440 _ l ?_
      rw [← mul_assoc]
      exact mul_mem_mul (hT y y.2) (mem_span_singleton_self _)
  have l2Impl : span K (insert 1 (S ∪ T)) ≤ A * span K (insert 1 (T : Set ℂ)) := span_le.2 (by
    rintro z (rfl | hz | hz)
    · simpa only [one_mul, SetLike.mem_coe, hA] using mul_mem_mul (one_mem' (K := K) S) (one_mem' (K := K) T)
    · simpa only [mul_one, SetLike.mem_coe, hA] using mul_mem_mul (subset_span (R := K) (Set.mem_insert_of_mem 1 hz)) (one_mem' (K := K) T)
    · simpa only [one_mul, SetLike.mem_coe, hA] using mul_mem_mul (one_mem' (K := K) S) (subset_span (R := K) (Set.mem_insert_of_mem 1 hz)))
  obtain ⟨f1, f2⟩ := spanLeCard_2 h (fun a : T → Fin 4 => optionEquivLeftEqZero T fun y => a y) e n
  refine logHeightBound one_ne_zero (fun x hx => ?_) f1 (by simpa using f2)
  have expLeNorm : span K (insert 1 (T : Set ℂ)) ^ n ≤ A ^ (e * n) * Y := (spanBound_24 T n).trans (span_le.2 (by
    rintro _ ⟨a, ha, rfl⟩; exact l1 n a ha))
  rw [one_mul, add_mul, one_mul, add_comm, pow_add, mul_assoc]
  refine mulBoundInProof_440 _ expLeNorm ?_
  rw [← mul_pow]
  exact pow_le_pow_left' l2Impl n hx

theorem mvPolynomialDistinct_3 {S : Set ℂ} {c r e L : ℕ} (h : EvalBallCondition K S c r) (hL : L = c * ((r + 1) * e + 1) ^ r) {σ : Type} [Fintype σ]
    (y : σ → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) (ν : (Fin (r + 1) → Fin (L + 1)) → σ → ℕ)
    (inj : Function.Injective ν) (smImpl : ∀ a, ∑ i, ν a i ≤ (r + 1) * L) : ∃ g : _ → K,
      ∑ b, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ν b)) (g b) ≠ 0 ∧
      MvPolynomial.aeval y (∑ b, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ν b)) (g b)) = 0 := by
  classical
  obtain ⟨f1, f2⟩ := h ((r + 1) * e * L)
  have mem : ∀ a, ∏ i, y i ^ ν a i ∈ span K (insert 1 S) ^ ((r + 1) * e * L) := fun a => by
    have := prodMemDep_2 _ univ fun i _ => pow_mem_pow _ (hy i) (ν a i)
    rw [← pow_mul] at this
    exact spanBound_2 S ((Nat.mul_le_mul_left e (smImpl a)).trans (le_of_eq (by ring))) this
  have dep : ¬LinearIndependent K fun a => (⟨_, mem a⟩ : ↥(span K (insert 1 S) ^ ((r + 1) * e * L))) := fun li => by
    have h1 := li.fintype_card_le_finrank.trans f2
    have h2 : c * ((r + 1) * e * L + 1) ^ r ≤ c * ((r + 1) * e + 1) ^ r * (L + 1) ^ r := by
      rw [mul_assoc c, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((r + 1) * e)]) _)
    rw [← hL] at h2
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ] at h1
    rw [pow_succ'] at h1
    exact absurd (Nat.le_of_mul_le_mul_right (h1.trans h2) (by positivity)) (by omega)
  obtain ⟨g, g1, a, g2⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨g, fun h0 => g2 ?_, ?_⟩
  · have := congrArg (fun P : MvPolynomial σ K => P.coeff (Finsupp.equivFunOnFinite.symm (ν a))) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
    rw [sum_eq_single a (fun b _ hb => if_neg fun e => hb (inj (Finsupp.equivFunOnFinite.symm.injective e))) (by simp),
      if_pos rfl] at this
    simpa using this
  · have := congrArg Subtype.val g1
    rw [Submodule.coe_sum] at this
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun b _ => ?_) this
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Algebra.smul_def]
    rfl

theorem boxLePow {r L : ℕ} (a : Fin (r + 1) → Fin (L + 1)) : ∑ i, (a i : ℕ) ≤ (r + 1) * L :=
  (sum_le_card_nsmul _ _ L fun i _ => Nat.lt_succ_iff.1 (a i).2).trans (by simp)

theorem rel {S : Set ℂ} {c r e : ℕ} (h : EvalBallCondition K S c r) (y : Fin (r + 1) → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) :
    ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧ P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧
      MvPolynomial.aeval y P = 0 := by
  obtain ⟨g, g1, g2⟩ := mvPolynomialDistinct_3 h rfl y hy (fun a i => a i) (fun a b e => funext fun i => Fin.ext (congrFun e i)) boxLePow
  refine ⟨_, g1, MvPolynomial.totalDegree_finsetSum_le fun b _ =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans (le_of_eq ?_) (boxLePow b)), g2⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]; rfl

theorem pNeIsHomogeneous_2 {S : Set ℂ} {c r e : ℕ} (h : EvalBallCondition K S c r) (y : Fin (r + 2) → ℂ) (hy : ∀ i, y i ∈ span K (insert 1 S) ^ e) :
    ∃ P : MvPolynomial (Fin (r + 2)) K, P ≠ 0 ∧ P.IsHomogeneous ((r + 1) * (c * ((r + 1) * e + 1) ^ r)) ∧
      MvPolynomial.aeval y P = 0 := by
  obtain ⟨L, hL⟩ : ∃ L, L = c * ((r + 1) * e + 1) ^ r := ⟨_, rfl⟩
  let ν : (Fin (r + 1) → Fin (L + 1)) → Fin (r + 2) → ℕ := fun a => Fin.cons ((r + 1) * L - ∑ i, (a i : ℕ)) fun i => a i
  have smImpl : ∀ a, ∑ i, ν a i = (r + 1) * L := fun a => by
    rw [Fin.sum_univ_succ]; exact Nat.sub_add_cancel (boxLePow a)
  obtain ⟨g, g1, g2⟩ := mvPolynomialDistinct_3 h hL y hy ν (fun a b e => funext fun i => Fin.ext (congrFun e i.succ)) fun a => (smImpl a).le
  refine ⟨_, g1, hL ▸ MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => MvPolynomial.isHomogeneous_monomial _ ?_, g2⟩
  rw [Finsupp.degree_eq_sum]; exact smImpl b

theorem grImpl : U.subalgebraInProof_2 := fun K _ _ _ _ => ⟨fun T h => vEqAlgebraicIndependent (K := K) T h, fun h => ⟨fun _ hS => intermediateFieldGt (K := K) h hS,
  fun T hT => vanishingIdealIff (K := K) h T hT, fun T hT => cardInProof_30 (K := K) h T hT, fun y hy => rel (K := K) h y hy⟩⟩

end SiegelOptimalBounds.U.subalgebraInProof_2
