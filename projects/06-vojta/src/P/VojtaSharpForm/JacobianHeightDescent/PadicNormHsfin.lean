module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticDepthCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
namespace ArithmeticDepthCondition_2
open Matrix Height Real Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Fintype (card)

theorem mulIdentity_181 (hP : NumberFieldPlaceCondition) (w : Option Nat.Primes) (r s : ℚ) :
    elimPadicNorm w (r * s) = elimPadicNorm w r * elimPadicNorm w s := by
  simp only [← hP.1]
  exact map_mul _ _ _

theorem valueNonneg_92 (hP : NumberFieldPlaceCondition) (w : Option Nat.Primes) (r : ℚ) : 0 ≤ elimPadicNorm w r := by
  rw [← hP.1]
  exact (surjectiveIffValuation w).nonneg r

theorem valuePos_44 (hP : NumberFieldPlaceCondition) (w : Option Nat.Primes) {r : ℚ} (hr : r ≠ 0) : 0 < elimPadicNorm w r := by
  rw [← hP.1]
  exact (surjectiveIffValuation w).pos hr

theorem mapNegEqMapEq (hP : NumberFieldPlaceCondition) (w : Option Nat.Primes) (r : ℚ) : elimPadicNorm w (-r) = elimPadicNorm w r := by
  rw [← hP.1, ← hP.1, map_neg_eq_map]

theorem valueEqZero_364 (hP : NumberFieldPlaceCondition) (w : Option Nat.Primes) : elimPadicNorm w 0 = 0 := by
  rw [← hP.1]
  exact map_zero _

theorem leCiSupFiniteRangeLe_5 {ι : Type} [Fintype ι] (w : Option Nat.Primes) (x : ι → ℚ) (a : ι) :
    elimPadicNorm w (x a) ≤ ⨆ b, elimPadicNorm w (x b) :=
  le_ciSup (f := fun b => elimPadicNorm w (x b)) (Set.finite_range fun b => elimPadicNorm w (x b)).bddAbove a

theorem mulIdentity_1225 (hP : NumberFieldPlaceCondition) {ι : Type} [Fintype ι] (w : Option Nat.Primes) (c : ℚ) (x : ι → ℚ) :
    ⨆ a, elimPadicNorm w (c * x a) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
  simp_rw [mulIdentity_181 hP]
  exact (Real.mul_iSup_of_nonneg (valueNonneg_92 hP w c) _).symm

theorem valuePos_263 (hP : NumberFieldPlaceCondition) {ι : Type} [Fintype ι] (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) :
    0 < ⨆ a, elimPadicNorm w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (valuePos_44 hP w ha).trans_le (leCiSupFiniteRangeLe_5 w x a)

theorem univEqOne_11 {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with denInProof_12
  have hD : (D : ℚ) ≠ 0 := by
    rw [denInProof_12]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have hDivNeZeroDistinct : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

theorem oneIdentity_249 {ι : Type} [Fintype ι] [Nonempty ι] (q : Nat.Primes) {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ⨆ a, elimPadicNorm (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, elimPadicNorm (some q) (y a : ℚ) ≤ 1 := fun a => by
    show ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle) ((le_of_eq ?_).trans (leCiSupFiniteRangeLe_5 (some q) (fun b => (y b : ℚ)) a))
  show (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

theorem primesEqLog_3 {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, elimPadicNorm w (y a : ℚ)) = log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    show |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [oneIdentity_249 q hy, log_one]

theorem supportGtLog_5 (hP : NumberFieldPlaceCondition) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => log (⨆ a, elimPadicNorm w (x a))).Finite := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyImpl, hy⟩ := univEqOne_11 hx
  have hfin := (hP.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, elimPadicNorm (some q) (c * x a) = 1 := by
    rw [← oneIdentity_249 q hy]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, hcyImpl]
    rfl
  rw [mulIdentity_1225 hP] at h1
  have hpos := valuePos_44 hP (some q) hc
  have hc1 : elimPadicNorm (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (elimPadicNorm (some q) c) 1 with h | h | h
    · exact absurd this (log_neg hpos h).ne
    · exact h
    · exact absurd this (log_pos h).ne'
  rw [hc1, one_mul] at h1
  show log (⨆ a, elimPadicNorm (some q) (x a)) = 0
  rw [h1, log_one]

theorem primesEqLogHeight (hP : NumberFieldPlaceCondition) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, elimPadicNorm w (x a)) = logHeight x := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyImpl, hy⟩ := univEqOne_11 hx
  obtain ⟨hfin, hsum, -⟩ := hP.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [hcyImpl]; rfl
  have hptImpl : ∀ w : Option Nat.Primes,
      log (⨆ a, elimPadicNorm w (x a)) = log (⨆ a, elimPadicNorm w (y a : ℚ)) - log (elimPadicNorm w c) := by
    intro w
    have : ⨆ a, elimPadicNorm w (y a : ℚ) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
      rw [← mulIdentity_1225 hP]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, log_mul (valuePos_44 hP w hc).ne' (valuePos_263 hP w hx).ne']
    ring
  have hyneImpl : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [hptImpl]
  rw [finsum_sub_distrib (supportGtLog_5 hP hyneImpl) hfin, hsum, sub_zero, primesEqLog_3 hy,
    ← logHeight_smul_eq_logHeight x hc, hcyImpl, Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

theorem detLeFactorial {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) {s : ℝ}
    (hs : ∀ (f : Equiv.Perm n → ℚ) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ s * M)
    (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ s * ∏ j, m j := by
  rw [Matrix.det_apply]
  refine hs _ _ (Finset.prod_nonneg fun j _ => hm j) fun σ => ?_
  have : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
  rw [this]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hA _ _

theorem detLeCard_16 {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) (A : Matrix n n ℚ)
    (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ (card n).factorial * ∏ j, m j := by
  refine detLeFactorial v (fun f M _ hf => ?_) A m hm hA
  calc v (∑ σ, f σ) ≤ ∑ σ, v (f σ) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _σ : Equiv.Perm n, M := Finset.sum_le_sum fun σ _ => hf σ
    _ = (card n).factorial * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem detLeProd_6 {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ)
    (hvImpl : IsNonarchimedean v) (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ ∏ j, m j := by
  have := detLeFactorial v (s := 1) (fun f M hM hf => by
    rw [one_mul]
    exact Finset.sum_induction f (fun y => v y ≤ M) (fun a b ha hb => (hvImpl a b).trans (max_le ha hb))
      (by simpa using hM) fun σ _ => hf σ) A m hm hA
  rwa [one_mul] at this

theorem padicNormLeOne (q : Nat.Primes) {r : ℚ} (h : 0 ≤ padicValRat q r) : padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast q.2.one_lt.le) (by omega)

theorem padicNormLeQ_3 (q : Nat.Primes) {c : ℚ} (h : 0 ≤ padicValRat q (q * c)) :
    padicNorm q c ≤ q := by
  have := Fact.mk q.2
  have h1 := padicNormLeOne q h
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at h1
  have hq : (0 : ℚ) < q := by exact_mod_cast q.2.pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at h1

theorem logBound_490 (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : elimPadicNorm (some q) r ≠ 1) :
    log (q : ℕ) ≤ |log (elimPadicNorm (some q) r)| := by
  have hvImpl : padicValRat q r ≠ 0 := by
    intro h0
    apply h1
    show ((padicNorm q r : ℚ) : ℝ) = 1
    rw [padicNorm.eq_zpow_of_nonzero hr, h0]
    simp
  have habs : elimPadicNorm (some q) r = ((q : ℕ) : ℝ) ^ (-padicValRat q r) := by
    show ((padicNorm q r : ℚ) : ℝ) = _
    rw [padicNorm.eq_zpow_of_nonzero hr]
    push_cast
    rfl
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hlq : 0 ≤ log (q : ℕ) := log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [habs, Real.log_zpow, abs_mul, abs_of_nonneg hlq]
  have : (1 : ℝ) ≤ |((-padicValRat q r : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (neg_ne_zero.mpr hvImpl)
  nlinarith

theorem padicNormIdentity_2 (q : Nat.Primes) (r : ℚ) : elimPadicNorm (some q) r = ((padicNorm q r : ℚ) : ℝ) := rfl

theorem padicValRatEqZero (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : elimPadicNorm (some q) r = 1) :
    padicValRat q r = 0 := by
  by_contra hvImpl
  have := logBound_490 q hr (fun h => ?_)
  · rw [h1, log_one, abs_zero] at this
    exact absurd this (not_le.mpr (log_pos (by exact_mod_cast q.2.one_lt)))
  · rw [padicNormIdentity_2, padicNorm.eq_zpow_of_nonzero hr] at h
    have hq : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
    push_cast at h
    exact hvImpl (neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').mp h))

def logInProof (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ) (w : Option Nat.Primes) : ℝ :=
  w.elim (log (card κ).factorial + Λ) (fun _ => 0) + ∑ l, |log (elimPadicNorm w (x l))|

theorem detLeElim (hP : NumberFieldPlaceCondition) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {x : ι → ℚ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hx : ∀ l, x l ≠ 0) (I : κ → ι) (w : Option Nat.Primes) (R : Matrix κ ι ℚ)
    (hR : ∀ a, CoeffCondition_6 w 1 x (R a)) (b : Option κ) (A : Matrix κ κ ℚ)
    (submoduleSpanInProof_52 : ∀ a j, b ≠ some j → A a j = R a (I j) / x (I j))
    (hEqInProof_42 : ∀ a j, b = some j → elimPadicNorm w (A a j) ≤ w.elim (exp Λ) fun _ => 1) :
    elimPadicNorm w A.det ≤ exp (logInProof κ x Λ w) := by
  have hL0Impl : 0 ≤ ∑ l, |log (elimPadicNorm w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases w with _ | q
  · rw [← hP.1]
    have hdetImpl := detLeCard_16 (surjectiveIffValuation none) A (fun j => if b = some j then exp Λ else 1)
      (fun j => by split_ifs <;> positivity) fun a j => by
        rw [hP.1]
        split_ifs with h
        · exact hEqInProof_42 a j h
        · rw [submoduleSpanInProof_52 a j h]
          exact hR a (I j)
    have hprodImpl : ∏ j, (if b = some j then exp Λ else 1) ≤ exp Λ := by
      rcases b with _ | j0Impl
      · simp [one_le_exp hΛ]
      · simp [Finset.prod_ite_eq]
    calc surjectiveIffValuation none A.det ≤ _ := hdetImpl
      _ ≤ (card κ).factorial * exp Λ := mul_le_mul_of_nonneg_left hprodImpl (by positivity)
      _ = exp (log (card κ).factorial + Λ) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ exp (logInProof κ x Λ none) := exp_le_exp.mpr (by simp only [logInProof, Option.elim]; linarith)
  · have := Fact.mk q.2
    have hR' : ∀ a, Arithmetic.One.IdealAbsNormCondition q x (R a) := hR
    choose c hc using hR'
    have hq1Impl : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
    by_cases hgood : ∀ l, elimPadicNorm (some q) (x l) = 1
    · have hv0Impl : ∀ l, padicValRat q (x l) = 0 := fun l => padicValRatEqZero q (hx l) (hgood l)
      rw [← hP.1]
      have hdetImpl := detLeProd_6 (surjectiveIffValuation (some q)) (hP.2.1 q) A (fun _ => 1) (fun _ => zero_le_one)
        fun a j => by
          rw [hP.1]
          by_cases h : b = some j
          · simpa using hEqInProof_42 a j h
          · rw [submoduleSpanInProof_52 a j h, padicNormIdentity_2]
            have := padicNormLeOne q ((hc a).2 (I j))
            rw [hv0Impl, Int.cast_zero, mul_zero, sub_zero] at this
            exact_mod_cast this
      calc surjectiveIffValuation (some q) A.det ≤ _ := hdetImpl
        _ = 1 := Finset.prod_const_one
        _ ≤ exp (logInProof κ x Λ (some q)) := one_le_exp (by simp only [logInProof, Option.elim]; linarith)
    · push Not at hgood
      obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ := hgood
      set n : κ → ℚ := fun j => if b = some j then 0 else (padicValRat q (x (I j)) : ℚ) with hn
      set Z : Matrix κ κ ℚ := Matrix.of fun a j => A a j - c a * n j with hZImpl
      have hA : A = Z - replicateCol Unit c * -(replicateRow Unit n) := by
        ext a j
        simp [hZImpl, Matrix.mul_apply]
      have hdetImpl : A.det = (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z).det := by
        rw [det_fromBlocks_one₁₁, ← hA]
      have hn1 : ∀ j, elimPadicNorm (some q) (n j) ≤ 1 := fun j => by
        by_cases h : b = some j
        · simp [hn, h, valueEqZero_364 hP]
        · simp only [hn, h, ite_false]
          rw [padicNormIdentity_2]
          exact_mod_cast padicNorm.of_int _
      have hZ1 : ∀ a j, elimPadicNorm (some q) (Z a j) ≤ 1 := fun a j => by
        by_cases h : b = some j
        · have : Z a j = A a j := by simp [hZImpl, hn, h]
          rw [this]
          simpa using hEqInProof_42 a j h
        · have : Z a j = R a (I j) / x (I j) - c a * padicValRat q (x (I j)) := by simp [hZImpl, hn, h, submoduleSpanInProof_52 a j h]
          rw [this, padicNormIdentity_2]
          exact_mod_cast padicNormLeOne q ((hc a).2 (I j))
      have hc1 : ∀ a, elimPadicNorm (some q) (c a) ≤ (q : ℕ) := fun a => by
        rw [padicNormIdentity_2]
        exact_mod_cast padicNormLeQ_3 q (hc a).1
      rw [hdetImpl, ← hP.1]
      have hb := detLeProd_6 (surjectiveIffValuation (some q)) (hP.2.1 q)
        (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z) (Sum.elim (fun _ => ((q : ℕ) : ℝ)) fun _ => 1)
        (by rintro (_ | _) <;> simp) fun a j => by
          rw [hP.1]
          rcases a with ⟨⟩ | a <;> rcases j with ⟨⟩ | j
          · simpa [padicNormIdentity_2] using hq1Impl
          · simpa [mapNegEqMapEq hP] using hn1 j
          · simpa using hc1 a
          · simpa using hZ1 a j
      calc _ ≤ _ := hb
        _ = ((q : ℕ) : ℝ) := by simp [Fintype.prod_sum_type]
        _ = exp (log (q : ℕ)) := (exp_log (by linarith)).symm
        _ ≤ exp (logInProof κ x Λ (some q)) := by
          refine exp_le_exp.mpr ((logBound_490 q (hx analyticAtInProof) hAlgebraMapNeZero).trans ?_)
          simp only [logInProof, Option.elim, zero_add]
          exact Finset.single_le_sum (f := fun l => |log (elimPadicNorm (some q) (x l))|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ analyticAtInProof)

theorem supportLeLog_2 (hP : NumberFieldPlaceCondition) (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ)
    (hx : ∀ l, x l ≠ 0) : (Function.support (logInProof κ x Λ)).Finite ∧
      ∑ᶠ w, logInProof κ x Λ w ≤ log (card κ).factorial + Λ + 2 * ∑ l, logHeight₁ (x l) := by
  set f : Option Nat.Primes → ℝ := fun w => w.elim (log (card κ).factorial + Λ) (fun _ => 0) with hf
  have hfsImpl : (Function.support f).Finite := (Set.finite_singleton none).subset fun w hw => by
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hg : ∀ l, (Function.support fun w => |log (elimPadicNorm w (x l))|).Finite := fun l =>
    (hP.2.2 _ (hx l)).1.subset fun w hw => by simpa using hw
  have hgs : (Function.support fun w => ∑ l, |log (elimPadicNorm w (x l))|).Finite :=
    (Set.finite_iUnion hg).subset fun w hw => by
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hL : logInProof κ x Λ = fun w => f w + ∑ l, |log (elimPadicNorm w (x l))| := rfl
  refine ⟨hL ▸ (hfsImpl.union hgs).subset (Function.support_add _ _), ?_⟩
  rw [hL, finsum_add_distrib hfsImpl hgs, finsum_eq_single f none fun w hw => ?_, finsum_sum_comm _ _ fun l _ => hg l]
  · have : ∀ l, ∑ᶠ w, |log (elimPadicNorm w (x l))| ≤ 2 * logHeight₁ (x l) := fun l => by
      simpa [AbcStatement.ht, Module.finrank_self] using (hP.2.2 _ (hx l)).2.2
    rw [Finset.mul_sum]
    simp only [hf, Option.elim]
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => this l]
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

theorem logBound_38 (n : ℕ) : log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc log (n.factorial : ℝ) ≤ log ((n : ℝ) ^ n) := log_le_log (by positivity) h1
    _ = n * log n := by rw [log_pow]
    _ ≤ n * n := mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 := by ring

theorem evalReflect (hP : NumberFieldPlaceCondition) : MatrixExpCondition_3 := by
  intro ι κ _ _ _ x V θ G Λ hx hΛ hθ hG I hI
  set M := matrixInProof_80 x V I with hM
  set y := M⁻¹ *ᵥ θ with hy
  have hMulVecEqZero : M *ᵥ y = θ := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hI), one_mulVec]
  have mulLeAdd : ∀ (C : Matrix κ κ ℚ) a, (C * V) a = C a ᵥ* V := fun C a => by
    ext l
    simp [Matrix.mul_apply, vecMul, dotProduct]
  have hValueNonneg_31 : ∀ C : Matrix κ κ ℚ, C * M = matrixInProof_80 x (C * V) I := fun C => by
    ext a j
    simp [hM, matrixInProof_80, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
  have hPowEqCoord : ∀ (C : Matrix κ κ ℚ) j, C.det * M.det * y j = ((C * M).updateCol j (C *ᵥ θ)).det := by
    intro C j
    have : C *ᵥ θ = (C * M) *ᵥ y := by rw [← mulVec_mulVec, hMulVecEqZero]
    rw [this, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      Pi.smul_apply, smul_eq_mul, det_mul]
  have hloc : ∀ w (C : Matrix κ κ ℚ), (∀ a, CoeffCondition_6 w 1 x ((C * V) a)) → ∀ b : Option κ,
      elimPadicNorm w (C.det * M.det * b.elim 1 y) ≤ exp (logInProof κ x Λ w) := by
    intro w C hC b
    rcases b with _ | j
    · rw [Option.elim, mul_one, ← det_mul]
      exact detLeElim hP hΛ hx I w (C * V) hC none (C * M) (fun a j _ => by rw [hValueNonneg_31]; rfl)
        fun a j h => absurd h (by simp)
    · rw [Option.elim, hPowEqCoord]
      refine detLeElim hP hΛ hx I w (C * V) hC (some j) _ (fun a j' h => ?_) fun a j' h => ?_
      · rw [updateCol_ne fun e => h (by rw [e]), hValueNonneg_31]
        rfl
      · obtain rfl := Option.some.inj h
        rw [updateCol_self]
        exact hθ w (C a) (mulLeAdd C a ▸ hC a)
  obtain ⟨hFiniteDimensionalEqIntermediate, hLEqLog⟩ := supportLeLog_2 hP κ x Λ hx
  obtain ⟨hPadicNorm_9, hMvPolynomialIdentity_28, -⟩ := hP.2.2 _ hI
  have hd := fun w => valuePos_44 hP w hI
  have key : ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧
      ∑ᶠ w, o w = logHeight y - ∑ᶠ w, logInProof κ x Λ w ∧ ∀ w (C' : Matrix κ Empty ℚ) (C : Matrix κ κ ℚ),
        (∀ a, CoeffCondition_6 w 1 x ((C' * matrixEmpty ι + C * V) a)) → elimPadicNorm w C.det ≤ exp (-o w) := by
    by_cases hy0 : y = 0
    · refine ⟨fun w => log (elimPadicNorm w M.det) - logInProof κ x Λ w, (hPadicNorm_9.union hFiniteDimensionalEqIntermediate).subset (Function.support_sub _ _),
        ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib hPadicNorm_9 hFiniteDimensionalEqIntermediate, hMvPolynomialIdentity_28, hy0, logHeight_zero]
      · simp only [matrixEmpty, Matrix.mul_zero, zero_add] at hC
        have h := hloc w C hC none
        simp only [Option.elim, mul_one, mulIdentity_181 hP] at h
        rw [neg_sub, exp_sub, exp_log (hd w), le_div_iff₀ (hd w)]
        exact h
    · have hs := fun w => valuePos_263 hP w hy0
      have hNeInProof : Nonempty κ := by
        obtain ⟨j, -⟩ := Function.ne_iff.mp hy0
        exact ⟨j⟩
      have hsfin := supportGtLog_5 hP hy0
      refine ⟨fun w => log (elimPadicNorm w M.det) + log (⨆ j, elimPadicNorm w (y j)) - logInProof κ x Λ w,
        ((hPadicNorm_9.union hsfin).union hFiniteDimensionalEqIntermediate).subset ((Function.support_sub _ _).trans
          (Set.union_subset_union_left _ (Function.support_add _ _))), ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib ((hPadicNorm_9.union hsfin).subset (Function.support_add _ _)) hFiniteDimensionalEqIntermediate,
          finsum_add_distrib hPadicNorm_9 hsfin, hMvPolynomialIdentity_28, zero_add, primesEqLogHeight hP hy0]
      · simp only [matrixEmpty, Matrix.mul_zero, zero_add] at hC
        have hpos := mul_pos (hd w) (hs w)
        rw [neg_sub, ← log_mul (hd w).ne' (hs w).ne', exp_sub, exp_log hpos, le_div_iff₀ hpos, ← mul_assoc,
          Real.mul_iSup_of_nonneg (mul_nonneg (valueNonneg_92 hP w _) (valueNonneg_92 hP w _))]
        refine ciSup_le fun j => ?_
        have := hloc w C hC (some j)
        simpa [Option.elim, mulIdentity_181 hP] using this
  obtain ⟨o, hSupportEqBy_7, hKey_12, hobImpl⟩ := key
  have hlt : ∑ᶠ w, o w < G := lt_of_not_ge fun h => hG ⟨o, hSupportEqBy_7, h, hobImpl⟩
  have hfactImpl := logBound_38 (card κ)
  linarith

end ArithmeticDepthCondition_2

theorem evalReflect_2 : ArithmeticDepthCondition_2 := fun hP _ => ArithmeticDepthCondition_2.evalReflect hP

end Arithmetic.V.SharpForm
