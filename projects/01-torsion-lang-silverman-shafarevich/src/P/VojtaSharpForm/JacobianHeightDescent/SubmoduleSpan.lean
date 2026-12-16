module
public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

private theorem arithmeticEq_24 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) (w : Option Nat.Primes) (x : ℚ) :
    elimPadicNorm w x = PlaceDeterminants.surjectiveIffValuation w x :=
  (hPL.1 w x).symm

private theorem mulIdentity_1523 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) (w : Option Nat.Primes) (x y : ℚ) :
    elimPadicNorm w (x * y) = elimPadicNorm w x * elimPadicNorm w y := by
  simp only [arithmeticEq_24 hPL, map_mul]

private theorem valueNonneg_305 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) (w : Option Nat.Primes) (x : ℚ) :
    0 ≤ elimPadicNorm w x := by
  rw [arithmeticEq_24 hPL]
  exact AbsoluteValue.nonneg _ _

private theorem valuePos_194 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) (w : Option Nat.Primes) {x : ℚ}
    (hx : x ≠ 0) : 0 < elimPadicNorm w x := by
  rw [arithmeticEq_24 hPL]
  exact AbsoluteValue.pos _ hx

private theorem mulIdentity_1324 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) {ι : Type} (w : Option Nat.Primes)
    (c : ℚ) (x : ι → ℚ) : ⨆ a, elimPadicNorm w (c * x a) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
  simp_rw [mulIdentity_1523 hPL]
  exact (Real.mul_iSup_of_nonneg (valueNonneg_305 hPL w c) _).symm

private theorem leCiSupFiniteRangeLe_4 {ι : Type} [Finite ι] (w : Option Nat.Primes) (x : ι → ℚ)
    (a : ι) : elimPadicNorm w (x a) ≤ ⨆ b, elimPadicNorm w (x b) :=
  le_ciSup (f := fun b => elimPadicNorm w (x b)) (Set.finite_range fun b => elimPadicNorm w (x b)).bddAbove a

private theorem valuePos_289 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) {ι : Type} [Finite ι]
    (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) : 0 < ⨆ a, elimPadicNorm w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (valuePos_194 hPL w ha).trans_le (leCiSupFiniteRangeLe_4 w x a)

private theorem univEqOne_8 {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ}
    (hx : x ≠ 0) :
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

private theorem oneIdentity_427 {ι : Type} [Fintype ι] [Nonempty ι]
    (q : Nat.Primes) {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ⨆ a, elimPadicNorm (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, elimPadicNorm (some q) (y a : ℚ) ≤ 1 := fun a => by
    change ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle)
    ((le_of_eq ?_).trans (leCiSupFiniteRangeLe_4 (some q) (fun b => (y b : ℚ)) a))
  change (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

private theorem primesEqLog_7 {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, elimPadicNorm w (y a : ℚ)) =
      Real.log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    change |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [oneIdentity_427 q hy, Real.log_one]

private theorem supportGtLog_20 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => Real.log (⨆ a, elimPadicNorm w (x a))).Finite := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyImpl, hy⟩ := univEqOne_8 hx
  have hfin := (hPL.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, elimPadicNorm (some q) (c * x a) = 1 := by
    have := oneIdentity_427 q hy
    rw [← this]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, hcyImpl]
    rfl
  rw [mulIdentity_1324 hPL] at h1
  have hpos := valuePos_194 hPL (some q) hc
  have hc1 : elimPadicNorm (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (elimPadicNorm (some q) c) 1 with h | h | h
    · exact absurd this (Real.log_neg hpos h).ne
    · exact h
    · exact absurd this (Real.log_pos h).ne'
  rw [hc1, one_mul] at h1
  change Real.log (⨆ a, elimPadicNorm (some q) (x a)) = 0
  rw [h1, Real.log_one]

private theorem primesEqLogHeight_2 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, elimPadicNorm w (x a)) = logHeight x := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyImpl, hy⟩ := univEqOne_8 hx
  obtain ⟨hfin, hsum, -⟩ := hPL.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [hcyImpl]; rfl
  have hptImpl : ∀ w : Option Nat.Primes,
      Real.log (⨆ a, elimPadicNorm w (x a)) = Real.log (⨆ a, elimPadicNorm w (y a : ℚ)) - Real.log (elimPadicNorm w c) := by
    intro w
    have : ⨆ a, elimPadicNorm w (y a : ℚ) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
      rw [← mulIdentity_1324 hPL]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, Real.log_mul (valuePos_194 hPL w hc).ne' (valuePos_289 hPL w hx).ne']
    ring
  have hyneImpl : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [hptImpl]
  rw [finsum_sub_distrib (supportGtLog_20 hPL hyneImpl) hfin, hsum, sub_zero,
    primesEqLog_7 hy, ← logHeight_smul_eq_logHeight x hc, hcyImpl,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

private def SubmoduleSpanCondition_51 {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (S : Set τ) : Prop :=
  (∀ t ∈ S, n t < j) ∧
    (∀ t ∈ S, ∀ t', n t' < j → x t' ∉ Submodule.span ℚ (x '' S) → n t ≤ n t') ∧
    ∀ k, Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' S) →
      Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' {t | t ∈ S ∧ n t < k})

private theorem existsLinearIndependentCons {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) {m : ℕ}
    (c : Fin m → τ) (hli : LinearIndependent ℚ (x ∘ c)) (hg : SubmoduleSpanCondition_51 x n j (Set.range c))
    (h : ¬ Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)) :
    ∃ t₀ : τ, LinearIndependent ℚ (x ∘ (Fin.cons t₀ c : Fin (m + 1) → τ)) ∧
      SubmoduleSpanCondition_51 x n j (Set.range (Fin.cons t₀ c : Fin (m + 1) → τ)) := by
  classical
  set P := Submodule.span ℚ (x '' Set.range c) with hP
  have hex : ∃ k, ∃ t, n t = k ∧ n t < j ∧ x t ∉ P := by
    rw [Submodule.span_le] at h
    obtain ⟨v, ⟨t, ht, rfl⟩, hvImpl⟩ := Set.not_subset.mp h
    exact ⟨n t, t, rfl, ht, hvImpl⟩
  obtain ⟨t₀, hk₀, hMulLeAdd, hP₀⟩ := Nat.find_spec hex
  have hminImpl : ∀ t, n t < j → x t ∉ P → n t₀ ≤ n t := fun t ht hvImpl => by
    rw [hk₀]
    exact Nat.find_min' hex ⟨t, rfl, ht, hvImpl⟩
  have hrange : Set.range (Fin.cons t₀ c : Fin (m + 1) → τ) = insert t₀ (Set.range c) :=
    Fin.range_cons t₀ c
  refine ⟨t₀, ?_, ?_⟩
  · rw [Fin.comp_cons, linearIndependent_finCons]
    exact ⟨hli, by rwa [Set.range_comp]⟩
  rw [hrange]
  have hPle : P ≤ Submodule.span ℚ (x '' insert t₀ (Set.range c)) :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  refine ⟨?_, ?_, ?_⟩
  · rintro t (rfl | ht)
    · exact hMulLeAdd
    · exact hg.1 t ht
  · rintro t (rfl | ht) t' ht' hvImpl
    · exact hminImpl t' ht' fun h => hvImpl (hPle h)
    · exact hg.2.1 t ht t' ht' fun h => hvImpl (hPle h)
  · intro k hk
    by_cases hkkImpl : k ≤ n t₀
    · have hlowImpl : Submodule.span ℚ (x '' {t | n t < k}) ≤ P := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        by_contra hvImpl
        have := hminImpl t (lt_of_lt_of_le ht (hkkImpl.trans hMulLeAdd.le)) hvImpl
        exact absurd (lt_of_lt_of_le ht hkkImpl) (not_lt.mpr this)
      refine (hg.2.2 k hlowImpl).trans (Submodule.span_mono (Set.image_mono ?_))
      rintro t ⟨ht, mulIdentity_19⟩
      exact ⟨Set.mem_insert_of_mem _ ht, mulIdentity_19⟩
    · refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
      intro t ht
      refine ⟨ht, ?_⟩
      rcases ht with rfl | ht
      · exact lt_of_not_ge hkkImpl
      · exact lt_of_le_of_lt (hg.2.1 t ht t₀ hMulLeAdd hP₀) (lt_of_not_ge hkkImpl)

private theorem linearIndependentLeSubmodule_3 {ν τ : Type} [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ)
    (j d : ℕ) : ∀ (m : ℕ) (c : Fin m → τ), card ν - m ≤ d → LinearIndependent ℚ (x ∘ c) →
      SubmoduleSpanCondition_51 x n j (Set.range c) → ∃ (m' : ℕ) (c' : Fin m' → τ),
        LinearIndependent ℚ (x ∘ c') ∧ SubmoduleSpanCondition_51 x n j (Set.range c') ∧
        Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c') := by
  induction d with
  | zero =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, linearIndependentInProof_54, -⟩ := existsLinearIndependentCons x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using linearIndependentInProof_54.fintype_card_le_finrank
    omega
  | succ d ih =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, linearIndependentInProof_54, hg'⟩ := existsLinearIndependentCons x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using linearIndependentInProof_54.fintype_card_le_finrank
    exact ih (m + 1) (Fin.cons t₀ c) (by omega) linearIndependentInProof_54 hg'

private theorem linearIndependentLeSubmodule_4 {ν τ : Type} [Finite ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) :
    ∃ (m : ℕ) (c : Fin m → τ), LinearIndependent ℚ (x ∘ c) ∧ SubmoduleSpanCondition_51 x n j (Set.range c) ∧
      Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c) := by
  have := Fintype.ofFinite ν
  refine linearIndependentLeSubmodule_3 x n j (card ν) 0 Fin.elim0 (by omega)
    linearIndependent_empty_type ⟨?_, ?_, ?_⟩
  · rintro t ⟨i, -⟩
    exact i.elim0
  · rintro t ⟨i, -⟩
    exact i.elim0
  · intro k hk
    refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
    rintro t ⟨i, -⟩
    exact i.elim0

private theorem rangeIdentity_194 {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) {m : ℕ} (c : Fin m → τ)
    (k : ℕ) : (x ∘ c) '' {i | n (c i) < k} = x '' {t | t ∈ Set.range c ∧ n t < k} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hk, rfl⟩
    exact ⟨c i, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
  · rintro ⟨t, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
    exact ⟨i, hk, rfl⟩

private theorem submoduleBound_75 {ν τ : Type} {x : τ → ν → ℚ} {n : τ → ℕ} {j m : ℕ} {c : Fin m → τ}
    (hg : SubmoduleSpanCondition_51 x n j (Set.range c))
    (hspImpl : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c))
    (i : Fin m) : Submodule.span ℚ (x '' {t | n t < n (c i)}) ≤
      Submodule.span ℚ ((x ∘ c) '' {k | n (c k) < n (c i)}) := by
  rw [rangeIdentity_194]
  refine hg.2.2 _ (le_trans (Submodule.span_mono (Set.image_mono ?_)) hspImpl)
  intro t ht
  exact lt_trans ht (hg.1 _ ⟨i, rfl⟩)

private theorem matrixIdentity_1073 {ν : Type} {m : ℕ} (X Y : Fin m → ν → ℚ)
    (b : Fin m → ℕ) (h : ∀ i, Y i - X i ∈ Submodule.span ℚ (X '' {k | b k < b i})) (I : Fin m → ν) :
    ((Matrix.of Y).submatrix id I).det = ((Matrix.of X).submatrix id I).det := by
  classical
  choose a ha using fun i => (Finsupp.mem_span_image_iff_linearCombination ℚ).mp (h i)
  let N : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i k => a i k
  have hN : ∀ i k, b i ≤ b k → N i k = 0 := fun i k hik => by
    by_contra hNeInProof
    have := (Finsupp.mem_supported ℚ _).mp (ha i).1 (Finsupp.mem_support_iff.mpr hNeInProof)
    exact absurd this (not_lt.mpr hik)
  have hY : Matrix.of Y = (1 + N) * Matrix.of X := by
    ext i l
    have hl := congrFun (ha i).2 l
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hl
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, N, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    linarith
  have hT : (1 + N)ᵀ.BlockTriangular b := by
    intro i k hki
    rw [transpose_apply, Matrix.add_apply, one_apply_ne (fun h => lt_irrefl _ (h ▸ hki)),
      hN k i hki.le, zero_add]
  have hdetImpl : (1 + N).det = 1 := by
    rw [← det_transpose, hT.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have : (1 + N)ᵀ.toSquareBlock b a = 1 := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      rw [toSquareBlock_def, of_apply, transpose_apply, Matrix.add_apply,
        hN k i (le_of_eq (hk.trans hi.symm)), add_zero]
      by_cases hik : i = k
      · subst hik
        simp
      · rw [one_apply_ne (Ne.symm hik), one_apply_ne fun h => hik (congrArg Subtype.val h)]
    rw [this, det_one]
  have hsub : (Matrix.of Y).submatrix id I = (1 + N) * (Matrix.of X).submatrix id I := by
    rw [hY]
    rfl
  rw [hsub, det_mul, hdetImpl, one_mul]

private theorem aevalNeZero_2 {ν : Type} [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (hB : LinearIndependent ℚ B.row) : ∃ I : Fin m → ν, (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvImpl
    have hsum : ∑ i, v i • B.row i = 0 := by
      ext l
      have := congrFun hvImpl l
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, transpose_apply,
        Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.mp hB v hsum)
  have hrank : Bᵀ.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htop : Submodule.span ℚ (Set.range Bᵀ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, -, hspanImpl, hli⟩ := exists_linearIndependent' ℚ Bᵀ.row
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspanImpl, htop, finrank_top,
      Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent ℚ (Bᵀ.submatrix (a ∘ σ) id).row := hli.comp σ σ.injective
  have := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentInProof_54)).ne_zero
  rwa [← det_transpose, transpose_submatrix, transpose_transpose] at this

private theorem detLeElim (hPL : PlaceDeterminants.NumberFieldPlaceCondition) (w : Option Nat.Primes) {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℝ) (hZImpl : ∀ i l, elimPadicNorm w (Z i l) ≤ c i) :
    elimPadicNorm w Z.det ≤ w.elim (m.factorial : ℝ) (fun _ => 1) * ∏ i, c i := by
  have htermImpl : ∀ σ : Equiv.Perm (Fin m),
      PlaceDeterminants.surjectiveIffValuation w (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, Z (σ i) i) ≤ ∏ i, c i := by
    intro σ
    have hs : PlaceDeterminants.surjectiveIffValuation w ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    calc ∏ i, PlaceDeterminants.surjectiveIffValuation w (Z (σ i) i) ≤ ∏ i, c (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => by
            rw [← arithmeticEq_24 hPL]
            exact hZImpl _ _
      _ = ∏ i, c i := Equiv.prod_comp σ c
  rw [arithmeticEq_24 hPL, det_apply']
  rcases w with _ | q
  · refine (AbsoluteValue.sum_le _ _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ i, c i := Finset.sum_le_sum fun σ _ => htermImpl σ
      _ = (m.factorial : ℝ) * ∏ i, c i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · refine (IsNonarchimedean.apply_sum_univ_le (hPL.2.1 q)).trans ?_
    change _ ≤ 1 * ∏ i, c i
    rw [one_mul]
    exact ciSup_le htermImpl

private theorem logLePow_15 {m N : ℕ} (hm : m ≤ N) :
    Real.log m.factorial ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one]
    positivity
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc Real.log m.factorial ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
    _ = m * Real.log m := Real.log_pow _ _
    _ ≤ m * m := mul_le_mul_of_nonneg_left (Real.log_le_self hm0) hm0
    _ ≤ (N : ℝ) ^ 2 := by nlinarith

theorem submoduleSpanInProof_19 : SubmoduleConditionCondition_38 := by
  intro hPL ν τ _ x n j ψ δ hψ hδ hyp
  classical
  obtain ⟨m, c, hli, hg, hspImpl⟩ := linearIndependentLeSubmodule_4 x n j
  have hle : Submodule.span ℚ (x '' Set.range c) ≤ Submodule.span ℚ (x '' {t | n t < j}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact hg.1 _ ⟨i, rfl⟩
  refine ⟨m, c, fun i => hg.1 _ ⟨i, rfl⟩, hli, by rw [Set.range_comp]; exact le_antisymm hle hspImpl,
    ?_⟩
  set S : ℕ := ∑ i, n (c i) with hS
  set D : (Fin m → ν) → ℚ := fun I => ((Matrix.of (x ∘ c)).submatrix id I).det with denInProof_12
  have hD : D ≠ 0 := by
    obtain ⟨I, hI⟩ := aevalNeZero_2 (Matrix.of (x ∘ c)) hli
    exact fun h => hI (congrFun h I)
  have hCardEqFintypeCardLeFinrank_2 : m ≤ card ν := by simpa using hli.fintype_card_le_finrank
  set E : ℝ := Real.log m.factorial + S * Real.log δ with hE
  have hloc : ∀ w : Option Nat.Primes, Real.log (⨆ I, elimPadicNorm w (D I)) ≤
      m * Real.log (⨆ l, elimPadicNorm w (ψ l)) + w.elim E fun _ => 0 := by
    intro w
    obtain ⟨M, hM⟩ : ∃ M, M = ⨆ l, elimPadicNorm w (ψ l) := ⟨_, rfl⟩
    rw [← hM]
    have hMPos : 0 < M := hM ▸ valuePos_289 hPL w hψ
    have hMvPolynomialEqBy_11 : ∀ l, elimPadicNorm w (ψ l) ≤ M := fun l => hM ▸ leCiSupFiniteRangeLe_4 w ψ l
    choose y hy1 hy2 using fun i => hyp w M hMvPolynomialEqBy_11 (c i) (hg.1 _ ⟨i, rfl⟩)
    have hbound : ∀ I, elimPadicNorm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      intro I
      have heq : D I = ((Matrix.of y).submatrix id I).det :=
        (matrixIdentity_1073 (x ∘ c) y (n ∘ c) (fun i => submoduleBound_75 hg hspImpl i (hy1 i)) I).symm
      rw [heq]
      have := detLeElim hPL w ((Matrix.of y).submatrix id I)
        (fun i => M * (w.elim δ fun _ => 1) ^ n (c i)) (fun i l => hy2 i (I l))
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum] at this
    have hsup : ⨆ I, elimPadicNorm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      obtain ⟨I₀, -⟩ := Function.ne_iff.mp hD
      have : Nonempty (Fin m → ν) := ⟨I₀⟩
      exact ciSup_le hbound
    have hpos : 0 < ⨆ I, elimPadicNorm w (D I) := valuePos_289 hPL w hD
    refine (Real.log_le_log hpos hsup).trans (le_of_eq ?_)
    rcases w with _ | q
    · change Real.log ((m.factorial : ℝ) * (M ^ m * δ ^ S)) = (m : ℝ) * Real.log M + E
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos m).ne')
          (mul_pos (pow_pos hMPos _) (pow_pos hδ _)).ne',
        Real.log_mul (pow_pos hMPos _).ne' (pow_pos hδ _).ne', Real.log_pow, Real.log_pow, hE]
      ring
    · change Real.log (1 * (M ^ m * 1 ^ S)) = (m : ℝ) * Real.log M + 0
      rw [one_mul, one_pow, mul_one, Real.log_pow, add_zero]
  have hfinD := supportGtLog_20 hPL hD
  have hGcd_3 := supportGtLog_20 hPL hψ
  have hFiniteDimensionalEqIntermediate_2 :
      (Function.support fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hSupportGt_2 : (Function.support fun w : Option Nat.Primes =>
      (m : ℝ) * Real.log (⨆ l, elimPadicNorm w (ψ l))).Finite :=
    hGcd_3.subset (Function.support_mul_subset_right (fun _ => (m : ℝ))
      fun w => Real.log (⨆ l, elimPadicNorm w (ψ l)))
  have hsum := finsum_le_finsum hfinD (hSupportGt_2.union hFiniteDimensionalEqIntermediate_2 |>.subset (Function.support_add _ _)) hloc
  rw [finsum_add_distrib hSupportGt_2 hFiniteDimensionalEqIntermediate_2, ← mul_finsum, primesEqLogHeight_2 hPL hψ,
    finsum_eq_single (fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)) none
    fun w hw => ?_] at hsum
  · have hfactImpl := logLePow_15 hCardEqFintypeCardLeFinrank_2
    change logHeight D ≤ _
    rw [← primesEqLogHeight_2 hPL hD]
    have hsum' : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ I, elimPadicNorm w (D I)) ≤
        m * logHeight ψ + E := hsum
    rw [hE] at hsum'
    linarith
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

end Arithmetic.V.SharpForm
