module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open scoped BigOperators
noncomputable section

namespace Arithmetic.WittVectorMethod.IntegerPointTransfer.ProdPowFactorizationEqSelfTheory

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

theorem valueNonneg_15 (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem unfoldLogLeLogLe {x y : ℤ} (h : |x| ≤ |y|) : intLogHeight x ≤ intLogHeight y := by
  unfold intLogHeight
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem arithmeticBound (x y : ℤ) : intLogHeight (x * y) ≤ intLogHeight x + intLogHeight y := by
  unfold intLogHeight
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by linarith))

theorem logIdentity_3 {n : ℕ} (hn : 1 ≤ n) : intLogHeight (n : ℤ) = Real.log n := by
  unfold intLogHeight
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right h]

theorem leOfDvdAbsPosLe {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

theorem supportEqLog_2 {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)) ⊆
      ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ)) (Function.Injective.injOn (f := fun q : Nat.Primes => (q : ℕ)) fun _ _ h => Subtype.ext h)) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    apply hq
    simp [h0]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

def gcdAInProof (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

def gcdBGcdA (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

theorem gcdAIdentity {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    gcdAInProof m n * m + gcdBGcdA m n * n = 1 ∧ 0 ≤ gcdAInProof m n ∧ gcdAInProof m n < n ∧
      |gcdBGcdA m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    first
      | exact Int.emod_add_mul_ediv _ _
      | exact Int.clsInProof_23 _ _
      | (rw [Int.emod_def]; ring)
  have hAlgebraMapNeZero : 0 ≤ gcdAInProof m n := Int.emod_nonneg _ hn'.ne'
  have hl1Impl : gcdAInProof m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : gcdAInProof m n * m + gcdBGcdA m n * n = 1 := by
    unfold gcdAInProof gcdBGcdA
    linear_combination m * h2 - h1
  refine ⟨hsum, hAlgebraMapNeZero, hl1Impl, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have hm2Impl := neg_abs_le m
  have p1 : 0 ≤ gcdAInProof m n * (|m| + m) := mul_nonneg hAlgebraMapNeZero (by linarith)
  have p2 : 0 ≤ gcdAInProof m n * (|m| - m) := mul_nonneg hAlgebraMapNeZero (by linarith)
  have p3Impl : 0 ≤ ((n : ℤ) - 1 - gcdAInProof m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    have primrecGtPair : 0 ≤ (-|m| - 1 - gcdBGcdA m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have primrecGtPair : 0 ≤ (gcdBGcdA m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

open Classical in
def valuationIdentity_57 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

def zMemRange : ℕ := (valuationIdentity_57 cls a b f).prod (· ^ ·)

def polynomialMvPolynomial_7 : ℤ := a f / (zMemRange cls a b f : ℤ)

def finrankEqWithTop : ℕ := Int.gcd (polynomialMvPolynomial_7 cls a b f) b

def polynomialMvPolynomial_4 : ℤ := polynomialMvPolynomial_7 cls a b f / (finrankEqWithTop cls a b f : ℤ)

def valuationEqSubring : ℤ := b / (finrankEqWithTop cls a b f : ℤ)

variable {cls a b f}

theorem clsEqF {p : ℕ} (hp : p ∈ (valuationIdentity_57 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold valuationIdentity_57 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

theorem clsEqValuationIdentity : (zMemRange cls a b f).factorization = valuationIdentity_57 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (clsEqF hp).1

theorem clsPos : 0 < zMemRange cls a b f := by
  unfold zMemRange Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (clsEqF hp).1.pos _

theorem valuationIdentityEqCls (q : Nat.Primes) :
    valuationIdentity_57 cls a b (cls q) q = (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  unfold valuationIdentity_57
  rw [Finsupp.filter_apply, if_pos ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

theorem clsDvdNatAbs (ha : a f ≠ 0) : zMemRange cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (clsPos cls a b f).ne' (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [clsEqValuationIdentity, Finsupp.le_def]
  intro p
  unfold valuationIdentity_57
  rw [Finsupp.filter_apply]
  split_ifs
  · rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem clsEqNatAbs_2 {p : ℕ} (hp : p.Prime) (h : p ∣ zMemRange cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (zMemRange cls a b f).factorization p = (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (clsPos cls a b f).ne' h
  rw [clsEqValuationIdentity] at h1 ⊢
  obtain ⟨_, hc⟩ := clsEqF (Finsupp.mem_support_iff.mpr h1.ne')
  unfold valuationIdentity_57 at h1 ⊢
  rw [Finsupp.filter_apply, if_pos ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

theorem spec (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (hdfImpl : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    0 < (zMemRange cls a b f : ℤ) ∧
      polynomialMvPolynomial_4 cls a b f * zMemRange cls a b f * b = valuationEqSubring cls a b f * a f ∧
      gcdAInProof (valuationEqSubring cls a b f * d f) (zMemRange cls a b f) * valuationEqSubring cls a b f * d f +
          gcdBGcdA (valuationEqSubring cls a b f * d f) (zMemRange cls a b f) * zMemRange cls a b f = 1 ∧
      intLogHeight (zMemRange cls a b f) ≤ intLogHeight (a f) ∧ intLogHeight (polynomialMvPolynomial_4 cls a b f) ≤ intLogHeight (a f) ∧
      intLogHeight (valuationEqSubring cls a b f) ≤ intLogHeight b ∧
      intLogHeight (gcdAInProof (valuationEqSubring cls a b f * d f) (zMemRange cls a b f)) ≤ intLogHeight (a f) ∧
      intLogHeight (gcdBGcdA (valuationEqSubring cls a b f * d f) (zMemRange cls a b f)) ≤ intLogHeight b + intLogHeight (d f) + 1 := by
  have hu := clsPos cls a b f
  have hu' : (0 : ℤ) < zMemRange cls a b f := by exact_mod_cast hu
  have hClsEqOfNatDvdLeft : (zMemRange cls a b f : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (clsDvdNatAbs ha)
  have hValuedStrictBound : polynomialMvPolynomial_7 cls a b f * zMemRange cls a b f = a f := Int.ediv_mul_cancel hClsEqOfNatDvdLeft
  have hg : 0 < finrankEqWithTop cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hg' : ((finrankEqWithTop cls a b f : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA : polynomialMvPolynomial_4 cls a b f * finrankEqWithTop cls a b f = polynomialMvPolynomial_7 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : valuationEqSubring cls a b f * finrankEqWithTop cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hClsDistinct : polynomialMvPolynomial_7 cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hValuedStrictBound
    exact ha hValuedStrictBound.symm
  have hB0 : valuationEqSubring cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hB
    exact hb hB.symm
  have heq : polynomialMvPolynomial_4 cls a b f * zMemRange cls a b f * b = valuationEqSubring cls a b f * a f := by
    apply mul_right_cancel₀ hg'
    linear_combination ((zMemRange cls a b f : ℤ) * b) * hA - a f * hB + b * hValuedStrictBound
  have hcop : IsCoprime (valuationEqSubring cls a b f * d f) (zMemRange cls a b f : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu hpmImpl => ?_)
    obtain ⟨hc, hlt, nonnegativeLeMax⟩ := clsEqNatAbs_2 hp hpu
    rw [Int.natAbs_mul] at hpmImpl
    rcases (Nat.Prime.dvd_mul hp).mp hpmImpl with hpB | hpd
    ·
      have e1 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hClsDistinct)
        (clsPos cls a b f).ne')
      have e2 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0)
        hg.ne')
      have e3Impl := congrArg (fun F => F p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr hClsDistinct)
        (Int.natAbs_ne_zero.mpr hb))
      have hClsEqNatAbs : (polynomialMvPolynomial_7 cls a b f).natAbs * zMemRange cls a b f = (a f).natAbs := by
        rw [← hValuedStrictBound, Int.natAbs_mul, Int.natAbs_natCast]
      have hNatDegreeLeN_3 : (valuationEqSubring cls a b f).natAbs * finrankEqWithTop cls a b f = b.natAbs := by
        have h := congrArg Int.natAbs hB
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hgn : finrankEqWithTop cls a b f = Nat.gcd (polynomialMvPolynomial_7 cls a b f).natAbs b.natAbs := rfl
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 e3Impl
      rw [hClsEqNatAbs] at e1
      rw [hNatDegreeLeN_3] at e2
      rw [← hgn] at e3Impl
      have e4 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) hpB
      have e5 : min ((polynomialMvPolynomial_7 cls a b f).natAbs.factorization p) (b.natAbs.factorization p) =
          (finrankEqWithTop cls a b f).factorization p := e3Impl.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, hAlgebraMapNeZero, hl1Impl, hmuImpl⟩ := gcdAIdentity (mul_ne_zero hB0 hdfImpl) hu hcop
  have hua : |(zMemRange cls a b f : ℤ)| ≤ |a f| := leOfDvdAbsPosLe hClsEqOfNatDvdLeft ha
  rw [abs_of_pos hu'] at hua
  refine ⟨hu', heq, by linear_combination hbz, unfoldLogLeLogLe (by rw [abs_of_pos hu']; exact hua),
    unfoldLogLeLogLe (leOfDvdAbsPosLe ⟨finrankEqWithTop cls a b f * zMemRange cls a b f, by linear_combination -hValuedStrictBound - (zMemRange cls a b f : ℤ) * hA⟩ ha),
    unfoldLogLeLogLe (leOfDvdAbsPosLe ⟨finrankEqWithTop cls a b f, hB.symm⟩ hb),
    unfoldLogLeLogLe (by rw [abs_of_nonneg hAlgebraMapNeZero]; linarith), ?_⟩
  calc intLogHeight (gcdBGcdA (valuationEqSubring cls a b f * d f) (zMemRange cls a b f))
      ≤ intLogHeight (valuationEqSubring cls a b f * d f) := unfoldLogLeLogLe hmuImpl
    _ ≤ intLogHeight (valuationEqSubring cls a b f) + intLogHeight (d f) := arithmeticBound _ _
    _ ≤ intLogHeight b + intLogHeight (d f) + 1 := by
        have := unfoldLogLeLogLe (leOfDvdAbsPosLe ⟨finrankEqWithTop cls a b f, hB.symm⟩ hb)
        linarith

theorem depBound_2 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((zMemRange cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  haveI := Fact.mk q.prop
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have hvImpl : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb), padicValRat.of_int,
      padicValRat.of_int, Nat.factorization_def _ q.prop, Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [hvImpl]; push_cast; ring
    _ ≤ ((zMemRange cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ differentiableOnEqExp
        rw [clsEqValuationIdentity, valuationIdentityEqCls]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((zMemRange cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((zMemRange cls a b f).factorization q : ℝ) * Real.log (q : ℕ))
          (fun f _ => mul_nonneg (Nat.cast_nonneg _) differentiableOnEqExp) (Finset.mem_univ _)

theorem primesLeCls [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, intLogHeight (zMemRange cls a b f : ℤ) := by
  have hfin : ∀ f, (Function.support fun q : Nat.Primes =>
      ((zMemRange cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite :=
    fun f => (supportEqLog_2 (clsPos cls a b f).ne').1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((zMemRange cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f, ((zMemRange cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (depBound_2 hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes, ((zMemRange cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, intLogHeight (zMemRange cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(supportEqLog_2 (clsPos cls a b f).ne').2, logIdentity_3 (clsPos cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => valueNonneg_15 _

theorem isCoprimeCls {f f' : φ} (h : f ≠ f') :
    IsCoprime (zMemRange cls a b f : ℤ) (zMemRange cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun p hp h1 h2 =>
    h ((clsEqNatAbs_2 hp h1).1.symm.trans (clsEqNatAbs_2 hp h2).1))

end Arithmetic.WittVectorMethod.IntegerPointTransfer.ProdPowFactorizationEqSelfTheory

open Arithmetic.WittVectorMethod.IntegerPointTransfer.ProdPowFactorizationEqSelfTheory in
theorem Arithmetic.WittVectorMethod.IntegerPointTransfer.evalEqUniv_2 : Arithmetic.WittVectorMethod.IntegerPointTransfer.ClsPrimesCondition := by
  intro φ _ cls a d b hb sumBound hd
  refine ⟨fun f => (zMemRange cls a b f : ℤ), polynomialMvPolynomial_4 cls a b, valuationEqSubring cls a b,
    fun f => gcdAInProof (valuationEqSubring cls a b f * d f) (zMemRange cls a b f),
    fun f => gcdBGcdA (valuationEqSubring cls a b f * d f) (zMemRange cls a b f),
    fun f => spec d hb (sumBound f).1 (sumBound f).2 hd, fun f f' h => isCoprimeCls h,
    primesLeCls hb fun f => (sumBound f).1⟩
