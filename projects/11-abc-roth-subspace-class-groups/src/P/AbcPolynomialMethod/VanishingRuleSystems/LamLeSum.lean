import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

namespace ExplicitBounds

open Arithmetic (intLogHeight)

private theorem valueNonneg_15 (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)

private theorem unfoldLogLeLogLe {x y : ℤ} (h : |x| ≤ |y|) : intLogHeight x ≤ intLogHeight y := by
  unfold Arithmetic.intLogHeight
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem arithmeticBound (x y : ℤ) : intLogHeight (x * y) ≤ intLogHeight x + intLogHeight y := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem logIdentity_3 {n : ℕ} (hn : 1 ≤ n) : intLogHeight (n : ℤ) = Real.log n := by
  unfold Arithmetic.intLogHeight
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem leOfDvdAbsPosLe {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem explicitBoundsLe {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : intLogHeight x ≤ intLogHeight y :=
  unfoldLogLeLogLe (leOfDvdAbsPosLe h hy)

private theorem supportEqLog_2 (n : ℕ) :
    (Function.support fun q : Nat.Primes =>
        (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ))
      ⊆ ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ))
        Subtype.val_injective.injOn) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    exact hq (by simp [h0])
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

private def gcdAInProof (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def gcdBGcdA (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem gcdAIdentity {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    gcdAInProof m n * m + gcdBGcdA m n * n = 1 ∧ 0 ≤ gcdAInProof m n ∧
      gcdAInProof m n < n ∧ |gcdBGcdA m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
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
  · by_contra! hc
    have primrecGtPair : 0 ≤ (-|m| - 1 - gcdBGcdA m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have primrecGtPair : 0 ≤ (gcdBGcdA m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section clsInProof_22

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def natAbsFactorization : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def matrixZMod_16 : ℕ := (natAbsFactorization cls a b f).prod (· ^ ·)

private noncomputable def matrixZModCls_2 : ℤ := a f / (matrixZMod_16 cls a b f : ℤ)

private noncomputable def gcdCls : ℕ := Int.gcd (matrixZModCls_2 cls a b f) b

private noncomputable def clsGcdCls : ℤ := matrixZModCls_2 cls a b f / (gcdCls cls a b f : ℤ)

private noncomputable def gcdClsCls : ℤ := b / (gcdCls cls a b f : ℤ)

variable {cls a b f}

private theorem clsEqF {p : ℕ} (hp : p ∈ (natAbsFactorization cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold natAbsFactorization at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem matrixZModEqCls :
    (matrixZMod_16 cls a b f).factorization = natAbsFactorization cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (clsEqF hp).1

private theorem matrixZModPos_2 : 0 < matrixZMod_16 cls a b f := by
  unfold matrixZMod_16 Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (clsEqF hp).1.pos _

private theorem clsIdentity_7 (q : Nat.Primes) :
    natAbsFactorization cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold natAbsFactorization
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem matrixZModDvdNatAbs (ha : a f ≠ 0) : matrixZMod_16 cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (matrixZModPos_2 cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [matrixZModEqCls, Finsupp.le_def]
  intro p
  unfold natAbsFactorization
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem clsEqNatAbs {p : ℕ} (hp : p.Prime) (h : p ∣ matrixZMod_16 cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (matrixZMod_16 cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (matrixZModPos_2 cls a b f).ne' h
  rw [matrixZModEqCls] at h1 ⊢
  obtain ⟨_, hc⟩ := clsEqF (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold natAbsFactorization at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem isCoprimeMatrixZMod {f f' : φ} (h : f ≠ f') :
    IsCoprime (matrixZMod_16 cls a b f : ℤ) (matrixZMod_16 cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((clsEqNatAbs hp h1).1.symm.trans (clsEqNatAbs hp h2).1))

private theorem matrixZModCls (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (hdfImpl : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := matrixZMod_16 cls a b f
    let B := gcdClsCls cls a b f
    0 < (u : ℤ) ∧ clsGcdCls cls a b f * u * b = B * a f ∧
      gcdAInProof (B * d f) u * B * d f + gcdBGcdA (B * d f) u * u = 1 ∧
      intLogHeight u ≤ intLogHeight (a f) ∧ intLogHeight (clsGcdCls cls a b f) ≤ intLogHeight (a f) ∧ intLogHeight B ≤ intLogHeight b ∧
      intLogHeight (gcdAInProof (B * d f) u) ≤ intLogHeight (a f) ∧
      intLogHeight (gcdBGcdA (B * d f) u) ≤ intLogHeight b + intLogHeight (d f) + 1 := by
  intro u B
  have hu : 0 < u := matrixZModPos_2 cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (matrixZModDvdNatAbs ha)
  have hValuedStrictBound : matrixZModCls_2 cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < gcdCls cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : clsGcdCls cls a b f * gcdCls cls a b f = matrixZModCls_2 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * gcdCls cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hClsDistinct : matrixZModCls_2 cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← hValuedStrictBound, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have hBBound_6 : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu hpmImpl => ?_)
    obtain ⟨hc, hlt, nonnegativeLeMax⟩ := clsEqNatAbs hp hpu
    change u.factorization p = _ at nonnegativeLeMax
    rw [Int.natAbs_mul] at hpmImpl
    rcases (Nat.Prime.dvd_mul hp).mp hpmImpl with hpB | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hClsDistinct) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have e3Impl := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr hClsDistinct)
        (Int.natAbs_ne_zero.mpr hb))
      have hClsEqNatAbs : (matrixZModCls_2 cls a b f).natAbs * u = (a f).natAbs := by
        rw [← hValuedStrictBound, Int.natAbs_mul, Int.natAbs_natCast]
      have hNatDegreeLeN_3 : B.natAbs * gcdCls cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 e3Impl
      rw [hClsEqNatAbs] at e1
      rw [hNatDegreeLeN_3] at e2
      have e4 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) hpB
      have e5 : min ((matrixZModCls_2 cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (gcdCls cls a b f).factorization p := e3Impl.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, hAlgebraMapNeZero, hl1Impl, hmuImpl⟩ := gcdAIdentity (mul_ne_zero hB0 hdfImpl) hu hcop
  have hAnalyticAtEqAnalyticAtWeierstrass : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ leOfDvdAbsPosLe hua ha
  refine ⟨hu', ?_, by linear_combination hbz, explicitBoundsLe hua ha,
    explicitBoundsLe ⟨gcdCls cls a b f * u, by linear_combination -hValuedStrictBound - (u : ℤ) * hA⟩ ha,
    explicitBoundsLe hBBound_6 hb, unfoldLogLeLogLe (by rw [abs_of_nonneg hAlgebraMapNeZero]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * hValuedStrictBound
  · calc intLogHeight (gcdBGcdA (B * d f) u) ≤ intLogHeight (B * d f) := unfoldLogLeLogLe hmuImpl
      _ ≤ intLogHeight B + intLogHeight (d f) := arithmeticBound _ _
      _ ≤ intLogHeight b + intLogHeight (d f) + 1 := by linarith [explicitBoundsLe hBBound_6 hb]

private theorem padicValRatLeMatrixZMod [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((matrixZMod_16 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have hvImpl : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [hvImpl]; push_cast; ring
    _ ≤ ((matrixZMod_16 cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [matrixZModEqCls, clsIdentity_7]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((matrixZMod_16 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((matrixZMod_16 cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) differentiableOnEqExp) (Finset.mem_univ _)

private theorem primesLeMatrixZMod [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, intLogHeight (matrixZMod_16 cls a b f : ℤ) := by
  have hfin f := (supportEqLog_2 (matrixZMod_16 cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((matrixZMod_16 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((matrixZMod_16 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (padicValRatLeMatrixZMod hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((matrixZMod_16 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, intLogHeight (matrixZMod_16 cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(supportEqLog_2 _).2,
            logIdentity_3 (matrixZModPos_2 cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => valueNonneg_15 _

end clsInProof_22

theorem lamLeSum {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (sumBound : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ intLogHeight (u f) ≤ intLogHeight (a f) ∧ intLogHeight (A f) ≤ intLogHeight (a f) ∧
        intLogHeight (B f) ≤ intLogHeight b ∧ intLogHeight (lam f) ≤ intLogHeight (a f) ∧ intLogHeight (mu f) ≤ intLogHeight b + intLogHeight (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, intLogHeight (u f) :=
  ⟨fun f => matrixZMod_16 cls a b f, clsGcdCls cls a b, gcdClsCls cls a b,
    fun f => gcdAInProof (gcdClsCls cls a b f * d f) (matrixZMod_16 cls a b f),
    fun f => gcdBGcdA (gcdClsCls cls a b f * d f) (matrixZMod_16 cls a b f),
    fun f => matrixZModCls d hb (sumBound f).1 (sumBound f).2 hd, fun _ _ h => isCoprimeMatrixZMod h,
    primesLeMatrixZMod hb fun f => (sumBound f).1⟩

end ExplicitBounds
