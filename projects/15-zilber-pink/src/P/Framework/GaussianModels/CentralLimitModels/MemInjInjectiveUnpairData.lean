module
public import P.Framework.GaussianModels.CentralLimitModels.CastGtNeSec

@[expose] public section

open Filter Finset
noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory

def filterInProof_33 (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem filterBound_12 (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(filterInProof_33 F (q * q')) ≤ #(filterInProof_33 F q) + #(filterInProof_33 F q') := by
  have hsub : filterInProof_33 F (q * q') ⊆ filterInProof_33 F q ∪ (filterInProof_33 F (q * q')).filter (· * q ∈ F) := by
    intro d hd
    by_cases d * q ∈ F <;> simp_all [filterInProof_33]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun a _ b _ h => mul_right_cancel₀ hq h
  simp_all [filterInProof_33, mul_assoc]

theorem filterLeDivisors {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(filterInProof_33 N.divisors p) * (n + 1) ≤ #N.divisors := by
  have key : ∀ d ∈ filterInProof_33 N.divisors p, p ^ n ∣ d ∧ ¬ d * p ∣ N ∧ d ∣ N ∧ N ≠ 0 := by
    intro d hd
    obtain ⟨hd, hdpImpl⟩ := mem_filter.1 hd
    obtain ⟨⟨m, rfl⟩, hN⟩ := Nat.mem_divisors.1 hd
    have hpmImpl : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ => hdpImpl (Nat.mem_divisors.2 ⟨⟨r, by rw [hr]; ring⟩, hN⟩)
    exact ⟨(hpmImpl.pow_left n).dvd_of_dvd_mul_right h,
      fun h' => hdpImpl (Nat.mem_divisors.2 ⟨h', hN⟩), dvd_mul_right d m, hN⟩
  have up : ∀ {a b j j' : ℕ}, p ^ j ∣ a → p ^ j' ∣ b → a / p ^ j = b / p ^ j' → j < j' → a * p ∣ b := by
    intro a b j j' ⟨x, ha⟩ ⟨y, hb⟩ e hj
    subst ha hb
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    rw [e, mul_right_comm, ← pow_succ]
    exact mul_dvd_mul_right (pow_dvd_pow p hj) _
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · simp only [mem_coe, mem_product, mem_range] at hz
    obtain ⟨hd, -, hDLeN, hN⟩ := key _ hz.1
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd ((pow_dvd_pow p (by omega)).trans hd)).trans hDLeN, hN⟩
  · obtain ⟨a, j⟩ := z
    obtain ⟨b, j'⟩ := z'
    simp only [mem_coe, mem_product, mem_range] at hz hz' e
    have hd := key _ hz.1
    have hd' := key _ hz'.1
    have hk : p ^ j ∣ a := (pow_dvd_pow p (by omega)).trans hd.1
    have hk' : p ^ j' ∣ b := (pow_dvd_pow p (by omega)).trans hd'.1
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd ((up hk hk' e hl).trans hd'.2.2.1) hd.2.1
    · rw [(Nat.div_left_inj hk hk').1 e]
    · exact absurd ((up hk' hk e.symm hl).trans hd.2.2.1) hd'.2.1

def factorialDivisors (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem oneMemFactorialDivisors (i : ℕ) : 1 ∈ factorialDivisors i :=
  Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩
theorem dPos {i d : ℕ} (h : d ∈ factorialDivisors i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem filterLeFactorialDivisors {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(filterInProof_33 (factorialDivisors i) p) * (i + 1) ≤ #(factorialDivisors i) :=
  filterLeDivisors hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

private theorem ptsLeEval {q : ℕ} (hq : q ≠ 0) :
    ∃ C m : ℕ, ∀ i ≥ m, #(filterInProof_33 (factorialDivisors i) q) * (i + 1) ≤ C * #(factorialDivisors i) := by
  induction q using induction_on_primes with
  | zero => exact absurd rfl hq
  | one => exact ⟨0, 0, fun i _ => by simp [filterInProof_33]⟩
  | prime_mul p a hp ih =>
    obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
    refine ⟨C + 1, max m p, fun i hi => ?_⟩
    have := Nat.mul_le_mul_right (i + 1) (filterBound_12 (factorialDivisors i) hp.ne_zero a)
    nlinarith [filterLeFactorialDivisors hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]

theorem filterLeFactorialDivisors_2 {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(filterInProof_33 (factorialDivisors i) q) : ℝ) ≤ δ * #(factorialDivisors i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ := ptsLeEval hq
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(filterInProof_33 (factorialDivisors i) q) : ℝ) * (i + 1) ≤ C * #(factorialDivisors i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(factorialDivisors i)])
    (by positivity : (0 : ℝ) < i + 1)

theorem oneLeFactorialDivisors {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(factorialDivisors i) := by
  filter_upwards [filterLeFactorialDivisors_2 two_ne_zero δ hδ] with i hi
  have hN : 0 < i.factorial ^ i := pow_pos (Nat.factorial_pos i) i
  have hmem : i.factorial ^ i ∈ filterInProof_33 (factorialDivisors i) 2 :=
    mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hN.ne'⟩,
    fun h' => by have := Nat.le_of_dvd hN (Nat.mem_divisors.1 h').1; omega⟩
  exact le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi

def onePointInfinite (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem unpairIff {F : Finset ℕ} {c : ℕ} : c ∈ onePointInfinite F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [onePointInfinite, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  · exact fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩

def expBound (i c : ℕ) : ℝ := 1 / √(#(factorialDivisors i) * c.unpair.1)

private theorem expBoundEqFactorialDivisors_2 (i c : ℕ) : expBound i c ^ 2 = 1 / (#(factorialDivisors i) * c.unpair.1) := by
  rw [expBound, div_pow, one_pow, Real.sq_sqrt (by positivity)]
private theorem factorialDivisorsStrictBound (i : ℕ) : (0 : ℝ) < #(factorialDivisors i) := by
  exact_mod_cast card_pos.2 ⟨1, oneMemFactorialDivisors i⟩

theorem expBoundEqFactorialDivisors (i : ℕ) {F : Finset ℕ} (hF : F ⊆ factorialDivisors i) :
    ∑ c ∈ onePointInfinite F, expBound i c ^ 2 = #F / #(factorialDivisors i) := by
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => Nat.pair z.1 z.2) ↑(F.sigma range) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h
    rfl
  rw [onePointInfinite, sum_image hinj, sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have : (a : ℝ) ≠ 0 := by exact_mod_cast (dPos (hF ha)).ne'
  have := (factorialDivisorsStrictBound i).ne'
  simp only [expBoundEqFactorialDivisors_2, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul, Nat.cast_one]
  field_simp

theorem logPos_5 {i c : ℕ} (hc : c ∈ onePointInfinite (factorialDivisors i)) : 0 < expBound i c := by
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (factorialDivisorsStrictBound i)
    (by exact_mod_cast dPos (unpairIff.1 hc).1)))

def matrixNeNatAbs (i : ℕ) : PosMoveAddData where
  s := onePointInfinite (factorialDivisors i)
  w := expBound i
  pos _ := logPos_5
  sq := by rw [expBoundEqFactorialDivisors i subset_rfl, div_self (factorialDivisorsStrictBound i).ne']

theorem filterUpwardsPowPos : PosMoveAddData.AtTopMeasureCondition matrixNeNatAbs := by
  intro ε hε
  filter_upwards [oneLeFactorialDivisors (pow_pos hε 2)] with i hi c hc
  have ha : (1 : ℝ) ≤ c.unpair.1 := by exact_mod_cast dPos (unpairIff.1 hc).1
  have hN := factorialDivisorsStrictBound i
  refine (pow_le_pow_iff_left₀ (logPos_5 hc).le hε.le two_ne_zero).1 ?_
  show expBound i c ^ 2 ≤ ε ^ 2
  rw [expBoundEqFactorialDivisors_2, div_le_iff₀ (by positivity)]
  nlinarith

structure MemInjInjectiveUnpairData (W : PosMoveAddData) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  sumMemSubmodule_2 : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem atTopInProof_8 {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, MemInjInjectiveUnpairData (matrixNeNatAbs i) q δ T e := by
  filter_upwards [filterLeFactorialDivisors_2 hq.ne' δ hδ] with i hi
  refine ⟨onePointInfinite ((factorialDivisors i).filter (· * q ∈ factorialDivisors i)),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + (z.1 : ℕ)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp_all [unpairIff, matrixNeNatAbs]
  · intro k c hc
    show Nat.pair (c.unpair.1 * q) (c.unpair.2 * q + k) ∈ onePointInfinite (factorialDivisors i)
    obtain ⟨h1, h2⟩ := unpairIff.1 hc
    have h3 := Nat.succ_mul _ q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt h2)
    rw [unpairIff, Nat.unpair_pair]
    exact ⟨(mem_filter.1 h1).2, by have := k.isLt; omega⟩
  · rintro ⟨k, c⟩ ⟨k', c'⟩ h
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
    rw [add_comm, add_comm (c'.unpair.2 * q)] at h2
    have e1 := congrArg (· % q) h2
    have e2 := congrArg (· / q) h2
    simp [Nat.add_mul_div_right _ _ hq, Nat.mod_eq_of_lt, Nat.div_eq_of_lt] at e1 e2
    refine Prod.ext (Fin.ext e1) ?_
    rw [← Nat.pair_unpair c, ← Nat.pair_unpair c', Nat.eq_of_mul_eq_mul_right hq h1, e2]
  · intro k c _
    show expBound i _ = expBound i c * (1 / √q)
    rw [expBound, expBound, Nat.unpair_pair, Nat.cast_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      one_div_mul_one_div]
  · have hsub : (matrixNeNatAbs i).s \ onePointInfinite ((factorialDivisors i).filter (· * q ∈ factorialDivisors i)) ⊆
        onePointInfinite (filterInProof_33 (factorialDivisors i) q) := by
      intro c hc
      have := mem_sdiff.1 hc
      simp only [matrixNeNatAbs, unpairIff, mem_filter, filterInProof_33] at this ⊢
      tauto
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
    exact (expBoundEqFactorialDivisors i (filter_subset _ _)).trans_le ((div_le_iff₀ (factorialDivisorsStrictBound i)).2 hi)

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
