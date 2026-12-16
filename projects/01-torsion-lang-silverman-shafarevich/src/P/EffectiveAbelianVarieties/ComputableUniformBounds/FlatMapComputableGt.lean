import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.NumberFieldDimCondition6Mono
import P.EffectiveAbelianVarieties.ComputableUniformBounds.RootInfinitePlace
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable

namespace ExplicitAbelianVarieties

open NumberField Height Matrix Module GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

theorem MatrixRootIntermediateFieldData.expEqLogHeight (z : MatrixRootIntermediateFieldData g M K) (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) :
    ∃ (y : _ → K) (κ : ℂ), expInProof_5 z.Ω = κ • (z.i ∘ y) ∧ logHeight y ≤ logHeight z.y := by
  obtain ⟨x, ⟨κ, -, hκ⟩, hx⟩ := rootInfinitePlace g 8 M K z M₀ h8Impl 0
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨j, rfl⟩ := h8Impl
  have j₀ : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have e : z.i (ζ ^ j ^ 2) = Complex.exp (π * Complex.I / 64) := by
    rw [map_pow, hζ, ex, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  generalize ζ ^ j ^ 2 = η at e
  have one : η ^ 128 = 1 := z.i.injective (by
    rw [map_pow, e, map_one, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  refine ⟨fun c => η ^ (∑ i, (c.1 i * c.2 i : ℕ)) * x c, κ, funext fun c => ?_,
    (logHeightIdentity_2 fun v c => ?_).trans_le hx⟩
  · have t : nNeValuation (ν := Fin g) (8 * j) 0 = 0 := by ext <;> simp [nNeValuation, weierstrassPIdentity]
    rw [Pi.smul_apply, Function.comp_apply, map_mul, map_pow, e, smul_eq_mul, mul_left_comm,
      show κ * z.i (x c) = _ from (congrFun hκ c).symm, t, ← Complex.exp_nat_mul]
    simp only [valuationIdentity_4, fieldIdentity, of_apply, supportMemIdeal, sym, zero_add, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ex, Option.elim, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← tsum_mul_left, expInProof_5]
    refine tsum_congr fun l => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [mvPolynomialEqAeval, dotProduct_add]
    push_cast
    rw [mul_add, mul_add, add_left_comm]
    congr 1
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [ofRealIdentity]; push_cast; ring
  · have : v η = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 128) (by decide)).1 (by
      rw [← v.map_pow, one, v.map_one])
    simp [this]

theorem normLeMulHeight_2 (φ : K →+* ℂ) (z : K) : ‖φ z‖ ≤ mulHeight₁ z := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have h1 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace K, max (v z) 1 := one_le_finprod fun v => le_max_right _ _
  have h2 : ‖φ z‖ ≤ ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult := by
    calc ‖φ z‖ = InfinitePlace.mk φ z := (InfinitePlace.apply φ z).symm
      _ ≤ max (InfinitePlace.mk φ z) 1 := le_max_left _ _
      _ ≤ max (InfinitePlace.mk φ z) 1 ^ (InfinitePlace.mk φ).mult :=
          le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_ne_zero)
      _ ≤ _ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
        refine le_mul_of_one_le_right (by positivity) ?_
        exact Finset.prod_induction _ (fun a => (1 : ℝ) ≤ a)
          (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          fun v _ => one_le_pow₀ (le_max_right _ _)
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

def flatMapComputableGt (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (AlgebraicNumberSetting.PrImpl.computableGt_9 b).map (· :: l))^[k] [[]]

theorem lMembership_6 {b : ℕ} {l : List ℤ} (h : ∀ a ∈ l, a.natAbs ≤ b) : l ∈ flatMapComputableGt b l.length := by
  induction l with
  | nil => exact .head _
  | cons a l ih =>
    rw [flatMapComputableGt, List.length_cons, Function.iterate_succ_apply']
    have := h a (.head _)
    exact List.mem_flatMap.2 ⟨l, ih fun c m => h c (.tail _ m), List.mem_map.2 ⟨a, List.mem_map.2
      ⟨(a + b).toNat, List.mem_range.2 (by omega), by omega⟩, rfl⟩⟩

theorem computableGtPow_2 : Computable fun H => flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1) := by
  have step : Computable fun x : (ℕ × ℕ) × List (List ℤ) =>
      x.2.flatMap fun l => (AlgebraicNumberSetting.PrImpl.computableGt_9 x.1.1).map (· :: l) := by fun_prop
  have two : Computable₂ flatMapComputableGt := AlgebraicNumberSetting.affineHeightIdeal.iterate step .snd (.const _)
  exact two.comp (by fun_prop) .succ

theorem rangeBound_3 (f : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) : f i ≤ ((List.range (k + 1)).map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h)))

theorem ofFnEqSum {k : ℕ} (a : Fin k → ℤ) (x : ℂ) :
    (List.ofFn a).foldr (fun (a : ℤ) s => a + x * s) 0 = ∑ i, a i * x ^ i.1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Fin.sum_univ_succ, ih, Finset.mul_sum, pow_succ', mul_left_comm]

theorem foldrEqZero (i : K →+* ℂ) {x : K} (hd : finrank ℚ K ≤ H) (hx : mulHeight₁ x ≤ H) :
    ∃ l ∈ flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1), (∃ a ∈ l, a ≠ 0) ∧
      l.foldr (fun (a : ℤ) s => a + i x * s) 0 = 0 := by
  obtain ⟨d, d₀, memPowIdealOfVarsIff, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨List.ofFn fun j : Fin (H + 1) => (minpoly ℤ (d * x)).coeff j * d ^ j.1, ?_, ⟨_, List.mem_ofFn.2
    ⟨⟨_, Nat.lt_succ_of_le deg⟩, rfl⟩, by simp [(minpoly.monic int).coeff_natDegree, d₀]⟩, ?_⟩
  · refine (List.length_ofFn ▸ lMembership_6 (List.forall_mem_ofFn_iff.2 fun j => ?_) :)
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (memPowIdealOfVarsIff.trans hx) ((normLeMulHeight_2 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (memPowIdealOfVarsIff.trans hx) _).trans (pow_le_pow_right₀ H₁ j.is_le)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have e := congrArg i (minpoly.aeval ℤ (d * x))
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range, map_sum, map_zero] at e
    rw [ofFnEqSum, ← e]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_pow, mul_assoc]

theorem mulHeightBoundInProof {ι : Type} [Finite ι] (y : ι → K) (c c' : ι) : mulHeight₁ (y c / y c') ≤ mulHeight y := by
  refine (mulHeight₁_div_eq_mulHeight _ _).trans_le (le_of_eq_of_le (congrArg _ ?_) (mulHeight_comp_le ![c, c'] y))
  ext j
  fin_cases j <;> rfl

theorem NumberFieldExpCondition_3.polynomialMvPolynomial_10 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : NumberFieldExpCondition_3 H Ω) :
    FoldrExpCondition (flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)) Ω := fun c c' => by
  obtain ⟨L, _, i, y, κ, e, hd, hy⟩ := h
  rcases eq_or_ne κ 0 with rfl | infinitePlaceInProof
  · simpa [e] using foldrEqZero i (x := 0) hd (mulHeight₁_zero.trans_le ((one_le_mulHeight y).trans hy))
  have := foldrEqZero i hd ((mulHeightBoundInProof y c c').trans hy)
  simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinitePlaceInProof, Function.comp_apply] using this

theorem unionEqNumberField (K : snocLast) [NumberField K] (n : ℕ) : ∃ S : Finset (MatrixSubmoduleArithmeticAction K),
    (∀ w ∉ S, ∀ E : RankMatrixCondition w, n < E.p) ∧ ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * n.factorial := by
  have ne : Ideal.span {(n.factorial : 𝓞 K)} ≠ 0 := by simp [Nat.factorial_ne_zero]
  refine ⟨(Ideal.finite_factors ne).toFinset, fun w hw E => not_le.1 fun c => hw ?_, ?_⟩
  · refine (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 (w.asIdeal.mem_of_dvd
      (Nat.cast_dvd_cast (E.prime.out.dvd_factorial.2 c)) ((E.above _).2 ?_)))
    have : E.e (((E.p : 𝓞 K) : K) : AlgebraicNumbers) = algebraMap ℚ_[E.p] _ E.p := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hNeInProof (w : MatrixSubmoduleArithmeticAction K) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd := _root_.map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime (t := (Ideal.finite_factors ne).toFinset)
    (fun v _ w _ c => v.isCoprime_of_ne w c) fun w => (Ideal.finite_factors ne).mem_toFinset.1)
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (hNeInProof w), ← Nat.cast_prod]
  refine (log_le_log (Nat.cast_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ => hNeInProof w).bot_lt)
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) hd))).trans ?_
  rw [Nat.cast_pow, log_pow]
  gcongr
  exact log_le_self (Nat.cast_nonneg _)

theorem dLeFactorial {D : ℕ} {s : ℝ} (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (hs : s ≤ finrank ℚ K * n.factorial) : D ≤ D * (n * n.factorial + n + 1) ∧
      D * (s + log |(discr K : ℝ)| + 1) ≤ (D * (n * n.factorial + n + 1) : ℕ) := by
  refine ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _), ?_⟩
  push_cast
  gcongr
  · exact hs.trans (by gcongr; exact hK.1)
  · rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hK.2)

theorem mulHeightLePow {ι : Type} [Finite ι] {y : ι → K} (h : logHeight y ≤ H) : mulHeight y ≤ (3 ^ H : ℕ) := by
  rw [← exp_log (mulHeight_pos y), ← logHeight_eq_log_mulHeight, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _)
  rwa [exp_one_pow, exp_le_exp]

theorem MatrixRootIntermediateFieldData.ltPowSelf {L : snocLast} [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0) (h8Impl : 8 ∣ M)
    (hL : finrank ℚ L ≤ H) (h : logHeight z.y ≤ H) : NumberFieldExpCondition_3 (3 ^ H) z.Ω :=
  have ⟨y, κ, e, hy⟩ := z.expEqLogHeight M₀ h8Impl
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (Nat.lt_pow_self (by decide)).le, mulHeightLePow (hy.trans h)⟩

theorem computableFactorial_31 {P : ℕ → ℕ → Prop} {D : ℕ → ℕ} (hD : Computable D)
    (h : ∀ g d n, P g d → g ≤ n → d ≤ n → ∃ M ≠ 0, 8 ∣ M ∧ ∃ d', d ≤ d' ∧ NumberFieldDimCondition_6 g M d' (D n) (D n)) :
    ComputableNumberFieldCondition_12 P := by
  have hH : Computable fun n => 3 ^ (D n * (n * n.factorial + n + 1)) := by fun_prop
  refine ⟨_, _, hH, computableGtPow_2.comp hH, fun n K _ A σ U t u p hK hA good x => ?_⟩
  obtain ⟨M, M₀, h8Impl, d, hd, k⟩ := h _ _ n p hA hK.1
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  obtain ⟨L, _, z, N, Q, deg, q, q', weierstrassPIdentity, ht⟩ := k K A S σ U t u hd rfl
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x
  have low := z.ltPowSelf M₀ h8Impl (deg.trans (dLeFactorial hK size).1) (ht.trans (dLeFactorial hK size).2)
  exact ⟨_, N, Q, z.pNeEval, q, q', weierstrassPIdentity, low, low.polynomialMvPolynomial_10⟩

theorem existsComputableNumberField_2 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : ComputableCondition_13) (hM : Computable M)
    (hC : Computable₂ C) (h : ComputableCondition_2 M C) : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (n : ℕ) (K : snocLast) [NumberField K]
      (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ Pt A σ)
      (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
      (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) → OpensSurjSurjectiveData (U := U) t u → subringMvPolynomial Ω → N.det ≠ 0 →
      (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
      (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
      ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (dim A) (M (dim A)) L), z.Ω = Ω ∧ finrank ℚ L ≤ H n ∧
        logHeight z.y ≤ H n := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (g + M g + n + n.factorial) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.2 + M x.2 + x.1 + x.1.factorial)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => rangeBound_3 _⟩
  obtain ⟨T, hT, a⟩ : ∃ T : ℕ → ℕ, Computable T ∧ ∀ n, ∀ g ≤ n, E (n, g) * B (n, g) + E (n, g) ≤ T n :=
    ⟨fun n => ((List.range (n + 1)).map fun g => E (n, g) * B (n, g) + E (n, g)).sum, by fun_prop,
      fun n _ => rangeBound_3 fun g => E (n, g) * B (n, g) + E (n, g)⟩
  refine ⟨fun n => T n * (n * n.factorial + n + 1), by fun_prop, fun n K _ A σ U t u Ω N hK hA good x s d k k' => ?_⟩
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  obtain ⟨M₀, h8Impl, θ⟩ := h (dim A)
  obtain ⟨L, _, z, rfl, deg, ht⟩ := p _ _ n _ _ _ M₀ h8Impl n.factorial_ne_zero θ (e n _ ▸ b (n, dim A)) K A S σ U t u Ω N
    hK.1 rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) x s d k k'
  rw [← e] at deg ht
  have : 0 ≤ log |(discr K : ℝ)| := (log_intCast_nonneg _).trans_eq (log_abs _).symm
  exact ⟨L, ‹_›, z, rfl, (deg.trans (le_add_self.trans (a n _ hA))).trans (dLeFactorial hK size).1,
    (ht.trans (by gcongr; exact le_self_add.trans (a n _ hA))).trans (dLeFactorial hK size).2⟩

theorem replaceComputable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : ComputableCondition_13) (hM : Computable M)
    (hC : Computable₂ C) (h : ComputableCondition_2 M C) : ComputableNumberFieldCondition_9 := by
  obtain ⟨H, hH, k⟩ := existsComputableNumberField_2 p hM hC h
  replace hH : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, hH, computableGtPow_2.comp hH, fun n K _ A σ U t u Ω N a b c d e f g i => ?_⟩
  obtain ⟨L, _, z, rfl, deg, ht⟩ := k n K A σ U t u Ω N a b c d e f g i
  have low := z.ltPowSelf (h _).1 (h _).2.1 deg ht
  exact ⟨low, low.polynomialMvPolynomial_10⟩

theorem computableCondition_24 : ComputableCondition_96 := by
  refine ⟨fun h g d => ?_, fun ⟨M, D, _, hD, h⟩ => ?_, fun _ _ => replaceComputable⟩
  · obtain ⟨M, M₀, h8Impl, k⟩ := h g
    obtain ⟨D, A, k⟩ := k d
    exact computableFactorial_31 (.const (D + A)) fun _ _ _ p _ _ =>
      ⟨M, M₀, h8Impl, d, p.2, p.1 ▸ k.mono le_self_add le_add_self⟩
  refine computableFactorial_31 (D := fun n => ((List.range (n + 1)).map (D · n)).sum) (AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map
    (by fun_prop) (hD.comp .snd .fst))) fun g d n _ hg hd => ⟨_, (h g).1, (h g).2.1, n, hd, ?_⟩
  exact ((h g).2.2 n).mono (rangeBound_3 (D · n) hg) (rangeBound_3 (D · n) hg)

end ExplicitAbelianVarieties
