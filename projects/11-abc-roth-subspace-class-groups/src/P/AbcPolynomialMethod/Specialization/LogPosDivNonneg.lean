import P.AbcPolynomialMethod.NumberFieldAbcTriples.LogPos

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open NumberField Module _root_.AbcStatement

section Substitution

variable {γ α R : Type} [CommRing R]

private lemma mvPolynomialIdentity_157 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  simp [specialize]

private lemma addIdentity_571 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  simp [specialize]

private lemma mvPolynomialIdentity_185 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  simp [specialize]

private lemma mvPolynomialIdentity_217 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  simp [specialize]

private lemma mvPolynomialLeOne_2 (l : α) :
    (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans (by simp)

end Substitution

section integersInProof

variable {F : Type} [Field F] [NumberField F]

private lemma mulBoundInProof_99 (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    Arithmetic.modularFormCard.varLocalHeight (k : 𝓞 F) ≤ (⌈Arithmetic.intLogHeight k⌉₊ : ℝ) * L := by
  rw [AbsNormFinrankPosTheory.arithmeticEqLog]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma addBound_274 {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : Arithmetic.modularFormCard.varLocalHeight A ≤ N₁ * L)
    (h₂ : Arithmetic.modularFormCard.varLocalHeight B ≤ N₂ * L) (hL : 1 ≤ L) :
    Arithmetic.modularFormCard.varLocalHeight (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  have h₁' : 0 ≤ (N₁ : ℝ) * L := by positivity
  have h₂' : 0 ≤ (N₂ : ℝ) * L := by positivity
  refine (AbsNormFinrankPosTheory.addLeMax_5 A B).trans ?_
  push_cast
  linarith [max_le_add_of_nonneg h₁' h₂', max_le_max h₁ h₂]

private lemma mulLeAdd_30 {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : Arithmetic.modularFormCard.varLocalHeight A ≤ N * L)
    (h₂ : Arithmetic.modularFormCard.varLocalHeight B ≤ L) :
    Arithmetic.modularFormCard.varLocalHeight (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (AbsNormFinrankPosTheory.mulLeAdd_3 A B).trans ?_
  push_cast
  linarith

end integersInProof

theorem finrankOneLeCast : NumberFieldIdealCondition_4 := by
  intro F _ _ I hI t ht
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hd1Impl : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hN1 : 1 ≤ Ideal.absNorm I :=
    Nat.one_le_iff_ne_zero.mpr fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hNpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hN1
  set D := ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) with hD
  set s := D / d with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hds : d * s = D := by rw [hs]; field_simp
  have hprodImpl : (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (t w - s) ^ w.mult := by
    have e : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - s) = Real.log (Ideal.absNorm I) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, hds, hD]
      ring
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, e, Real.exp_log hNpos, le_refl]
  obtain ⟨u, hIntegerIdentity_2, hu0, hubImpl⟩ := uNeInfinitePlace_3 I hI _ (fun w => Real.exp_pos _) hprodImpl
  have hValuationEqZeroLtIff_2 : ∀ w : InfinitePlace F, 0 < w (u : F) :=
    fun w => InfinitePlace.pos_iff.mpr (by exact_mod_cast hu0)
  have hupImpl : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ Arithmetic.modularFormCard.logDiscr F + (t w - s) :=
      fun w => by
    simpa [Real.log_mul, Real.log_exp] using Real.log_le_log (hValuationEqZeroLtIff_2 w) (hubImpl w)
  have hnorm :
      Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * Real.log (w (u : F)) := by
    rw [← normEqInfinitePlace_2 u hu0, ← logIdentity_3 hN1]
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 hIntegerIdentity_2)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hu0)) hdvd
    refine unfoldLogLeLogLe ?_
    rw [Int.cast_natCast, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hle
  set X : ℕ := ⌈Real.exp s⌉₊ with hX
  have hy1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have hExpEqLeCeil : Real.exp s ≤ X := Nat.le_ceil _
  have hXPos : (0 : ℝ) < X := by linarith
  have hLogEqLogLeLog_23 : s ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) hExpEqLeCeil
  have hLogEqBy_158 : Real.log X ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos s).le
    have := Real.log_le_log hXPos (show (X : ℝ) ≤ 2 * Real.exp s by linarith)
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have hLogEqBy_18 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := fun w => by
    rw [show (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * u by push_cast; ring, map_mul,
      InfinitePlace.map_natCast, Real.log_mul hXPos.ne' (hValuationEqZeroLtIff_2 w).ne']
  set e : InfinitePlace F → ℝ := fun w => Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w with he
  set A := Arithmetic.modularFormCard.logDiscr F + Real.log 2
  have hA : A ≤ 2 * Arithmetic.modularFormCard.logDiscr F := by linarith [Real.log_two_lt_d9, oneBound_5 (F := F)]
  have hA0Impl : 0 ≤ A := by linarith [Real.log_nonneg one_le_two, oneBound_5 (F := F)]
  have germInProof_15 : ∀ w, e w ≤ A := fun w => by
    simp only [he, hLogEqBy_18]
    linarith [hupImpl w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    simp only [he, hLogEqBy_18, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hmult]
    nlinarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_23 (by linarith : (0 : ℝ) ≤ d)]
  have hlowImpl : ∀ w, -(d * A) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v)
      (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤ ∑ v : InfinitePlace F, v.mult * A :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (germInProof_15 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) hA0Impl)
    rw [← Finset.sum_mul, hmult] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    rcases le_or_gt 0 (e w) with hIsIntegralIdentity_3 | hIsIntegralIdentity_3
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hA0Impl]
    · nlinarith
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ hIntegerIdentity_2, mul_ne_zero ?_ hu0, fun w => ?_⟩
  · exact_mod_cast hXPos.ne'
  rw [abs_le]
  constructor <;> nlinarith [hlowImpl w, germInProof_15 w]

theorem arithmeticLeMul (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) :
    ∃ N : ℕ, (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
        (∀ g, Arithmetic.modularFormCard.varLocalHeight (c g) ≤ L) →
        (∀ a, Arithmetic.modularFormCard.varLocalHeight ((specialize c f).coeff a) ≤ N * L) ∧
          ∀ x : α → 𝓞 F, (∀ l, Arithmetic.modularFormCard.varLocalHeight (x l) ≤ L) →
            Arithmetic.modularFormCard.varLocalHeight (mvPolynomialInProof_13 c x f) ≤ N * L := by
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈Arithmetic.intLogHeight k⌉₊, fun R _ c => ?_, fun F _ _ c L hL _ => ⟨fun a => ?_, ?_⟩⟩
    · rw [mvPolynomialIdentity_157, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [mvPolynomialIdentity_157, MvPolynomial.coeff_C]
      split_ifs
      · exact mulBoundInProof_99 k hL
      · rw [valueEqZero_33]
        positivity
    · simpa [mvPolynomialInProof_13] using fun _ _ => mulBoundInProof_99 (F := F) k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rw [addIdentity_571]
      have := hd₁ R c
      have := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · rw [addIdentity_571, AddMonoidAlgebra.coeff_add]
      exact addBound_274 ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
    · rw [map_add]
      exact addBound_274 ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    refine ⟨N + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rcases i with g | l
      · rw [mvPolynomialIdentity_185]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        exact Nat.le_succ_of_le (hd R c)
      · rw [mvPolynomialIdentity_217]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (hd R c) (mvPolynomialLeOne_2 l))
    · rcases i with g | l
      · rw [mvPolynomialIdentity_185, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
        exact mulLeAdd_30 ((hs F c L hL hc).1 a) (hc g)
      · rw [mvPolynomialIdentity_217, MvPolynomial.coeff_mul_X']
        split_ifs
        · refine ((hs F c L hL hc).1 _).trans ?_
          push_cast
          linarith
        · rw [valueEqZero_33]
          positivity
    · rw [map_mul]
      rcases i with g | l
      · simpa [mvPolynomialInProof_13] using mulLeAdd_30 ((hs F c L hL hc).2 x hx) (hc g)
      · simpa [mvPolynomialInProof_13] using mulLeAdd_30 ((hs F c L hL hc).2 x hx) (hx l)

theorem logPosDivNonneg : NumberFieldLogCondition_13 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy differentiableOnEqExp hw using fun i => logPos_9 (x i)
  choose y₀ hy₀ using hy
  set H := ∑ i, ht (x i)
  have hFinrankIdentity : ∀ i, 0 ≤ ht (x i) :=
    fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ H :=
    fun i => Finset.single_le_sum (fun j _ => hFinrankIdentity j) (Finset.mem_univ i)
  have hNpos : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have hLogBound_38 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * H := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => differentiableOnEqExp i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := fun i => by
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, hNpos, hLogBound_38,
    fun i => ⟨hyx i, ?_⟩⟩
  have isIntegralInProof_187 : 0 ≤ 2 * finrank ℚ F * H := by
    have : 0 ≤ H := Finset.sum_nonneg fun j _ => hFinrankIdentity j
    positivity
  rw [infinitePlaceIff _ isIntegralInProof_187]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have hExpEqLtOfLtOfLe : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * H) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast hNpos)).1 hLogBound_38
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * H) := by
    have h := (hw i w).trans (mul_le_mul_of_nonneg_left (hH i) (Nat.cast_nonneg _))
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * H) * Real.exp (finrank ℚ F * H) :=
        mul_le_mul hExpEqLtOfLtOfLe hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * finrank ℚ F * H) := by rw [← Real.exp_add]; ring_nf

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
