module
public import P.DiophantineApplications.AbcStatementSettings.ArithmeticCondition2
public import P.DiophantineApplications.BoundedHeightCurvePoints.NormFinrankUnfold
public import P.DiophantineApplications.BoundedHeightCurvePoints.UnfoldVAdd2
public import P.DiophantineApplications.BoundedHeightCurvePoints.UnfoldVAdd
public import P.DiophantineApplications.BoundedHeightCurvePoints.HeightOneSpectrumSupport

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField Height IsDedekindDomain Real Module Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

private def univFilter_69 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

private lemma univFilterIdentity_5 (n : ℕ) : (univFilter_69 n).card = n.choose 2 := by
  classical
  set P := univFilter_69 n
  have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = P.card := by
    refine Finset.card_bij (fun p _ => p.swap) (by simp [P, univFilter_69]) (by simp) ?_
    intro p hp
    exact ⟨p.swap, by simpa [P, univFilter_69] using hp, by simp⟩
  have hunion : P ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [P, univFilter_69, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    omega
  have hdisj : Disjoint P (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, univFilter_69, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  have h2 : P.card * 2 = n * (n - 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, hswap, Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub, mul_one]
    omega
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel _ two_pos]

section AlgebraMapCondition_2

variable {L : Type} [Field L] {n : ℕ}

private lemma aevalLeTotalDegree_5 (v : AbsoluteValue L ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hvImpl : ∀ s t : L, v (s - t) ≤ c * max (v s) (v t)) (β : Fin n → L) {M : ℝ} (hM0Impl : 0 ≤ M)
    (hM : ∀ a, v (β a) ≤ M) :
    v ((∏ a, β a) * ∏ p ∈ univFilter_69 n, (β p.1 - β p.2)) ≤
      c ^ (univFilter_69 n).card * M ^ (n + (univFilter_69 n).card) := by
  rw [map_mul, map_prod, map_prod]
  calc (∏ a, v (β a)) * ∏ p ∈ univFilter_69 n, v (β p.1 - β p.2)
      ≤ (∏ _a : Fin n, M) * ∏ _p ∈ univFilter_69 n, c * M := by
        gcongr with a _ p _
        · exact hM a
        · exact (hvImpl _ _).trans (by gcongr; exact max_le (hM _) (hM _))
    _ = c ^ (univFilter_69 n).card * M ^ (n + (univFilter_69 n).card) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add]
        ring

private lemma powIdentity_939 (v : AbsoluteValue L ℝ) (β : Fin n → L) (Q : L) (E : ℕ) (a₀ : Fin n)
    (h₀ : ∀ a, v (β a) ≤ v (β a₀)) :
    ⨆ a, v ((Q⁻¹ • β ^ E) a) = v (Q⁻¹ * β a₀ ^ E) := by
  have : Nonempty (Fin n) := ⟨a₀⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
    gcongr
    exact h₀ a
  · exact le_ciSup_of_le (Finite.bddAbove_range _) a₀ (by simp)

end AlgebraMapCondition_2

section primeAlgebraicNumbers

variable {L : Type} [Field L] [NumberField L]

private lemma heightEqInfinitePlace {n : ℕ} (y : Fin n → L) (a₀ : Fin n) (hy : ∀ a, y a ≠ 0) :
    logHeight y = ∑ w : InfinitePlace L, (w.mult : ℝ) * log (⨆ a, w (y a)) +
      ∑ᶠ v : FinitePlace L, log (⨆ a, v (y a)) := by
  have hy0 : y ≠ 0 := fun h => hy a₀ (by simp [h])
  have hinf : ∀ w : InfinitePlace L, 0 < ⨆ a, w (y a) := fun w =>
    lt_of_lt_of_le (InfinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => w (y a)) (Finite.bddAbove_range _) a₀)
  have hfin : ∀ v : FinitePlace L, 0 < ⨆ a, v (y a) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => v (y a)) (Finite.bddAbove_range _) a₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => (pow_pos (hinf w) _).ne')
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun w _ => (pow_pos (hinf w) _).ne', log_finprod hfin]
  simp only [Real.log_pow]

private lemma logEqVAdd_5 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) :
    log (FinitePlace.mk v z) = -(vAdd v z : ℝ) * normFinrank v := by
  have hinv : FinitePlace.mk v z⁻¹ = (FinitePlace.mk v z)⁻¹ := by
    rw [FinitePlace.coe_apply, map_inv₀]; rfl
  rw [← Real.posLog_sub_posLog_inv, ← hinv, normFinrankUnfold L v z hz,
    normFinrankUnfold L v z⁻¹ (inv_ne_zero hz), unfoldVAdd_2 L v z]
  push_cast
  rw [neg_neg]
  rcases le_total 0 (vAdd v z : ℝ) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

private lemma normFinrankPos (v : HeightOneSpectrum (𝓞 L)) : 0 < normFinrank v :=
  Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)

private lemma vAddIdentity_3 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) (e : ℕ) :
    vAdd v (z ^ e) = e * vAdd v z := by
  induction e with
  | zero => simp [vAdd]
  | succ e ih => rw [pow_succ, unfoldVAdd L v _ _ (pow_ne_zero _ hz) hz, ih]; push_cast; ring

end primeAlgebraicNumbers

section Local

variable {L : Type} [Field L] [NumberField L] {n : ℕ}

private lemma vAddIdentity_36 [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (hQeq : Q = (∏ a, β a) * ∏ p ∈ univFilter_69 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (univFilter_69 n).card) (v : HeightOneSpectrum (𝓞 L)) :
    ∃ a₀, (∀ a, vAdd v (β a₀) ≤ vAdd v (β a)) ∧
      log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) =
        ((vAdd v Q - E * vAdd v (β a₀) : ℤ) : ℝ) * normFinrank v ∧
      0 ≤ log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) := by
  set V := (FinitePlace.mk v).val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) :=
    powIdentity_939 V β Q E a₀ ha₀
  have hy : Q⁻¹ * β a₀ ^ E ≠ 0 := mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀))
  refine ⟨a₀, fun a => ?_, ?_, ?_⟩
  · have h := Real.log_le_log (FinitePlace.pos_iff.2 (hβ a)) (ha₀ a)
    change log (FinitePlace.mk v (β a)) ≤ log (FinitePlace.mk v (β a₀)) at h
    rw [logEqVAdd_5 v (hβ a), logEqVAdd_5 v (hβ a₀)] at h
    have h' : (vAdd v (β a₀) : ℝ) ≤ vAdd v (β a) := by nlinarith [normFinrankPos v]
    exact_mod_cast h'
  · rw [hsup]
    change log (FinitePlace.mk v (Q⁻¹ * β a₀ ^ E)) = _
    rw [logEqVAdd_5 v hy, unfoldVAdd L v _ _ (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀)), unfoldVAdd_2 L v Q,
      vAddIdentity_3 v (hβ a₀)]
    push_cast
    ring
  · rw [hsup]
    have hvImpl : ∀ s t : L, V (s - t) ≤ 1 * max (V s) (V t) := fun s t => by
      rw [one_mul, sub_eq_add_neg]
      have h := FinitePlace.add_le (FinitePlace.mk v) s (-t)
      simpa only [FinitePlace.coe_apply, map_neg_eq_map] using h
    have hleInProof := aevalLeTotalDegree_5 V zero_le_one hvImpl β (V.nonneg _) ha₀
    rw [← hQeq, one_pow, one_mul, ← hE] at hleInProof
    have hQPos : 0 < V Q := V.pos hQ
    apply Real.log_nonneg
    rw [map_mul, map_inv₀, map_pow, inv_mul_eq_div, le_div_iff₀ hQPos, one_mul]
    exact hleInProof

omit [NumberField L] in
private lemma univFilterLeLog [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (hQeq : Q = (∏ a, β a) * ∏ p ∈ univFilter_69 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (univFilter_69 n).card) (w : InfinitePlace L) :
    -((univFilter_69 n).card * log 2) ≤ log (⨆ a, w ((Q⁻¹ • β ^ E) a)) := by
  set V := w.val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, w ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) := powIdentity_939 V β Q E a₀ ha₀
  have hvImpl : ∀ s t : L, V (s - t) ≤ 2 * max (V s) (V t) := fun s t => by
    rw [sub_eq_add_neg]
    have h := V.add_le s (-t)
    rw [V.map_neg] at h
    linarith [le_max_left (V s) (V t), le_max_right (V s) (V t)]
  have hleInProof := aevalLeTotalDegree_5 V zero_le_two hvImpl β (V.nonneg _) ha₀
  rw [← hQeq, ← hE] at hleInProof
  have hQPos : 0 < V Q := V.pos hQ
  have hM : 0 < V (β a₀) := V.pos (hβ a₀)
  have differentiableOnEqExp := Real.log_le_log hQPos hleInProof
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at differentiableOnEqExp
  rw [hsup, map_mul, map_inv₀, map_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_pow]
  linarith

end Local

private lemma aevalIdentityIdentity_144 {L : Type} [Field L] {k : ℕ} (ρ : Fin (k + 1) → L) (x : L) :
    aevalIdentityUniv ρ x = (∏ a, (x - aevalIdentity_13 ρ a)⁻¹) *
      ∏ p ∈ univFilter_69 (k + 2), ((x - aevalIdentity_13 ρ p.1)⁻¹ - (x - aevalIdentity_13 ρ p.2)⁻¹) := rfl

private lemma finrankEqMul (k : ℕ) : k + 2 + (univFilter_69 (k + 2)).card = (k + 3).choose 2 := by
  rw [univFilterIdentity_5, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]

theorem aevalIdentityUnivFilter : NumberFieldHeightOneSpectrum_94 := by
  intro L _ _ k ρ x T w hρ hx hw
  set β : Fin (k + 2) → L := fun a => (x - aevalIdentity_13 ρ a)⁻¹
  set Q := aevalIdentityUniv ρ x
  set P := (univFilter_69 (k + 2)).card with hPdef
  set E := k + 2 + P
  have hβ : ∀ a, β a ≠ 0 := fun a =>
    inv_ne_zero fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) h)
  have hQeq : Q = (∏ a, β a) * ∏ p ∈ univFilter_69 (k + 2), (β p.1 - β p.2) := aevalIdentityIdentity_144 ρ x
  have hQ : Q ≠ 0 := by
    rw [hQeq]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hβ a)
      (Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_)
    exact (Finset.mem_filter.1 hp).2.ne (hρ.2 (sub_right_injective (inv_injective h)))
  set y : Fin (k + 2) → L := Q⁻¹ • β ^ E with hydef
  have hy : ∀ a, y a ≠ 0 := fun a => by
    simp only [y, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a))
  set D : HeightOneSpectrum (𝓞 L) → ℝ := fun v => log (⨆ a, FinitePlace.mk v (y a))
  have hH : logHeight y = E * logHeightAevalIdentity ρ x := by
    rw [hydef, logHeight_smul_eq_logHeight _ (inv_ne_zero hQ), logHeight_pow]
    rfl
  have hsum : logHeight y = ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) + ∑ᶠ v, D v := by
    rw [heightEqInfinitePlace y 0 hy]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => log (⨆ a, v (y a)))).symm
  have hExpBound_8 : -(P * log 2) * finrank ℚ L ≤
      ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (univFilterLeLog β hβ hQ hQeq rfl v) (Nat.cast_nonneg _)
  have hloc := fun v => vAddIdentity_36 β hβ hQ hQeq (E := E) rfl v
  have hD0 : ∀ v, 0 ≤ D v := fun v => (hloc v).choose_spec.2.2
  have hDw : ∀ v ∈ T, (w v : ℝ) * normFinrank v ≤ D v := by
    intro v hvImpl
    obtain ⟨a₀, hminImpl, hvalImpl, -⟩ := hloc v
    have hwv := hw v hvImpl (vAdd v (β a₀)) hminImpl
    rw [← finrankEqMul k] at hwv
    change log (⨆ a, FinitePlace.mk v (y a)) ≥ _
    rw [hvalImpl]
    refine mul_le_mul_of_nonneg_right ?_ (normFinrankPos v).le
    exact_mod_cast hwv
  have hSubmoduleIdentity_43 : (Function.support D).Finite := by
    refine ((heightOneSpectrumSupport L Q hQ).union
      (Set.finite_iUnion fun a => heightOneSpectrumSupport L (β a) (hβ a))).subset fun v hvImpl => ?_
    obtain ⟨a₀, -, hvalImpl, -⟩ := hloc v
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at hnot
    apply hvImpl
    change log (⨆ a, FinitePlace.mk v (y a)) = 0
    rw [hvalImpl, hnot.1, hnot.2 a₀]
    simp
  have hT : ∑ᶠ v ∈ T, (w v : ℝ) * normFinrank v ≤ ∑ᶠ v, D v := by
    rw [finsum_mem_def]
    refine finsum_le_finsum (hSubmoduleIdentity_43.subset fun v hvImpl => ?_) hSubmoduleIdentity_43 fun v => ?_
    · by_cases hvT : v ∈ T
      · rw [Function.mem_support, Set.indicator_of_mem hvT] at hvImpl
        have h0 : 0 ≤ (w v : ℝ) * normFinrank v := mul_nonneg (Nat.cast_nonneg _) (normFinrankPos v).le
        exact ((lt_of_le_of_ne h0 (Ne.symm hvImpl)).trans_le (hDw v hvT)).ne'
      · exact absurd (Set.indicator_of_notMem hvT _) hvImpl
    · by_cases hvT : v ∈ T
      · rw [Set.indicator_of_mem hvT]
        exact hDw v hvT
      · rw [Set.indicator_of_notMem hvT]
        exact hD0 v
  have hdegImpl : ((k + 3).choose 2 : ℝ) = E := by rw [← finrankEqMul k]
  have hP : ((k + 2).choose 2 : ℝ) = P := by rw [hPdef, univFilterIdentity_5]
  rw [hdegImpl, hP]
  linarith

end Arithmetic.SuperellipticCurves
