import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private theorem houseBound (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem houseLeR {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem logBound_46 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : varLocalHeight x ≤ c := by
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (houseLeR h)

private theorem expBound_98 {x : 𝓞 F} {c : ℝ} (h : varLocalHeight x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold varLocalHeight at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (houseBound v _).trans ((le_max_right _ _).trans h)

private theorem asIdealPowNeZero (hT : KaehlerDifferentialCondition) (hL : NumberFieldHeightOneSpectrum_11) {x : 𝓞 F} (hx : x ∈ idealInProof_15 F) :
    RedBaseCondition 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have hvImpl : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hvImpl)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx

private theorem discrBound : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this

private theorem idealLeDiscr : (Ideal.absNorm (idealInProof_15 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have hNeInProof : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hradImpl : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hNeInProof) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (idealInProof_15 F) ≤ (discr F).natAbs ^ 2 := by
    rw [idealInProof_15, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ hradImpl
  calc (Ideal.absNorm (idealInProof_15 F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl

private theorem botDistinct_2 : idealInProof_15 F ≠ ⊥ := by
  intro h
  have := idealLeDiscr (F := F)
  have h0 : Ideal.absNorm (idealInProof_15 F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h

private theorem logBound {θ : ℝ} (hθ : logFinrank_4 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExp F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd1Impl
  have hR : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg discrBound) hd.le
  have hc : Real.log (3 * finrankExp F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
    unfold finrankExp
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_exp]
    push_cast; ring
  have h6Impl : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have differentiableOnEqExp : Real.log |(discr F : ℝ)| = finrank ℚ F * cfInProof F := by
    unfold cfInProof; field_simp
  unfold logFinrank_4 at hθ
  push_cast at hθ
  have key : 3 * cfInProof F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, differentiableOnEqExp]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

private theorem cardBound_30 (hB : NumberFieldFractionalIdealCondition) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExp F) ≤
      ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ idealInProof_15 F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  have h3μ : (0 : ℝ) < 3 * finrankExp F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExp F) with hXIdentity_2
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hprodImpl : ((Ideal.absNorm (idealInProof_15 F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExp F) := by
      simp only [hXIdentity_2, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    push_cast
    calc (Ideal.absNorm (idealInProof_15 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := idealLeDiscr
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le discrBound) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((idealInProof_15 F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 botDistinct_2) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact hprodImpl)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have hvImpl := hw v
    have e1 : finrankExp F * N v = T v / 3 := by simp only [hXIdentity_2]; field_simp
    have e2 : 3 * finrankExp F * N v = T v := by simp only [hXIdentity_2]; field_simp
    exact ⟨e1 ▸ hvImpl.1, e2 ▸ hvImpl.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem valueNeZero_116 {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx

private theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (valueNeZero_116 hx)

private theorem cBound_14 {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : varLocalHeight x ≤ c :=
  logBound_46 hc fun v => (Real.log_le_iff_le_exp (valuePos_54 hx v)).1 (h v)

private theorem logIdentity_125 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (valuePos_54 hx v).ne' (valuePos_54 hy v).ne']

private theorem logIdentity_126 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem logBound_396 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

private theorem expBoundEqAdd (r : ℕ) (j : Fin 3) : FrameTopSideSideData.expBound (.inr j : FrameTopSideSideData r) = ![1, 2, r + 2, 7, 7] := rfl

private theorem inlEqAdd (r : ℕ) (j : Fin 3) :
    FrameTopSideSideData.inlInProof_13 (.inr j : FrameTopSideSideData r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl

private theorem aevalEqPow (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (elimValueValue a b t) (FrameTopSideSideData.natDegreeIdentity (.inr j : FrameTopSideSideData r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (elimValueValue a b t) (FrameTopSideSideData.hNeBoundedDegree (.inr j : FrameTopSideSideData r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [FrameTopSideSideData.natDegreeIdentity, FrameTopSideSideData.computableGt, FrameTopSideSideData.snd, FrameTopSideSideData.top, FrameTopSideSideData.shift, FrameTopSideSideData.fieldIdentity, FrameTopSideSideData.sizeZMod, elimValueValue]
  · fin_cases j <;> simp [FrameTopSideSideData.hNeBoundedDegree, FrameTopSideSideData.computableGt, FrameTopSideSideData.snd, FrameTopSideSideData.top, FrameTopSideSideData.mvPolynomialIdentity, FrameTopSideSideData.shift, FrameTopSideSideData.fieldIdentity,
      FrameTopSideSideData.sizeZMod, FrameTopSideSideData.e, FrameTopSideSideData.k, elimValueValue]

private theorem addNeHeightOneSpectrum {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrCondition x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ varLocalHeight (![a, b, a + b] j) ≤ θ ∧ varLocalHeight (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ idealInProof_15 F ∧ ![b, a, a] j ∈ idealInProof_15 F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧
      Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, hNeInProof⟩, ⟨ha, hb'⟩, ⟨hla, hlb, hlab, _⟩, hgeImpl⟩ := hb
  have ha0 : a ≠ 0 := fun h => hNeInProof (by rw [h]; ring)
  have hb0Impl : b ≠ 0 := fun h => hNeInProof (by rw [h]; ring)
  have hAlgebraMapNeHv : a + b ≠ 0 := fun h => hNeInProof (by rw [h]; ring)
  have hIdealIdentity_85 : a + b ∈ idealInProof_15 F := Ideal.add_mem _ ha hb'
  have e3Impl : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, hb0Impl, hla, hlb, ha, hb', fun v hvImpl => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := hvImpl 1
    exact ⟨h1, e3Impl.trans ((hgeImpl v).trans (max_eq_right h1).le)⟩
  · refine ⟨hb0Impl, ha0, hlb, hla, hb', ha, fun v hvImpl => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := hvImpl 0
    exact ⟨h1, e3Impl.trans ((hgeImpl v).trans (max_eq_left h1).le)⟩
  · refine ⟨hAlgebraMapNeHv, ha0, hlab, hla, hIdealIdentity_85, ha, fun v hvImpl => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := hvImpl 0
    have htriImpl : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (hgeImpl v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith

private theorem logNonneg_14 {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (valuePos_54 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

theorem hrFinrankExp : FactorialOrderCondition_3 := by
  intro hR hT hL hB F _ _ x θ a b r j hr hToNNRealEqNNReal hb
  obtain ⟨hAlgebraMapNeZero, hValueNeZero_41, hll, hll', hlm, hLDistinct, hminImpl⟩ := addNeHeightOneSpectrum hb j
  have stdAddCharInProof_13 : logFinrank_4 2 F ≤ θ := hb.le.2.2.2
  have hform := fun t => (aevalEqPow (F := F) a b r j t).1
  have hrel := fun t => (aevalEqPow (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2Impl : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (valuePos_54 hAlgebraMapNeZero v)).2 (expBound_98 hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (valuePos_54 hValueNeZero_41 v)).2 (expBound_98 hll' v)
  have hDivLeDivOfNonnegLeftIdentity_4 : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left hValuePos_26 (by norm_num) hr2Impl
  have hSumMemUniv : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← hmult, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r :=
      div_nonneg (logNonneg_14 hAlgebraMapNeZero) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have hInfinitePlaceBound_2 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, hmult]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, hAlgebraMapStrictBound_3, hT0Distinct, ht0Impl⟩ := cardBound_30 hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((logBound stdAddCharInProof_13).trans hSumMemUniv)
  obtain ⟨μ, hμm, hAevalDistinct_8, hμ⟩ := cardBound_30 hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((logBound stdAddCharInProof_13).trans hInfinitePlaceBound_2)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    logBound_396 (valuePos_54 hT0Distinct v) (ht0Impl v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => logBound_396 (valuePos_54 hAevalDistinct_8 v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) :=
    fun v => mul_div_cancel₀ _ hr0.ne'
  have hE0 : μ * l ≠ 0 := mul_ne_zero hAevalDistinct_8 hAlgebraMapNeZero
  have hn0Impl : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero hAevalDistinct_8 (pow_ne_zero _ hT0Distinct)) hValueNeZero_41
  have hLogIdentity_20 : ∀ v : InfinitePlace F,
      Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    logIdentity_125 v hAevalDistinct_8 hAlgebraMapNeZero
  have hLogLeAdd_2 : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [logIdentity_125 v (mul_ne_zero hAevalDistinct_8 (pow_ne_zero _ hT0Distinct)) hValueNeZero_41, logIdentity_125 v hAevalDistinct_8 (pow_ne_zero _ hT0Distinct),
      logIdentity_126]
  have hLogBound_67 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have hlt0 : varLocalHeight t0 ≤ θ := cBound_14 hT0Distinct hValuePos_26 fun v => by linarith [(hτ v).2, hq v]
  have hLENeZero : varLocalHeight (μ * l) ≤ 2 * θ := cBound_14 hE0 (by linarith) fun v => by
    rw [hLogIdentity_20]; linarith [(hm v).2]
  have hln : varLocalHeight (μ * t0 ^ r * l') ≤ (r + 2) * θ := cBound_14 hn0Impl (mul_nonneg (by positivity) hValuePos_26) fun v => by
    rw [hLogLeAdd_2]; nlinarith [(hm v).2, (hLogBound_67 v).1, hA' v]
  have honeImpl : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have hzeroImpl : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [expBoundEqAdd]
    fin_cases i
    · show RedBaseCondition 2 t0 ∧ varLocalHeight t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL hAlgebraMapStrictBound_3, by rw [Nat.cast_one, one_mul]; exact hlt0⟩
    · show RedBaseCondition 2 (μ * l) ∧ varLocalHeight (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact hLENeZero⟩
    · show RedBaseCondition 2 (μ * t0 ^ r * l') ∧ varLocalHeight (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL (Ideal.mul_mem_left _ _ hLDistinct), by push_cast; exact hln⟩
    · show RedBaseCondition 2 (1 : 𝓞 F) ∧ varLocalHeight (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, logBound_46 (by positivity) honeImpl⟩
    · show RedBaseCondition 2 (0 : 𝓞 F) ∧ varLocalHeight (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL (Ideal.zero_mem _), logBound_46 (by positivity) hzeroImpl⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [hform, inlEqAdd]
    fin_cases s
    · show l ≠ 0 ∧ varLocalHeight l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hAlgebraMapNeZero, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ varLocalHeight l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hValueNeZero_41, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ varLocalHeight l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hAlgebraMapNeZero, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ varLocalHeight t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hT0Distinct, by rw [Nat.cast_one, one_mul]; exact hlt0⟩
    · show μ * l ≠ 0 ∧ varLocalHeight (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨hE0, by push_cast; exact hLENeZero⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ varLocalHeight (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨hn0Impl, by push_cast; exact hln⟩
  · intro v hvImpl o
    obtain ⟨hDifferentIdeal_2, hPowEqAlgebraMap⟩ := hminImpl v hvImpl
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (valuePos_54 hAlgebraMapNeZero v) hDifferentIdeal_2
    have frameInProof_8 : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (valuePos_54 hValueNeZero_41 v)).2 hPowEqAlgebraMap
    have hLogIdentity_5 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have hLogEqLogNonneg_84 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hrlImpl : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have hqleImpl : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show inlLog_2 (.inr j : FrameTopSideSideData r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold inlLog_2
      rw [hform, inlEqAdd]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) =
          2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [hLogIdentity_20]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [hLogLeAdd_2]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have hMulIdentity_12 := hτ v
    have algebraMapInProof_147 := hm v
    have hDifferentIdeal := hLogBound_67 v
    have hqv := hq v
    have hAv := hA v
    have hHAIdentity_2 := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith

end Arithmetic.Flat.SlopeTwoReduction
