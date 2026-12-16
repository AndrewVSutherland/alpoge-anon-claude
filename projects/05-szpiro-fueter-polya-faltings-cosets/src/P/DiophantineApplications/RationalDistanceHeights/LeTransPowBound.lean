module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial Arithmetic.V.EffectiveForm

private theorem powBoundInProof_25 {K c m n : ℕ} (hK : 2 ≤ K) (hmn : m ≤ n) (hc : c ≤ 2 ^ (n - m)) :
    c * K ^ m ≤ K ^ n := by
  rw [← Nat.sub_add_cancel hmn, pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK _))

private theorem oneLePow_35 {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : NaiveHeightLE (K ^ e) 0 :=
  ⟨by simp, by simpa using Nat.one_le_pow e K hK⟩

private theorem absChoiceExacts {g : ℕ} {q : ℚ} (h : NaiveHeightLE g q) : NaiveHeightLE g |q| := by
  rcases abs_choice q with hq | hq <;> rw [hq]
  exacts [h, h.existsCharZeroIsAlgClosed]

private theorem cardMembership_23 {ι : Type*} {K a : ℕ} (hK : 2 ≤ K) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, NaiveHeightLE (K ^ a) (f i)) :
    NaiveHeightLE (K ^ ((a + 1) * s.card)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NaiveHeightLE]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    calc 2 * K ^ a * K ^ ((a + 1) * s.card) ≤ K * K ^ a * K ^ ((a + 1) * s.card) := by gcongr
      _ = K ^ ((a + 1) * (s.card + 1)) := by ring

private theorem coeffInProof_50 {K a b n e : ℕ} (hK : 2 ≤ K) {p q : ℚ[X]}
    (hp : ∀ k, NaiveHeightLE (K ^ a) (p.coeff k)) (hq : ∀ k, NaiveHeightLE (K ^ b) (q.coeff k))
    (hn : p.natDegree + q.natDegree ≤ n) (he : (a + b + 1) * (n + 1) ≤ e) (k : ℕ) :
    NaiveHeightLE (K ^ e) ((p * q).coeff k) := by
  by_cases hk : k ≤ n
  · rw [coeff_mul]
    have hs := cardMembership_23 (a := a + b) hK (Finset.HasAntidiagonal.antidiagonal k)
      (f := fun x => p.coeff x.1 * q.coeff x.2)
      fun x _ => by simpa [pow_add] using (hp x.1).mul (hq x.2)
    rw [Finset.Nat.card_antidiagonal] at hs
    exact hs.mono (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans he))
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    exact oneLePow_35 (by omega) e

private def corollariesInProof_358 (q₀ q₁ : ℚ) : ℚ × ℚ :=
  ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2)

private theorem powIdentity_1155 {u : ℂ} {q₀ q₁ : ℚ} (h₀ : ‖u‖ = q₀) (h₁ : ‖u - 1‖ = q₁) :
    ((corollariesInProof_358 q₀ q₁).1 : ℝ) = u.re ∧ ((corollariesInProof_358 q₀ q₁).2 : ℝ) = u.im ^ 2 := by
  have e₀ := Complex.sq_norm u
  have e₁ := Complex.sq_norm (u - 1)
  rw [h₀, Complex.normSq_apply] at e₀
  rw [h₁, Complex.normSq_apply] at e₁
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at e₁
  have hreImpl : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = u.re := by linear_combination (e₀ - e₁) / 2
  simp only [corollariesInProof_358]
  push_cast
  exact ⟨hreImpl, by linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + u.re) * hreImpl⟩

private theorem twoMono {K : ℕ} (hK : 2 ≤ K) {q₀ q₁ : ℚ} (h₀ : NaiveHeightLE K q₀)
    (h₁ : NaiveHeightLE K q₁) :
    NaiveHeightLE (K ^ 8) (corollariesInProof_358 q₀ q₁).1 ∧ NaiveHeightLE (K ^ 19) (corollariesInProof_358 q₀ q₁).2 := by
  have two : NaiveHeightLE 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  have one : NaiveHeightLE 1 (1 : ℚ) := ⟨by norm_num, by norm_num⟩
  have ha : NaiveHeightLE (K ^ 8) ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) :=
    ((((h₀.pow 2).intermediateFieldGt (h₁.pow 2)).add one).evalLePow two).mono <| by
      calc 2 * (2 * K ^ 2 * K ^ 2) * 1 * 2 = 8 * K ^ 4 := by ring
        _ ≤ K ^ 8 := powBoundInProof_25 hK (by norm_num) (by norm_num)
  refine ⟨ha, ((h₀.pow 2).intermediateFieldGt (ha.pow 2)).mono ?_⟩
  calc 2 * K ^ 2 * (K ^ 8) ^ 2 = 2 * K ^ 18 := by ring
    _ ≤ K ^ 19 := powBoundInProof_25 hK (by norm_num) (by     norm_num)

private noncomputable def corollariesInProof_306 (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem monicInProof_20 (p : ℚ × ℚ) : (corollariesInProof_306 p).Monic := by
  unfold corollariesInProof_306
  monicity!

private theorem natDegreeIdentity_16 (p : ℚ × ℚ) : (corollariesInProof_306 p).natDegree = 2 := by
  unfold corollariesInProof_306
  compute_degree!

private theorem irreducibleInProof_10 {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (corollariesInProof_306 p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [natDegreeIdentity_16]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [corollariesInProof_306] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem injectiveInProof_137 : Function.Injective corollariesInProof_306 := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [corollariesInProof_306, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem coeffInProof_37 {K : ℕ} (hK : 2 ≤ K) {p : ℚ × ℚ}
    (ha : NaiveHeightLE (K ^ 8) p.1) (hc : NaiveHeightLE (K ^ 19) p.2) (k : ℕ) :
    NaiveHeightLE (K ^ 36) ((corollariesInProof_306 p).coeff k) := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 ^ 2 + p.2 := ⟨_, rfl⟩
  have h : corollariesInProof_306 p = X ^ 2 + C (-(2 * p.1)) * X + C d := by
    simp only [corollariesInProof_306, hd, map_add, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1 : 1 ≤ K ^ 36 := Nat.one_le_pow _ _ (by omega)
  have two : NaiveHeightLE 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  rcases k with _ | _ | _ | k <;> simp only [h, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    <;> norm_num
  · rw [hd]
    refine ((ha.pow 2).add hc).mono ?_
    calc 2 * (K ^ 8) ^ 2 * K ^ 19 = 2 * K ^ 35 := by ring
      _ ≤ K ^ 36 := powBoundInProof_25 hK (by norm_num) (by      norm_num)
  · exact (two.mul ha).existsCharZeroIsAlgClosed.mono (powBoundInProof_25 hK (by norm_num) (by norm_num))
  · exact ⟨by simpa using h1, by simpa using h1⟩
  · exact oneLePow_35 (by omega) 36

private theorem zMemStarRingEnd {z z₀ : ℂ} (hreImpl : z.re = z₀.re)
    (himImpl : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 himImpl with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext hreImpl h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using hreImpl)
      (by simpa using h)))

theorem leTransPowBound_3 : LiftCondition_42 := by
  classical
  intro G G' hL isSquareInProof_4 g S hS h0 h1 w hw hwS z hCoeffMemS hCongrDeriv
  have hK : 2 ≤ G^[2] g := le_trans (by norm_num) (hL.1.powBoundInProof_7 g)
  have key : ∀ j, ∃ p : ℚ × ℚ, (NaiveHeightLE (G^[2] g ^ 8) p.1 ∧ NaiveHeightLE (G^[2] g ^ 19) p.2) ∧
      (p.1 : ℝ) = (w j).re ∧ (p.2 : ℝ) = (w j).im ^ 2 := by
    intro j
    obtain ⟨q₀, hb₀, hq₀⟩ := ((hwS j).2.2.1).mono (hL.1.bLePow 2 g)
    obtain ⟨q₁, hb₁, hq₁⟩ := ((hwS j).2.2.2).mono (hL.1.bLePow 2 g)
    rw [Complex.dist_eq, sub_zero] at hq₀
    rw [Complex.dist_eq] at hq₁
    exact ⟨corollariesInProof_358 q₀ q₁, twoMono hK hb₀ hb₁, powIdentity_1155 hq₀ hq₁⟩
  choose P hPb logNonneg_4 logNonnegKey using key
  have hSLeUniv : ∀ p ∈ Finset.univ.image P, (Finset.univ.filter (P · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card_of_injOn w (t := {w j₀, (starRingEnd ℂ) (w j₀)}) ?_
      hw.injOn).trans Finset.card_le_two
    intro j hj
    have hj' : P j = P j₀ := (Finset.mem_filter.1 hj).2
    exact zMemStarRingEnd (by rw [← logNonneg_4, ← logNonneg_4, hj'])
      (by rw [← logNonnegKey, ← logNonnegKey, hj'])
  have h3 : 3 ≤ (Finset.univ.image P).card := by
    have := Finset.card_le_mul_card_image Finset.univ 2 hSLeUniv
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨V, hVsub, hCardEqCardImageLe⟩ := Finset.exists_subset_card_eq h3
  have hAddBound_24 : ∀ p ∈ V, ∃ j, P j = p := fun p hp ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hVsub hp)
    exact ⟨j, hj⟩
  have hirr : ∀ p ∈ V, Irreducible (corollariesInProof_306 p) := by
    intro p hp
    obtain ⟨j, rfl⟩ := hAddBound_24 p hp
    refine irreducibleInProof_10 ?_
    have : (0 : ℝ) < ((P j).2 : ℝ) := by
      rw [logNonnegKey]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hwS j).2.1).symm
    exact_mod_cast this
  have hcoeff : ∀ p ∈ V, ∀ k, NaiveHeightLE (G^[2] g ^ 36) ((corollariesInProof_306 p).coeff k) := by
    intro p hp
    obtain ⟨j, rfl⟩ := hAddBound_24 p hp
    exact coeffInProof_37 hK (hPb j).1 (hPb j).2
  set f := ∏ p ∈ V, corollariesInProof_306 p with hf
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ hNeInProof ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ hNeInProof (injectiveInProof_137 ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (monicInProof_20 p)
      (monicInProof_20 q) hd ?_).symm
    rw [natDegreeIdentity_16, natDegreeIdentity_16]
  have hdegImpl : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ monicInProof_20 p]
    simp [natDegreeIdentity_16, hCardEqCardImageLe]
  have hCoeffEqBy_37 : ∀ k, NaiveHeightLE (G^[2] g ^ 2814) (f.coeff k) := by
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 hCardEqCardImageLe
    have hmem : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∧ p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∧
        p₃ ∈ ({p₁, p₂, p₃} : Finset _) := by simp
    rw [hf, Finset.prod_insert (by simp [h₁₂, h₁₃]), Finset.prod_insert (by simp [h₂₃]),
      Finset.prod_singleton]
    refine coeffInProof_50 (n := 6) hK (hcoeff _ hmem.1)
      (coeffInProof_50 (n := 4) (e := 365) hK (hcoeff _ hmem.2.1) (hcoeff _ hmem.2.2)
        (by simp [natDegreeIdentity_16]) (by norm_num)) ?_ (by norm_num)
    rw [natDegreeIdentity_16]
    have := natDegree_mul_le (p := corollariesInProof_306 p₂) (q := corollariesInProof_306 p₃)
    rw [natDegreeIdentity_16, natDegreeIdentity_16] at this
    omega
  obtain ⟨q₀, hq₀⟩ := hS z hCoeffMemS 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z hCoeffMemS 1 h1
  rw [sub_zero] at hq₀
  set x := (corollariesInProof_358 q₀ q₁).1
  have hxre : (x : ℝ) = z.re := (powIdentity_1155 hq₀ hq₁).1
  have hsq : IsSquare (f.eval x) := by
    rw [hf, eval_prod]
    refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
    obtain ⟨j, rfl⟩ := hAddBound_24 p hp
    obtain ⟨t, ht⟩ := hS z hCoeffMemS (w j) (hwS j).1
    refine ⟨t, ?_⟩
    have e := Complex.sq_norm (z - w j)
    rw [ht, Complex.normSq_apply] at e
    simp only [Complex.sub_re, Complex.sub_im, hCongrDeriv] at e
    apply Rat.cast_injective (α := ℝ)
    simp only [corollariesInProof_306, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    push_cast
    rw [hxre, logNonneg_4, logNonnegKey]
    linear_combination -e
  obtain ⟨y, hy⟩ := hsq
  have hxb := isSquareInProof_4 _ f hsep hdegImpl hCoeffEqBy_37 x y (by rw [hy, sq])
  have hz : z = ((x : ℝ) : ℂ) := Complex.ext (by simp [hxre]) (by simp [hCongrDeriv])
  have hlev : G (G^[2] g ^ 2814) ≤ G^[5] g :=
    hL.1.powBoundInProof_4 (hL.1.derivIdealSheafIterate_pow_le (hL.1.powLeSize (by norm_num) le_rfl)
      (le_trans (by norm_num) (hL.1.powBoundInProof_54 g)))
  have hInsert : 2 * G (G^[2] g ^ 2814) * 1 ≤ G^[6] g := by
    rw [mul_one]
    exact hL.1.mulLeMax (hL.1.up (le_trans (by norm_num) (hL.1.powBoundInProof_7 g)) (by norm_num)) hlev
  refine ⟨⟨|x|, (absChoiceExacts hxb).mono (hL.le hlev (by norm_num)), ?_⟩,
    ⟨|x - 1|, (absChoiceExacts (hxb.intermediateFieldGt (⟨by norm_num, by norm_num⟩ : NaiveHeightLE 1 1))).mono
      (hL.le hInsert (by norm_num)), ?_⟩⟩
  · rw [hz, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  · rw [hz, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    push_cast
    rfl

end Corollaries.EffectiveNumberFieldBounds
