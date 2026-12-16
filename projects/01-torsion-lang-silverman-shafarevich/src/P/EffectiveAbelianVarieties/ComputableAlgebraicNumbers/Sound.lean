import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.Sound3

namespace ComputableAlgebraicNumbers

open Complex ComputableAlgebraicNumbers.affineHeightIdeal ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory Filter Topology

noncomputable def subalgebraMatrix_18 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

theorem computableInProof_91 : EncArrTopEncData subalgebraMatrix_18 := ⟨Prod.fst, Computable.fst, fun a n => by simp [subalgebraMatrix_18]⟩

theorem normLeAdd_23 (w : ℂ) (m : ℕ) : ∃ t, ‖subalgebraMatrix_18 t - w‖ ≤ 2 / (m + 1) := by
  refine ⟨((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m), ?_⟩
  have h0 : (0 : ℝ) < m + 1 := by positivity
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast h0.ne'
  have h2 : subalgebraMatrix_18 ((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m) - w =
      (((⌊w.re * (m + 1)⌋ - w.re * (m + 1) : ℝ) : ℂ) +
        ((⌊w.im * (m + 1)⌋ - w.im * (m + 1) : ℝ) : ℂ) * I) / ((m + 1 : ℝ) : ℂ) := by
    conv_lhs => rw [← re_add_im w]
    simp only [subalgebraMatrix_18, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    push_cast
    field_simp
    ring
  have h3 : ∀ x : ℝ, ‖((⌊x⌋ - x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  rw [h2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) h0.le
  rw [norm_mul, norm_I]
  linarith [h3 (w.re * (m + 1)), h3 (w.im * (m + 1))]

variable [Primcodable AlgebraicNumbers]

noncomputable def algebraicNumbers_20 (j : ℕ) : AlgebraicNumbers := (Encodable.decode j).getD 0

@[fun_prop] theorem computableGtAlgebraicNumbers_3 {A : Type} [Primcodable A] {j : A → ℕ} (h : Computable j) :
    Computable fun a => algebraicNumbers_20 (j a) :=
  (Computable.option_getD Computable.decode (Computable.const _)).comp h

def RangeGetDCondition_2 (d : ℕ → ℕ) (k : ℕ) (r : List ((ℤ × ℤ) × ℕ)) : Prop :=
  ∀ l ∈ flatMapInProof (List.range (d k + 1)) k,
    AlgebraicNumbersRingAutCondition ((List.range k).map fun j => (l.getD j 0 : AlgebraicNumbers) * algebraicNumbers_20 j).sum
      (∑ j ∈ Finset.range k, (l.getD j 0 : ℂ) * subalgebraMatrix_18 (r.getD j ((0, 0), 0))) (k + 1)

theorem RangeGetDCondition_2.existsEncArr [PrimcodableAlgebraicNumbersClass] {d : ℕ → ℕ} (hd : Computable d) :
    REPred fun x : ℕ × List ((ℤ × ℤ) × ℕ) => RangeGetDCondition_2 d x.1 x.2 :=
  OptionToListOptionSomeIffTheory.rEPredGt_6 (p := fun y : (ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ =>
    AlgebraicNumbersRingAutCondition ((List.range y.1.1).map fun j => (y.2.getD j 0 : AlgebraicNumbers) * algebraicNumbers_20 j).sum
      (∑ j ∈ Finset.range y.1.1, (y.2.getD j 0 : ℂ) * subalgebraMatrix_18 (y.1.2.getD j ((0, 0), 0))) (y.1.1 + 1))
    (AlgebraicNumbersRingAutCondition.existsEncArr (by fun_prop) (EncArrTopEncData.submonoidGtRange
      (s := fun y : ((ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ) × ℕ =>
        (y.1.2.getD y.2 0 : ℂ) * subalgebraMatrix_18 (y.1.1.2.getD y.2 ((0, 0), 0)))
      ((EncArrTopEncData.contDiffAtEqFderiv_2 (by fun_prop)).mul (computableInProof_91.comp (by fun_prop))) (by fun_prop)) (by fun_prop))
    (by fun_prop)

theorem RangeGetDCondition_2.isOpenMemTarget (d : ℕ → ℕ) (e : AlgebraicNumbers →+* ℂ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r, RangeGetDCondition_2 d k r ∧ ∀ j < k, ‖subalgebraMatrix_18 (r.getD j ((0, 0), 0)) - e (algebraicNumbers_20 j)‖ < η := by
  choose a ha using normLeAdd_23
  let r : ℕ → List ((ℤ × ℤ) × ℕ) := fun m => (List.range k).map fun j => a (e (algebraicNumbers_20 j)) m
  have h1 : ∀ j < k, Tendsto (fun m => subalgebraMatrix_18 ((r m).getD j ((0, 0), 0))) atTop (𝓝 (e (algebraicNumbers_20 j))) := by
    intro j hj
    have : ∀ m, (r m).getD j ((0, 0), 0) = a (e (algebraicNumbers_20 j)) m := fun m => by simp [r, hj]
    simp only [this]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ha _ m) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h2 : ∀ᶠ m in atTop, RangeGetDCondition_2 d k (r m) := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun l _ => ?_
    refine Tendsto.eventually (p := fun ρ => AlgebraicNumbersRingAutCondition _ ρ (k + 1)) ?_ (AlgebraicNumbersRingAutCondition.isOpenMemTarget e _ (k + 1))
    rw [rangeIdentity_87, map_sum]
    refine tendsto_finsetSum _ fun j hj => ?_
    simpa using (h1 j (Finset.mem_range.1 hj)).const_mul (l.getD j 0 : ℂ)
  have h3 : ∀ᶠ m in atTop, ∀ j ∈ Finset.range k,
      ‖subalgebraMatrix_18 ((r m).getD j ((0, 0), 0)) - e (algebraicNumbers_20 j)‖ < η :=
    (eventually_all_finset _).2 fun j hj =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (h1 j (Finset.mem_range.1 hj))).eventually
        (gt_mem_nhds hη)
  obtain ⟨m, h4, h5⟩ := (h2.and h3).exists
  exact ⟨r m, h4, fun j hj => h5 j (Finset.mem_range.2 hj)⟩

theorem RangeGetDCondition_2.sound {L : ℕ → List (List AlgebraicNumbers)}
    (hL : ∀ k spanUniv_3, spanUniv_3 ∈ L k ↔ ∃ g : RingAut AlgebraicNumbers, ((List.range k).map algebraicNumbers_20).map g = spanUniv_3) {k : ℕ}
    {r : List ((ℤ × ℤ) × ℕ)} (h : RangeGetDCondition_2 (fun k => (L k).length) k r) :
    ∃ e : AlgebraicNumbers →+* ℂ, ∀ j < k, ‖e (algebraicNumbers_20 j) - subalgebraMatrix_18 (r.getD j ((0, 0), 0))‖ < 1 / 2 ^ k := by
  obtain ⟨e⟩ := algebraicNumbers_14
  obtain ⟨t, ht, h1⟩ := normStrictBound_12 (k := k) (L k) (ε := 1 / 2 ^ k)
    (fun t j => e (t.getD j 0) - subalgebraMatrix_18 (r.getD j ((0, 0), 0))) fun l => by
      obtain ⟨e', heImpl⟩ := (h (List.ofFn fun j => (l j : ℕ)) (flatMapIff.2 ⟨by simp, fun a ha => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
        exact List.mem_range.2 (l j).2⟩)).sound
      obtain ⟨σ, hσ⟩ := existsRingAutAlgebraicNumbers_3 e e'
      refine ⟨_, (hL k _).2 ⟨σ, rfl⟩, ?_⟩
      rw [rangeIdentity_87, map_sum, ← Finset.sum_sub_distrib, Finset.sum_range] at heImpl
      refine lt_of_eq_of_lt (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
        (heImpl.trans_eq (by ring))
      simp [hσ, mul_sub]
  obtain ⟨σ, rfl⟩ := (hL k t).1 ht
  refine ⟨e.comp (σ : AlgebraicNumbers →+* AlgebraicNumbers), fun j hj => ?_⟩
  simpa [hj] using h1 ⟨j, hj⟩

local notation "localNotation" => List ((ℤ × ℤ) × ℕ) × ℕ

set_option maxHeartbeats 1600000 in
theorem computableLtGetD [PrimcodableAlgebraicNumbersClass] : ∃ r : ℕ → List ((ℤ × ℤ) × ℕ), Computable r ∧ ∀ k,
    (∃ e : AlgebraicNumbers →+* ℂ, ∀ j < k + 1,
      ‖e (algebraicNumbers_20 j) - subalgebraMatrix_18 ((r (k + 1)).getD j ((0, 0), 0))‖ < 1 / 2 ^ (k + 1)) ∧
    ∀ j < k + 1, ‖subalgebraMatrix_18 ((r (k + 2)).getD j ((0, 0), 0)) - subalgebraMatrix_18 ((r (k + 1)).getD j ((0, 0), 0))‖ <
      1 / 2 ^ k := by
  obtain ⟨J, j1Impl, j2Impl⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIffRingAut matrixIdentityAlgebraicNumbers
  let L : ℕ → List (List AlgebraicNumbers) := fun k => J ([], (List.range k).map algebraicNumbers_20)
  have hL : ∀ k spanUniv_3, spanUniv_3 ∈ L k ↔ ∃ g : RingAut AlgebraicNumbers, ((List.range k).map algebraicNumbers_20).map g = spanUniv_3 :=
    fun k spanUniv_3 => by simp only [L, j2Impl]; simp
  have hd : Computable fun k => (L k).length := by simp only [L]; fun_prop
  obtain ⟨P, p1, -, p2⟩ := existsComputablePred (RangeGetDCondition_2.existsEncArr hd)
  have c1 : REPred fun y : ((ℕ × (localNotation)) × (localNotation)) × ℕ =>
      ‖subalgebraMatrix_18 (y.1.2.1.getD y.2 ((0, 0), 0)) - subalgebraMatrix_18 (y.1.1.2.1.getD y.2 ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1.1‖ :=
    ((computableInProof_91.comp (by fun_prop)).intermediateFieldGt (computableInProof_91.comp (by fun_prop))).valuationStrictBound_2
      ((EncArrTopEncData.contDiffAtEqFderiv_2 (Computable.const 2)).mul (powGt_34 (by fun_prop)))
  have c2 : ∀ k : ℕ, ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ k‖ = 1 / 2 ^ k + 1 / 2 ^ k := fun k => by
    rw [← two_mul]; simp
  have c3Impl : ComputablePred fun y : (ℕ × (localNotation)) × (localNotation) => P ((y.1.1 + 1, y.2.1), y.2.2) :=
    computablePredGt p1 (g := fun y : (ℕ × (localNotation)) × (localNotation) => ((y.1.1 + 1, y.2.1), y.2.2)) (by fun_prop)
  have ofNatCond : ComputablePred fun y : (ℕ × (localNotation)) × (localNotation) => P ((y.1.1, y.1.2.1), y.1.2.2) :=
    computablePredGt p1 (g := fun y : (ℕ × (localNotation)) × (localNotation) => ((y.1.1, y.1.2.1), y.1.2.2)) (by fun_prop)
  have dvdRflAlg : Computable fun y : (ℕ × (localNotation)) × (localNotation) => List.range y.1.1 := by fun_prop
  have ofNatCond_2 : REPred fun y : (ℕ × (localNotation)) × (localNotation) => ∀ j ∈ List.range y.1.1,
      ‖subalgebraMatrix_18 (y.2.1.getD j ((0, 0), 0)) - subalgebraMatrix_18 (y.1.2.1.getD j ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖ := OptionToListOptionSomeIffTheory.rEPredGt_6 c1 dvdRflAlg
  obtain ⟨F, f1, f2⟩ := existsPartrecDom (r := fun y : (ℕ × (localNotation)) × (localNotation) => P ((y.1.1 + 1, y.2.1), y.2.2) ∧
      (¬ P ((y.1.1, y.1.2.1), y.1.2.2) ∨ ∀ j ∈ List.range y.1.1,
        ‖subalgebraMatrix_18 (y.2.1.getD j ((0, 0), 0)) - subalgebraMatrix_18 (y.1.2.1.getD j ((0, 0), 0))‖ <
          ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖))
    (OptionToListOptionSomeIffTheory.rEPredGt c3Impl.to_re (OptionToListOptionSomeIffTheory.rEPredGt_2 ofNatCond.not.to_re ofNatCond_2)) fun y => by
      by_cases hy : P ((y.1, y.2.1), y.2.2)
      · obtain ⟨e, he⟩ := RangeGetDCondition_2.sound hL ((p2 _).2 ⟨_, hy⟩)
        obtain ⟨r, r1, r2⟩ := RangeGetDCondition_2.isOpenMemTarget (fun k => (L k).length) e (y.1 + 1)
          (η := 1 / 2 ^ y.1) (by positivity)
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        refine ⟨(r, n), hn, .inr fun j hj => ?_⟩
        have : j < y.1 := List.mem_range.1 hj
        rw [c2]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (e (algebraicNumbers_20 j)) _).trans_lt
          (add_lt_add (r2 j (by omega)) (he j this))
      · obtain ⟨e⟩ := algebraicNumbers_14
        obtain ⟨r, r1, -⟩ := RangeGetDCondition_2.isOpenMemTarget (fun k => (L k).length) e (y.1 + 1) one_pos
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        exact ⟨(r, n), hn, .inl hy⟩
  obtain ⟨s, hs, s1⟩ : ∃ s : ℕ → localNotation, Computable s ∧ ∀ n, s (n + 1) = F (n, s n) :=
    ⟨fun z => (List.range z).foldl (fun x n => F (n, x)) ([], 0),
      by fun_prop, fun n => by simp [List.range_succ]⟩
  have s2 : ∀ k, P ((k + 1, (s (k + 1)).1), (s (k + 1)).2) := fun k => by
    rw [s1]; exact (f2 (k, s k)).1
  refine ⟨fun k => (s k).1, by fun_prop, fun k => ⟨RangeGetDCondition_2.sound hL ((p2 _).2 ⟨_, s2 k⟩), fun j hj => ?_⟩⟩
  have := (f2 (k + 1, s (k + 1))).2.resolve_left (not_not.2 (s2 k)) j (List.mem_range.2 hj)
  rw [c2, ← s1] at this
  exact this.trans_eq (by ring)

theorem existsAlgebraicNumbers_4 [PrimcodableAlgebraicNumbersClass] : ∃ e : AlgebraicNumbers →+* ℂ, EncArrTopEncData e := by
  obtain ⟨r, hr, h⟩ := computableLtGetD
  choose w hw using fun k => (h k).1
  obtain ⟨e, he⟩ := IdComputablePredTheory.valuedLeMultiplicative (hyperfilter ℕ) (fun k z => w k z) (by simp) (by simp) (by simp)
  have h1 : ∀ m j, j < m + 1 → ∀ k, m ≤ k →
      ‖subalgebraMatrix_18 ((r (k + 1)).getD j ((0, 0), 0)) - subalgebraMatrix_18 ((r (m + 1)).getD j ((0, 0), 0))‖ ≤
        2 / 2 ^ m - 2 / 2 ^ k := by
    intro m j hj k hk
    induction hk with
    | refl => simp
    | @step k hk ih =>
      have := (h k).2 j (by have : m ≤ k := hk; omega)
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add this.le ih).trans_eq ?_)
      rw [Nat.succ_eq_add_one]
      ring
  refine ⟨e, fun x => (r (Encodable.encode x.1 + x.2 + 1 + 1)).getD (Encodable.encode x.1) ((0, 0), 0),
    by fun_prop, fun z n => ?_⟩
  obtain ⟨k, k1Impl, k2Impl⟩ := ((he z).and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop (Encodable.encode z + n + 1)))).exists
  have a1 := hw k (Encodable.encode z) (by omega)
  have a2 := h1 (Encodable.encode z + n + 1) (Encodable.encode z) (by omega) k k2Impl
  have a3 : algebraicNumbers_20 (Encodable.encode z) = z := by simp [algebraicNumbers_20]
  rw [a3, k1Impl] at a1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a1.le a2).trans ?_)
  have a4Impl : (2 : ℝ) / 2 ^ (Encodable.encode z + n + 1) ≤ 1 / 2 ^ n := by
    rw [pow_succ, mul_comm, ← div_div, div_self two_ne_zero]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have ackBound_2 : (1 : ℝ) / 2 ^ (k + 1) ≤ 2 / 2 ^ k := by
    have : (1 : ℝ) / 2 ^ (k + 1) = 2 / 2 ^ k / 4 := by ring
    have : (0 : ℝ) < 2 / 2 ^ k := by positivity
    linarith
  linarith

end ComputableAlgebraicNumbers
