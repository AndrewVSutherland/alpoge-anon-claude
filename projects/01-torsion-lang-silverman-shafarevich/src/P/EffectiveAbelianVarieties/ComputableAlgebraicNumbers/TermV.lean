import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.NeIffLtOrGtNotation

namespace ComputableAlgebraicNumbers.NotationLinearOrderedCommGroupWithTheory

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

theorem evalEqMul_2 (hr : ValuationEvalCondition O) {I : Type} [Countable I] [Nonempty I] (g h : I → K[X]) (n : I → ℕ)
    (c : I → K) (H : ∀ S : Finset I, ∃ x, ∀ i ∈ S, v ((g i).eval x) < v ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) :
    ∃ x, ∀ i, v ((g i).eval x) < v ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨x, hx⟩ := hr (g ∘ e) (h ∘ e) (n ∘ e) (c ∘ e) fun m => (H ((Finset.range m).image e)).imp
    fun x hx i hi => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  exact ⟨x, he.forall.2 hx⟩

variable (h : ValuationSubringCharCharZeroData p O) (h' : ValuationSubringCharCharZeroData p O')
  (hs : ∀ c : k, ReadCondition (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], ReadCondition (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : ValuationEvalCondition O') [Countable k]
include h h' hs hmax hr

theorem existsFilterIdentityAddOneNeZero {y : K} (hy : ∀ c, v y ≠ v (ι c)) (h1 : v (ι 1) < v y) : ∃ y', ReadCondition y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  classical
  have y0Impl := bNeZero h1
  choose d t d0 e using fun N : ℕ => filterIdentity_2 h (Nat.add_one_ne_zero N) y
  obtain ⟨y', H⟩ := evalEqMul_2 hr (I := k × ℕ) (fun i => if v (ι i.1) < v y then C (ι' i.1) else X)
    (fun i => if v (ι i.1) < v y then X else C (ι' i.1)) (fun i => i.2 + 1)
    (fun i => (d i.2 : K')⁻¹) fun S => by
      have M0 : ∏ i ∈ S, (i.2 + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.succ_ne_zero _
      obtain ⟨c, s, c0, mvPolynomialSubring⟩ := filterIdentity_2 h M0 y
      obtain ⟨α, hOneBound_38, hOutIdentity_2⟩ := Finset.exists_max_image
        ((insert 1 (S.image Prod.fst)).filter fun c => v (ι c) < v y) (fun c => v (ι c))
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
      have α0 : ι α ≠ 0 := fun e => by
        simpa [e] using hOutIdentity_2 1 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩)
      obtain ⟨j, -, w, hw⟩ := powIdentity_222 h h' hs hmax M0 (α / (c * p))
      obtain ⟨b, hb⟩ : ∃ b, b = c * w ^ ∏ i ∈ S, (i.2 + 1) := ⟨_, rfl⟩
      have b1Impl : v (ι α) = v (p ^ (j + 1) * ι b) := by
        rw [map_div₀, map_div₀, div_eq_iff ((v).ne_zero_iff.2 (by
          simpa using ⟨castAddNeNatAdd h c0, valueNeZero_53 h⟩)), ← map_mul] at hw
        rw [hw, hb]
        congr 1
        simp only [map_mul, map_pow, map_natCast]
        ring
      have b2Impl : v (ι α) < v (ι b) := by
        have := right_ne_zero_of_mul ((v).ne_zero_iff.1 (b1Impl ▸ (v).ne_zero_iff.2 α0))
        rw [b1Impl, pow_succ, mul_assoc]
        exact (mulBoundInProof_55 (powLeOne_2 _ _ _) _).trans_lt (mulStrictBound_4 h this)
      have b3Impl : v (ι b) < v y := by
        by_contra h2
        obtain ⟨i, hi⟩ := evalIdentity_64 h (b1Impl ▸ (Finset.mem_filter.1 hOneBound_38).2.le) (not_lt.1 h2)
        exact hy (p ^ i * b) (by rw [hi, map_mul ι, map_pow, map_natCast])
      refine ⟨ι' b, fun i hi => ⟨?_, ?_⟩⟩
      · split_ifs with h2
        · rw [eval_C, eval_X, ← maximalIdealIff h h' hs]
          exact (hOutIdentity_2 _ (Finset.mem_filter.2
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), h2⟩)).trans_lt b2Impl
        · rw [eval_C, eval_X, ← maximalIdealIff h h' hs]
          exact b3Impl.trans_le (not_lt.1 h2)
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : k × ℕ => i.2 + 1) hi
        have := (hs ((d i.2 : k)⁻¹ * b)).pNeNatDegree h h' i.2.succ_ne_zero ⟨t i.2 * (ι w / s) ^ q, by
          have s0 := right_ne_zero_of_mul (mvPolynomialSubring ▸ y0Impl)
          have := castAddNeNatAdd h (d0 i.2)
          rw [mul_pow, ← pow_mul, mul_comm q, Nat.succ_eq_add_one, ← hq, hb, div_pow]
          simp only [map_mul, map_pow, map_natCast, map_inv₀]
          field_simp
          linear_combination ι w ^ (∏ i ∈ S, (i.2 + 1)) * ((e i.2).symm.trans mvPolynomialSubring)⟩
        simpa using this
  have cut : ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) :=
    fun c => ⟨fun h2 => by simpa [h2] using (H (c, 0)).1,
      fun h2 => by simpa [h2.not_gt] using (H (c, 0)).1⟩
  refine ⟨y', ⟨iff_of_false y0Impl (bNeZero ((cut 1).1 h1)), fun n hn => ?_⟩, cut⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨z, hz⟩ := (H (0, n)).2
  exact ⟨d n, t n, z, d0 n, e n, by rw [hz, mul_inv_cancel_left₀ (castAddNeNatAdd h' (d0 n))]⟩

omit hp h h' hs hmax hr in
theorem valuationLtOne_20 {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w a⁻¹ < w b⁻¹ ↔ w b < w a := by
  rw [map_inv₀, map_inv₀,
    inv_lt_inv₀ (zero_lt_iff.2 (w.ne_zero_iff.2 ha)) (zero_lt_iff.2 (w.ne_zero_iff.2 hb))]

theorem existsLtOrGtSwap {y : K} (hy : ∀ c, v y ≠ v (ι c)) : ∃ y', ReadCondition y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  have y0Impl : y ≠ 0 := by rintro rfl; simpa using hy 0
  rcases (hy 1).lt_or_gt with h1 | h1
  swap
  · exact existsFilterIdentityAddOneNeZero h h' hs hmax hr hy h1
  obtain ⟨z, s, cut⟩ := existsFilterIdentityAddOneNeZero h h' hs hmax hr (y := y⁻¹)
    (fun c e => hy c⁻¹ (by rw [map_inv₀, map_inv₀, ← e, map_inv₀, inv_inv]))
    (by rwa [← inv_one, map_inv₀ ι, valuationLtOne_20 _ (by simp) y0Impl])
  obtain ⟨z, rfl⟩ : ∃ w, z = w⁻¹ := ⟨z⁻¹, (inv_inv z).symm⟩
  have s' : ReadCondition y z := by simpa using s.fderivIdentity h h'
  have z0 := mt s'.1.2 y0Impl
  refine ⟨z, s', fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | c0
  · simp [zero_lt_iff, z0]
  have c1 := (_root_.map_ne_zero ι).2 c0
  have c2 := (_root_.map_ne_zero ι').2 c0
  have := cut c⁻¹
  rw [map_inv₀ ι, map_inv₀ ι', valuationLtOne_20 _ c1 y0Impl, valuationLtOne_20 _ y0Impl c1, valuationLtOne_20 _ c2 z0, valuationLtOne_20 _ z0 c2] at this
  exact this.symm

theorem existsAeval {y : K} (hy : ∀ c, v y ≠ v (ι c)) :
    ∃ y' : K', ∀ g : k[X], ReadCondition (aeval y g) (aeval y' g) := by
  have y0Impl : y ≠ 0 := by rintro rfl; simpa using hy 0
  obtain ⟨y', s, cut⟩ := existsLtOrGtSwap h h' hs hmax hr hy
  refine ⟨y', fun g => mvPolynomialEqAdjoin h h' hs s y0Impl (fun m m0 _ c e =>
    (appIdentity_4 h h' hs hmax ⟨m, m0, c, e⟩).elim hy) (fun m m0 c => ?_) g.natDegree.lt_succ_self⟩
  obtain ⟨i, hi, w, e⟩ := powIdentity_222 h h' hs hmax m0 c
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have l1 : v (ι c) ≤ v (ι (w ^ (i + j))) := by
    rw [e, map_mul ι, map_pow, map_natCast]; exact mulBoundInProof_55 (powLeOne_2 _ _ _) _
  have l2Impl : v (ι ((p * w) ^ (i + j))) ≤ v (ι c) := by
    rw [e, show (p * w) ^ (i + j) = p ^ j * (p ^ i * w ^ (i + j)) by ring, map_mul ι, map_pow,
      map_natCast]
    exact mulBoundInProof_55 (powLeOne_2 _ _ _) _
  have hLogNonnegIdentity := (valuationIffComap h h' hs _ _).1 l1
  have hOutIdentity := (valuationIffComap h h' hs _ _).1 l2Impl
  rw [map_pow (algebraMap k _)] at l1 l2Impl hLogNonnegIdentity hOutIdentity
  have expLeNorm : v y < v (ι w) → v y < v (ι (p * w)) := fun h2 =>
    ((metricStrictBound h h2).trans_eq (by rw [map_mul ι, map_natCast])).lt_of_ne (hy _)
  refine ⟨fun h2 => hLogNonnegIdentity.trans_lt ((lamBound_7 m0).2 ((cut w).1 ?_)),
    fun h2 => ((lamBound_7 m0).2 ((cut _).2 (expLeNorm ((lamBound_7 m0).1 (h2.trans_le l1))))).trans_le hOutIdentity⟩
  exact (hy w).lt_or_gt.resolve_left fun h3 => (expLeNorm h3).not_gt ((lamBound_7 m0).1 (l2Impl.trans_lt h2))

end ComputableAlgebraicNumbers.NotationLinearOrderedCommGroupWithTheory
