import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AddValuationMapLtSumTheory

section addValuationInProof_10

variable {K : Type} [Field K]

noncomputable def untopDInProof (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem untopDIdentity (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (untopDInProof v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [untopDInProof, ← hn, WithTop.untopD_coe]

theorem untopDIdentity_6 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    untopDInProof v (x * y) = untopDInProof v x + untopDInProof v y := by
  have h := v.map_mul x y
  rw [untopDIdentity v hx, untopDIdentity v hy, untopDIdentity v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem untopDEqZero (v : AddValuation K (WithTop ℤ)) : untopDInProof v 1 = 0 := by
  have h := untopDIdentity v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem untopDIdentity_4 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    untopDInProof v x⁻¹ = - untopDInProof v x := by
  have h := untopDIdentity_6 v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, untopDEqZero] at h
  omega

theorem untopDIdentity_2 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    untopDInProof v (x ^ n) = n * untopDInProof v x := by
  induction n with
  | zero => simp [untopDEqZero]
  | succ n ih =>
    rw [pow_succ, untopDIdentity_6 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem untopDIdentity_5 (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    untopDInProof v (x / y) = untopDInProof v x - untopDInProof v y := by
  rw [div_eq_mul_inv, untopDIdentity_6 v hx (inv_ne_zero hy), untopDIdentity_4 v hy]
  ring

theorem addNeUntopD (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ untopDInProof v (x + y) = untopDInProof v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [untopDIdentity v hxy, untopDIdentity v hx] at e
  exact_mod_cast e

theorem untopDDistinct (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ untopDInProof v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := untopDIdentity v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem v1EqV2 (v1 v2 : AddValuation K (WithTop ℤ)) (isUnitInProof_122 hVNotMem : K) (h1 : v1 isUnitInProof_122 = 1)
    (h2 : v2 hVNotMem = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨primrecSuccPolynomial, e1⟩ := untopDDistinct v1 h1
  obtain ⟨hAsIdealNotMem, e2⟩ := untopDDistinct v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ untopDInProof v2 a → 0 ≤ untopDInProof v1 a := by
    intro a ha h
    have := H a (by rw [untopDIdentity v2 ha]; exact_mod_cast h)
    rw [untopDIdentity v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < untopDInProof v1 a → 0 < untopDInProof v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [untopDIdentity_4 v2 ha]; omega)
    rw [untopDIdentity_4 v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → untopDInProof v2 y = 0 → untopDInProof v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [untopDIdentity_4 v2 hy]; omega)
    rw [untopDIdentity_4 v1 hy] at a2
    omega
  have hπi : hVNotMem⁻¹ ≠ 0 := inv_ne_zero hAsIdealNotMem
  have hr : 0 < untopDInProof v2 isUnitInProof_122 := P isUnitInProof_122 primrecSuccPolynomial (by omega)
  have hs : 1 ≤ untopDInProof v1 hVNotMem := by
    have h0 : 0 ≤ untopDInProof v1 hVNotMem := H' hVNotMem hAsIdealNotMem (by omega)
    by_contra hc
    have hz : untopDInProof v1 hVNotMem = 0 := by omega
    have hx0 : isUnitInProof_122 * hVNotMem⁻¹ ^ ((untopDInProof v2 isUnitInProof_122).toNat + 1) ≠ 0 := mul_ne_zero primrecSuccPolynomial (pow_ne_zero _ hπi)
    have hpos : 0 < untopDInProof v1 (isUnitInProof_122 * hVNotMem⁻¹ ^ ((untopDInProof v2 isUnitInProof_122).toNat + 1)) := by
      rw [untopDIdentity_6 v1 primrecSuccPolynomial (pow_ne_zero _ hπi), untopDIdentity_2 v1 hπi, untopDIdentity_4 v1 hAsIdealNotMem, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [untopDIdentity_6 v2 primrecSuccPolynomial (pow_ne_zero _ hπi), untopDIdentity_2 v2 hπi, untopDIdentity_4 v2 hAsIdealNotMem, e2] at h3
    have h4 : ((untopDInProof v2 isUnitInProof_122).toNat : ℤ) = untopDInProof v2 isUnitInProof_122 := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → untopDInProof v1 x = untopDInProof v2 x * untopDInProof v1 hVNotMem := by
    intro x hx
    rcases le_or_gt 0 (untopDInProof v2 x) with hk | hk
    · have hy : x * hVNotMem⁻¹ ^ (untopDInProof v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((untopDInProof v2 x).toNat : ℤ) = untopDInProof v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [untopDIdentity_6 v2 hx (pow_ne_zero _ hπi), untopDIdentity_2 v2 hπi, untopDIdentity_4 v2 hAsIdealNotMem, e2, h4]; ring)
      rw [untopDIdentity_6 v1 hx (pow_ne_zero _ hπi), untopDIdentity_2 v1 hπi, untopDIdentity_4 v1 hAsIdealNotMem, h4] at this
      linarith
    · have hy : x * hVNotMem ^ (-untopDInProof v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hAsIdealNotMem)
      have h4 : ((-untopDInProof v2 x).toNat : ℤ) = -untopDInProof v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [untopDIdentity_6 v2 hx (pow_ne_zero _ hAsIdealNotMem), untopDIdentity_2 v2 hAsIdealNotMem, e2, h4]; ring)
      rw [untopDIdentity_6 v1 hx (pow_ne_zero _ hAsIdealNotMem), untopDIdentity_2 v1 hAsIdealNotMem, h4] at this
      linarith
  have hs1 : untopDInProof v1 hVNotMem = 1 := by
    have := key isUnitInProof_122 primrecSuccPolynomial
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [untopDIdentity v1 hx, untopDIdentity v2 hx, key x hx, hs1, mul_one]

theorem existsMonicEvalEval (v1 v2 : AddValuation K (WithTop ℤ)) (isUnitInProof_122 hVNotMem : K) (h1 : v1 isUnitInProof_122 = 1)
    (h2 : v2 hVNotMem = 1) (hNeInProof : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ untopDInProof v1 x < 0 ∧ 0 < untopDInProof v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact hNeInProof (v1EqV2 v1 v2 isUnitInProof_122 hVNotMem h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact hNeInProof (v1EqV2 v2 v1 hVNotMem isUnitInProof_122 h2 h1 hc).symm
  obtain ⟨a, ha2Impl, ha1Impl⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha1Impl
  have hb0Impl : b ≠ 0 := by rintro rfl; simp at hb2
  rw [untopDIdentity v2 ha0] at ha2Impl
  rw [untopDIdentity v1 ha0] at ha1Impl
  rw [untopDIdentity v1 hb0Impl] at hb1
  rw [untopDIdentity v2 hb0Impl] at hb2
  norm_cast at ha2Impl ha1Impl hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 hb0Impl, ?_, ?_⟩ <;> rw [untopDIdentity_5 _ ha0 hb0Impl] <;> omega

theorem tendstoIdentity {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ untopDInProof (nu j) x < 0 ∧ ∀ i ∈ S, 0 < untopDInProof (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := untopDDistinct (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [untopDIdentity_4 _ hp, e]
    norm_num
  | insert k S hkS ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, hb0Impl, hbj, hbkImpl⟩ :=
      existsMonicEvalEval (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |untopDInProof (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -untopDInProof (nu i) b < n := by
      intro i hi
      have h1 : |untopDInProof (nu i) b| ≤ ∑ i ∈ S, |untopDInProof (nu i) b| :=
        Finset.single_le_sum (f := fun i => |untopDInProof (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |untopDInProof (nu i) b|) ≤ ((∑ i ∈ S, |untopDInProof (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (untopDInProof (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ untopDInProof (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han hb0Impl, ?_, ?_⟩
      · rw [untopDIdentity_6 _ han hb0Impl, untopDIdentity_2 _ ha0]
        nlinarith
      · intro i hi
        rw [untopDIdentity_6 _ han hb0Impl, untopDIdentity_2 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have factorialBound : ∀ i, untopDInProof (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ untopDInProof (nu i) (a ^ n + 1) = n * untopDInProof (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, untopDIdentity _ han, untopDIdentity_2 _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * untopDInProof (nu i) a < 0)
        obtain ⟨h1, h2⟩ := addNeUntopD (nu i) han hlt
        exact ⟨h1, by rw [h2, untopDIdentity_2 _ ha0]⟩
      have small : ∀ i ∈ S, untopDInProof (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, untopDIdentity _ han, untopDIdentity_2 _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * untopDInProof (nu i) a)
        obtain ⟨_, h2⟩ := addNeUntopD (nu i) one_ne_zero hlt
        rw [add_comm, h2, untopDEqZero]
      obtain ⟨hd0Impl, hdj⟩ := factorialBound j haj
      have hdk := (factorialBound k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han hb0Impl) hd0Impl, ?_, ?_⟩
      · rw [untopDIdentity_5 _ (mul_ne_zero han hb0Impl) hd0Impl, untopDIdentity_6 _ han hb0Impl, untopDIdentity_2 _ ha0, hdj]
        linarith
      · intro i hi
        rw [untopDIdentity_5 _ (mul_ne_zero han hb0Impl) hd0Impl, untopDIdentity_6 _ han hb0Impl, untopDIdentity_2 _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end addValuationInProof_10

end IsogenyEstimates.X.AddValuationMapLtSumTheory

namespace IsogenyEstimates.X.AddValuationMapLtSumTheory

section Poly

open Polynomial

variable {zilberPinkHeightsIdentity K : Type} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]

theorem aevalNonneg (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : zilberPinkHeightsIdentity, c ≠ 0 → v (algebraMap zilberPinkHeightsIdentity K c) = 0) (hs : 0 ≤ v σ) (p : zilberPinkHeightsIdentity[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem aevalEqZero_153 (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : zilberPinkHeightsIdentity, c ≠ 0 → v (algebraMap zilberPinkHeightsIdentity K c) = 0) (hs : 0 ≤ v σ) {q f : zilberPinkHeightsIdentity[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (aevalNonneg σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (aevalNonneg σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (aevalNonneg σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem aevalNeZero_82 {σ : K} (htrImpl : Transcendental zilberPinkHeightsIdentity σ) {p : zilberPinkHeightsIdentity[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp htrImpl p h)

theorem untopDIdentity_3 (σ : K) (htrImpl : Transcendental zilberPinkHeightsIdentity σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : zilberPinkHeightsIdentity, c ≠ 0 → v (algebraMap zilberPinkHeightsIdentity K c) = 0) (hs : 0 ≤ v σ) {q : zilberPinkHeightsIdentity[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : zilberPinkHeightsIdentity[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : untopDInProof v (aeval σ (q ^ n * f1)) = n * untopDInProof v (aeval σ q) := by
  have hq0Impl := aevalNeZero_82 htrImpl hq.ne_zero
  have rEqZero := aevalNeZero_82 htrImpl hf1
  rw [map_mul, map_pow, untopDIdentity_6 v (pow_ne_zero _ hq0Impl) rEqZero, untopDIdentity_2 v hq0Impl]
  have h := aevalEqZero_153 σ v h0 hs hq hqv hnd
  rw [untopDIdentity v rEqZero] at h
  have h' : untopDInProof v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem untopDPos (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < untopDInProof v x := by
  rw [untopDIdentity v hx] at h
  exact_mod_cast h

theorem valueNonneg_439 (σ : K) (htrImpl : Transcendental zilberPinkHeightsIdentity σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (h01Impl : ∀ c : zilberPinkHeightsIdentity, c ≠ 0 → v1 (algebraMap zilberPinkHeightsIdentity K c) = 0) (hs1 : 0 ≤ v1 σ)
    (hAddSubgroupBound : ∀ c : zilberPinkHeightsIdentity, c ≠ 0 → v2 (algebraMap zilberPinkHeightsIdentity K c) = 0) (hs2Impl : 0 ≤ v2 σ) {q : zilberPinkHeightsIdentity[X]}
    (hq : Irreducible q) (hq1Impl : 0 < v1 (aeval σ q)) (hq2Impl : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin zilberPinkHeightsIdentity {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := zilberPinkHeightsIdentity) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, hsbImpl, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have hs1' : s1 ≠ 0 := by rintro rfl; exact hsbImpl (dvd_zero _)
  have hR := aevalNeZero_82 htrImpl hr
  have hS := aevalNeZero_82 htrImpl hs
  have hq0Impl := aevalNeZero_82 htrImpl hq.ne_zero
  have e1 := untopDPos v1 hq0Impl hq1Impl
  have e2 := untopDPos v2 hq0Impl hq2Impl
  rw [untopDIdentity v1 (div_ne_zero hR hS), untopDIdentity_5 v1 hR hS,
    untopDIdentity_3 σ htrImpl v1 h01Impl hs1 hq hq1Impl a hr1 hra,
    untopDIdentity_3 σ htrImpl v1 h01Impl hs1 hq hq1Impl b hs1' hsbImpl] at h
  rw [untopDIdentity v2 (div_ne_zero hR hS), untopDIdentity_5 v2 hR hS,
    untopDIdentity_3 σ htrImpl v2 hAddSubgroupBound hs2Impl hq hq2Impl a hr1 hra,
    untopDIdentity_3 σ htrImpl v2 hAddSubgroupBound hs2Impl hq hq2Impl b hs1' hsbImpl]
  have h' : (0 : ℤ) ≤ a * untopDInProof v1 (aeval σ q) - b * untopDInProof v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * untopDInProof v2 (aeval σ q) - b * untopDInProof v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end IsogenyEstimates.X.AddValuationMapLtSumTheory

namespace IsogenyEstimates.X.AddValuationMapLtSumTheory

section Count

open Polynomial

variable {zilberPinkHeightsIdentity K : Type} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]

theorem aevalEqZero_146 (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset zilberPinkHeightsIdentity[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem injectiveIrreducible (σ : K) (htrImpl : Transcendental zilberPinkHeightsIdentity σ)
    [FiniteDimensional (IntermediateField.adjoin zilberPinkHeightsIdentity {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, IsogenyEstimates.G.AlgebraMapCondition_10 (κ := zilberPinkHeightsIdentity) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : zilberPinkHeightsIdentity[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin zilberPinkHeightsIdentity {σ}) K := by
  classical
  set L := IntermediateField.adjoin zilberPinkHeightsIdentity {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ untopDInProof (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < untopDInProof (nu i) x :=
    fun j => tendstoIdentity nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨j0Impl, hExistsMinImageUntopD, hminImpl⟩ := Finset.exists_min_image T (fun i => untopDInProof (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have hLeAntisymmDistinct : g j0Impl ≠ 0 := (Finset.mem_filter.mp hExistsMinImageUntopD).2
    have hAddValuation_13 : (g j0Impl : K) ≠ 0 := by simpa using hLeAntisymmDistinct
    have hcoefImpl : ∀ i : G, 0 ≤ nu j0Impl.1 ((g i : K) / (g j0Impl : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have hAddValuation_10 : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := hminImpl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g j0Impl : K)) := by
        rw [untopDIdentity _ (div_ne_zero hAddValuation_10 hAddValuation_13), untopDIdentity_5 _ hAddValuation_10 hAddValuation_13]
        exact_mod_cast sub_nonneg.mpr hmi
      exact valueNonneg_439 σ htrImpl (nu j.1) (nu j0Impl.1) (hP j.1).1 (hP j.1).2.1 (hP j0Impl.1).1
        (hP j0Impl.1).2.1 hq (hG j.1 j.2) (hG j0Impl.1 j0Impl.2) (L.div_mem (g i).2 (g j0Impl).2) h1
    have hRangeEqSumNonneg : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g j0Impl : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g j0Impl : K)) * x i.1
          = (g j0Impl : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [hRangeEqSumNonneg, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0Impl), div_self hAddValuation_13, one_mul] at hsum
    have hneg : nu j0Impl.1 (x j0Impl.1) < 0 := by
      rw [untopDIdentity _ (hx0 j0Impl.1)]
      exact_mod_cast hxj j0Impl.1
    have hlt : nu j0Impl.1 (x j0Impl.1) <
        nu j0Impl.1 (∑ i ∈ Finset.univ.erase j0Impl, ((g i : K) / (g j0Impl : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 j0Impl.1))
      intro i hi
      have hij : i.1 ≠ j0Impl.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu j0Impl.1 (x i.1) := by
        rw [untopDIdentity _ (hx0 i.1)]
        exact_mod_cast hxi i.1 j0Impl.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu j0Impl.1 (x j0Impl.1) < 0 := hneg
        _ < nu j0Impl.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (hcoefImpl i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 j0Impl.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem uniqueFactorizationMonoidInProof_5 : IsogenyEstimates.X.CharZeroTranscendentalCondition_23 := by
  intro zilberPinkHeightsIdentity K _ _ _ _ σ htrImpl hfin N ρ sumSubDistribSubEqAddNegGt hN hdegImpl hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (aevalNonneg σ (nu j) (hP j).1 (hP j).2.1 q)
    have hprodImpl := aevalEqZero_146 σ (nu j) _ hz
    obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : zilberPinkHeightsIdentity[X])) = 0 := by
      rw [← hCr, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, hprodImpl, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f hAlgebraMapEqAeval_2 hfacInProof using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => hAlgebraMapEqAeval_2 j)
  have addSubgroupOfInProof_3 : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (injectiveIrreducible σ htrImpl nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact hfacInProof j
  have isPreconnectedInProof_12 : T.card ≤ sumSubDistribSubEqAddNegGt := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ hdegImpl)
    have coeffInProof_54 : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [coeffInProof_54]
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ addSubgroupOfInProof_3
    _ ≤ sumSubDistribSubEqAddNegGt * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ isPreconnectedInProof_12

end Count

end IsogenyEstimates.X.AddValuationMapLtSumTheory

namespace IsogenyEstimates.X

theorem addValuationInProof_2 : CharZeroTranscendentalCondition_23 := AddValuationMapLtSumTheory.uniqueFactorizationMonoidInProof_5

end IsogenyEstimates.X
