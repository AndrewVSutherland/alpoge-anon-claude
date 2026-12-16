module

public import P.ArtinLFunctions.TestFunctionApproximation.TargetDiv
public import P.ArtinLFunctions.TestFunctionApproximation.ExpLeCard

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory.IccAddIccCompEVariationOnLeTheory

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

namespace IccAddIccCompEVariationOnLeTheory_2

theorem eVariationOnBound_4 (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun u => g u - h u) s ≤ eVariationOn g s + eVariationOn h s := by
  refine iSup_le fun p => ?_
  calc _ ≤ ∑ i ∈ Finset.range p.1, (edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) +
        edist (h (p.2.1 (i + 1))) (h (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

theorem eVariationOnLeENNReal_6 {h : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ K * |x - y|) :
    eVariationOn h (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  have hL : LipschitzOnWith (Real.toNNReal K) h (Set.Icc a b) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      simpa only [Real.dist_eq] using hl x hx y hy
  have h1 := hL.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
  have h2 : eVariationOn id (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    simpa only [Set.univ_inter] using eVariationOn_id (s := Set.univ) (Set.mem_univ a) (Set.mem_univ b)
  rw [h2, Function.comp_id] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK]
  rfl

theorem eVariationOnLeENNReal_5 {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x < b → g x = k) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal |g b - k| := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  have ga : g a = k := hg a le_rfl hab'
  have key : ∀ x ∈ Set.Icc a b, x < b → g x = k := fun x hx hxb => hg x hx.1 hxb
  rcases le_total k (g b) with h | h
  · have hm : MonotoneOn g (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · rw [key x hx hxb]
          exact h
      · rw [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    rw [h1, ga]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have hm : MonotoneOn (fun x => -g x) (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · simp only [key x hx hxb]
          exact neg_le_neg h
      · simp only [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb, le_refl]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    have h2 := eVariationOnBound_4 (fun _ => (0 : ℝ)) (fun x => -g x) (Set.Icc a b)
    simp only [zero_sub, neg_neg] at h2
    rw [eVariationOn.constant_on (f := fun _ : ℝ => (0 : ℝ)) (s := Set.Icc a b)
      (Set.subsingleton_of_forall_eq 0 (by rintro _ ⟨x, -, rfl⟩; rfl)),
      zero_add, h1, ga] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_sub_comm]
    exact le_of_eq_of_le (by ring) (le_abs_self _)

theorem eVariationOnLeRange (g : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) :
    eVariationOn g (Set.Icc 0 ((n : ℝ) * Δ)) ≤
      ∑ r ∈ Finset.range n, eVariationOn g (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := 0) (b := (n : ℝ) * Δ)
      (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at h
    push_cast
    rw [← h]
    exact add_le_add ih le_rfl

end IccAddIccCompEVariationOnLeTheory_2

open IccAddIccCompEVariationOnLeTheory_2 in
theorem eVariationOnLeENNReal_2 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (hValueNonneg_26 : 0 < Δ) (hLe_59 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    eVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (20 * (1 + |γ|) * (1 + logInProof_27 u0 T)) := by
  have hEVariationOn : 0 < u0 := by linarith
  have hL0Impl : 0 ≤ 2 + |γ| := by positivity
  have hR0Impl : (0 : ℝ) ≤ R * Δ := by positivity
  have hT0Impl : 0 ≤ T := le_trans hR0Impl hRT
  have hM0Impl : 0 ≤ logInProof_27 u0 T := by
    unfold logInProof_27
    refine mul_nonneg hEVariationOn.le (Real.log_nonneg ?_)
    have : 0 ≤ T / u0 := div_nonneg hT0Impl hEVariationOn.le
    linarith
  have hb1 : ∀ a : ℝ, 0 ≤ a → u0 / (u0 + a) ≤ 1 := fun a ha =>
    (div_le_one (by linarith)).2 (by linarith)
  have hb0Impl : ∀ a : ℝ, 0 ≤ a → 0 ≤ u0 / (u0 + a) := fun a ha => div_nonneg hEVariationOn.le (by linarith)
  have hLogLeZ : ∀ z : ℝ, (R : ℝ) * Δ ≤ z → rangeTarget γ ψ u0 T Δ R τ z = 0 := by
    intro z hz
    refine NormExpIMulOfRealSubOneLeMonoFunTheory.valueEqZero_334 γ ψ u0 T Δ R τ fun r hr h => ?_
    have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    nlinarith [h.2]
  have hlip : ∀ a c : ℝ, 0 ≤ a → c ≤ T → ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c,
      |target γ ψ u0 T τ x - target γ ψ u0 T τ y| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |x - y| :=
    fun a c ha hc x hx y hy =>
      NormExpIMulOfRealSubOneLeMonoFunTheory.targetCexp hψ hu0 ha hx.1 (hx.2.trans hc) hy.1 (hy.2.trans hc) τ
  have hrestImpl : eVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc ((R : ℝ) * Δ) T) ≤ ENNReal.ofReal ((2 + |γ|) * 2) := by
    refine (eVariationOnLeENNReal_6 hL0Impl fun x hx y hy => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith) hL0Impl))
    rw [hLogLeZ x hx.1, hLogLeZ y hy.1, show (0 : ℝ) - target γ ψ u0 T τ x - (0 - target γ ψ u0 T τ y) =
      -(target γ ψ u0 T τ x - target γ ψ u0 T τ y) by ring, abs_neg]
    refine (hlip _ _ hR0Impl le_rfl x hx y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL0Impl (hb1 _ hR0Impl)) (abs_nonneg _)
  have hAddBound_51 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ ≤ T →
      eVariationOn (target γ ψ u0 T τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal ((2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have h := eVariationOnLeENNReal_6
      (mul_nonneg hL0Impl (hb0Impl ((r : ℝ) * Δ) (by positivity)))
      (hlip ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) (by positivity) hr)
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  have hcell : ∀ r : ℕ, r + 1 < R →
      eVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have hr2Impl : (r : ℝ) + 1 + 1 ≤ R := by exact_mod_cast hr
    have hr1 : ((r : ℝ) + 1 + 1) * Δ ≤ T := le_trans (by nlinarith) hRT
    have hr0 : ((r : ℝ) + 1) * Δ ≤ T := le_trans (by nlinarith) hr1
    have hab : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have hbmImpl : u0 / (u0 + ((r : ℝ) + 1) * Δ) ≤ u0 / (u0 + r * Δ) :=
      div_le_div_of_nonneg_left hEVariationOn.le (by positivity) (by nlinarith)
    have hS1 : eVariationOn (rangeTarget γ ψ u0 T Δ R τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (2 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (eVariationOnLeENNReal_5 hab fun x hx1 hx2 =>
        NormExpIMulOfRealSubOneLeMonoFunTheory.targetIdentity_2 γ ψ u0 T hValueNonneg_26 (by omega : r < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hMatrixZModEqZMod := NormExpIMulOfRealSubOneLeMonoFunTheory.targetIdentity_2 γ ψ u0 T hValueNonneg_26 hr τ (u := ((r : ℝ) + 1) * Δ)
        (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h1 := NormExpIMulOfRealSubOneLeMonoFunTheory.targetDiv (γ := γ) hψ hu0 hValueNonneg_26 (r := r + 1) (by push_cast; exact hr1) τ
        (u := ((r : ℝ) + 1) * Δ) (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h2 := NormExpIMulOfRealSubOneLeMonoFunTheory.targetDiv (γ := γ) hψ hu0 hValueNonneg_26 (r := r) hr0 τ (u := ((r : ℝ) + 1) * Δ)
        hab le_rfl
      push_cast at hMatrixZModEqZMod h1
      rw [hMatrixZModEqZMod]
      have h3 := abs_sub_le
        ((∫ v in ((r : ℝ) + 1) * Δ..((r : ℝ) + 1 + 1) * Δ, target γ ψ u0 T τ v) / Δ)
        (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))
        ((∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ)
      rw [abs_sub_comm (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))] at h3
      have h4 := mul_le_mul_of_nonneg_left hbmImpl (mul_nonneg hL0Impl hValueNonneg_26.le)
      nlinarith
    refine (eVariationOnBound_4 _ _ _).trans ?_
    refine (add_le_add hS1 (hAddBound_51 r hr0)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by have := hb0Impl (r * Δ) (by positivity); positivity)
      (by have := hb0Impl (r * Δ) (by positivity); positivity)]
    congr 1
    ring
  have hlast : ∀ n : ℕ, R = n + 1 →
      eVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤ ENNReal.ofReal (2 + (2 + |γ|)) := by
    intro n hn
    have idealAbsNorm_16 : (R : ℝ) = n + 1 := by rw [hn]; push_cast; ring
    have hn0Impl : ((n : ℝ) + 1) * Δ ≤ T := by rw [← idealAbsNorm_16]; exact hRT
    have hab : (n : ℝ) * Δ ≤ ((n : ℝ) + 1) * Δ := by nlinarith
    have hS1 : eVariationOn (rangeTarget γ ψ u0 T Δ R τ) (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal 2 := by
      refine (eVariationOnLeENNReal_5 hab fun x hx1 hx2 =>
        NormExpIMulOfRealSubOneLeMonoFunTheory.targetIdentity_2 γ ψ u0 T hValueNonneg_26 (by omega : n < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [hLogLeZ _ (by rw [idealAbsNorm_16]), zero_sub, abs_neg]
      obtain ⟨hc0, hc2Impl⟩ := NormExpIMulOfRealSubOneLeMonoFunTheory.targetNonneg_2 (γ := γ) hψ hEVariationOn T hValueNonneg_26 n τ
      rw [abs_of_nonneg hc0]
      exact hc2Impl
    refine (eVariationOnBound_4 _ _ _).trans ?_
    refine (add_le_add hS1 ((hAddBound_51 n hn0Impl).trans (ENNReal.ofReal_le_ofReal ?_))).trans
      (le_of_eq (ENNReal.ofReal_add (by norm_num) hL0Impl).symm)
    have := hb1 (n * Δ) (by positivity)
    have := hb0Impl (n * Δ) (by positivity)
    have : Δ * (u0 / (u0 + n * Δ)) ≤ 1 := by nlinarith
    nlinarith
  have hExpBound_13 : ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ≤ Δ + logInProof_27 u0 T :=
    subBound_12 hEVariationOn hValueNonneg_26 hT0Impl (by nlinarith)
  have hOneBound_24 : eVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc 0 ((R : ℝ) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ + logInProof_27 u0 T) + (2 + (2 + |γ|))) := by
    rcases Nat.eq_zero_or_eq_succ_pred R with hR | hR
    · rw [hR, Nat.cast_zero, zero_mul, Set.Icc_self,
        eVariationOn.subsingleton _ Set.subsingleton_singleton]
      exact bot_le
    set n := R.pred with natDegreeInProof_33
    have idealAbsNorm_16 : (R : ℝ) = n + 1 := by rw [hR]; push_cast; ring
    have hsplit := eVariationOn.Icc_add_Icc
      (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
      (b := (n : ℝ) * Δ) (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at hsplit
    rw [idealAbsNorm_16, ← hsplit]
    have hdescInProof_4 : eVariationOn (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 ((n : ℝ) * Δ)) ≤
          ENNReal.ofReal (∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (eVariationOnLeRange _ hValueNonneg_26.le n).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by
        have := hb0Impl (r * Δ) (by positivity); positivity]
      exact Finset.sum_le_sum fun r hr => hcell r (by rw [Finset.mem_range] at hr; omega)
    have hsum' : ∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ))) ≤
        3 * (2 + |γ|) * (Δ + logInProof_27 u0 T) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hExpBound_13) (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro r _ _
      have := hb0Impl (r * Δ) (by positivity)
      positivity
    refine (add_le_add (hdescInProof_4.trans (ENNReal.ofReal_le_ofReal hsum')) (hlast n hR)).trans
      (le_of_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hsplit := eVariationOn.Icc_add_Icc
    (fun u => rangeTarget γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
    (b := (R : ℝ) * Δ) (c := T) hR0Impl hRT (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  refine (add_le_add hOneBound_24 hrestImpl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg0 := abs_nonneg γ
  nlinarith [mul_nonneg hg0 hM0Impl]

end ArtinLSeries.IntervalIntegralEVariationOnTheory.IccAddIccCompEVariationOnLeTheory
