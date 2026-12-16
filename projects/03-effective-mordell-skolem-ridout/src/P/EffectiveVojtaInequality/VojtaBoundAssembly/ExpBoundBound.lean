module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.DisjointUnion

@[expose] public section

noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset

section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}

theorem orderIdentity_2 (hx : x ≠ 0) (hy : y ≠ 0) : valuationIdentity v (x * y) = valuationIdentity v x + valuationIdentity v y := by
  rw [valuationIdentity, valuationIdentity, valuationIdentity, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]

theorem orderIdentity (x : K) : valuationIdentity v x⁻¹ = -valuationIdentity v x := by rw [valuationIdentity, valuationIdentity, map_inv₀, WithZero.log_inv]

theorem valuationIdentityIdentity_2 (hx : x ≠ 0) (hy : y ≠ 0) : valuationIdentity v (x / y) = valuationIdentity v x - valuationIdentity v y := by
  rw [div_eq_mul_inv, orderIdentity_2 v hx (inv_ne_zero hy), orderIdentity, sub_eq_add_neg]

theorem valuationIdentityIdentity_6 (x : K) : valuationIdentity v (-x) = valuationIdentity v x := by rw [valuationIdentity, valuationIdentity, v.map_neg]

theorem valuationIdentityIffWithZero (hx : x ≠ 0) (m : ℤ) : m ≤ valuationIdentity v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [valuationIdentity, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]

theorem valuationIdentityIff_9 (hx : x ≠ 0) : valuationIdentity v x = 0 ↔ v x = 1 := by
  rw [valuationIdentity, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]

theorem mLeValuationIdentity {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ valuationIdentity v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ valuationIdentity v (∑ i ∈ s, z i) := by
  refine (valuationIdentityIffWithZero v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (valuationIdentityIffWithZero v hz m).1 (h i hi hz)

theorem valuationIdentityIdentity_9 (hx : x ≠ 0) (hy : y ≠ 0) (h : valuationIdentity v x < valuationIdentity v y) : x + y ≠ 0 ∧ valuationIdentity v (x + y) = valuationIdentity v x := by
  have hvImpl : v y < v x := by
    rw [valuationIdentity, valuationIdentity, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left hvImpl
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [valuationIdentity, valuationIdentity, this]⟩

theorem stepBoundNonneg (t t' : K) : 0 ≤ stepBoundInProof_2 v t t' := le_max_left _ _

end Order

namespace CountableCardCondition
variable {K : Type} [Field K] (X : CountableCardCondition K) {u u' u'' : K}

theorem lamNeZero (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.hGrpOverEqOne u h)

theorem grpOverIdentity_42 (h : u ∈ X.Γ) : X.grpOver u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.hGrpOverEqOne u h)

theorem sizeNonneg (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)

theorem sizeEqValuationIdentity (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|valuationIdentity (X.val p) u - valuationIdentity (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, valuationIdentityIdentity_2 _ h h']

theorem sizeIdentity_20 (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.sizeEqValuationIdentity h h', X.sizeEqValuationIdentity h' h, abs_sub_comm]

theorem sizeBound_30 (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.sizeEqValuationIdentity h h'', X.sizeEqValuationIdentity h h', X.sizeEqValuationIdentity h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)

theorem sizeLeComputableGt {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.computableGt_3 z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.sizeNonneg _) (mem_univ i)

end CountableCardCondition

section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}

theorem eNonneg_2 (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ disjointUnionImpl b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem disjointUnionEqSum (b : ι → K → ℝ) (Y : Finset K) : disjointUnionImpl b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm

theorem FilterCondition_2.disjointUnionBound {A : Finset K} (h : FilterCondition_2 A b) : disjointUnionImpl b A ≤ Fintype.card ι := by
  simpa [disjointUnionImpl] using sum_le_card_nsmul univ (fun i => eNNRealLeMetric (b i) A) 1 fun i _ => (h i).2

theorem expBoundBound_5 {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : expBound b Z ≤ ∑ k ∈ s, expBound b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc expBound b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, expBound b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z

end Weights

end Corollaries.LaplacianWNonnegTheory
