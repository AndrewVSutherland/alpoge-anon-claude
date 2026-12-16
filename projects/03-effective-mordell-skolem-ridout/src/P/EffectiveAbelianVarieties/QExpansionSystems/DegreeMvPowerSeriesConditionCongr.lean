import P.EffectiveAbelianVarieties.QExpansionSystems.Aeval
import P.EffectiveAbelianVarieties.QExpansionSystems.MvPowerSeriesIsOfFinOrder

namespace QExpansionSystems

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {F G : (σ → ℂ) → ℂ} {z : ℂ}

theorem DegreeMvPowerSeriesCondition.mono (h : DegreeMvPowerSeriesCondition H A F) (hAB : A ≤ B) : DegreeMvPowerSeriesCondition H B F := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, ha, fun d => (hc d).mono (Nat.pow_le_pow_right (by omega) hAB)⟩

theorem DegreeMvPowerSeriesCondition.congr (h : DegreeMvPowerSeriesCondition H A F) (hFG : ∀ ξ ∈ H, F ξ = G ξ) : DegreeMvPowerSeriesCondition H A G := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun ξ hξ => hFG ξ hξ ▸ ha ξ hξ, hc⟩

theorem DegreeMvPowerSeriesCondition.const (h : IsOfFinOrder z) : DegreeMvPowerSeriesCondition H 0 fun _ => z := by
  classical
  refine ⟨MvPowerSeries.C z, SummableExpCondition.const z, fun d => ?_⟩
  rw [pow_zero, MvPowerSeries.coeff_C]
  split_ifs
  · exact MultisetCardCondition.mvPowerSeries_13 h
  · exact MultisetCardCondition.aevalIff

theorem DegreeMvPowerSeriesCondition.mulGt_2 (hz : IsOfFinOrder z) (h : DegreeMvPowerSeriesCondition H A F) : DegreeMvPowerSeriesCondition H A fun ξ => z * F ξ := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨MvPowerSeries.C z * a, (SummableExpCondition.const z).mul ha, fun d => ?_⟩
  rw [MvPowerSeries.coeff_C_mul]
  simpa only [one_mul] using (MultisetCardCondition.mvPowerSeries_13 hz).mul (hc d)

theorem DegreeMvPowerSeriesCondition.existsCharZeroIsAlgClosed (h : DegreeMvPowerSeriesCondition H A F) : DegreeMvPowerSeriesCondition H A fun ξ => -F ξ := by
  have hz : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
  exact (h.mulGt_2 hz).congr fun ξ _ => neg_one_mul (F ξ)

theorem DegreeMvPowerSeriesCondition.mul (hF : DegreeMvPowerSeriesCondition H A F) (hG : DegreeMvPowerSeriesCondition H B G) :
    DegreeMvPowerSeriesCondition H (A + B + Fintype.card σ) fun ξ => F ξ * G ξ := by
  obtain ⟨a, ha, hca⟩ := hF
  obtain ⟨b, hb, hcb⟩ := hG
  exact ⟨a * b, ha.mul hb, degreeCard_2 hca hcb⟩

private theorem cardGt_15 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i ∈ s, DegreeMvPowerSeriesCondition H A (F i)) :
    ∃ a, SummableExpCondition H a (fun ξ => ∑ i ∈ s, F i ξ) ∧
      ∀ d, MultisetCardCondition (s.card * (d.degree + 2) ^ A) (MvPowerSeries.coeff d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPowerSeries.C 0, by simpa using SummableExpCondition.const (H := H) 0, fun d => ?_⟩
    simpa using MultisetCardCondition.aevalIff
  | insert i s hi ih =>
    obtain ⟨a, ha, hca⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hcb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, by simpa only [Finset.sum_insert hi] using ha.add hb, fun d => ?_⟩
    rw [map_add, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (hca d).add (hcb d)

theorem DegreeMvPowerSeriesCondition.mprInProof {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, DegreeMvPowerSeriesCondition H A (F i)) :
    DegreeMvPowerSeriesCondition H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := cardGt_15 h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem DegreeMvPowerSeriesCondition.inlMemInr {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, DegreeMvPowerSeriesCondition H A (F i)) :
    DegreeMvPowerSeriesCondition H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegreeMvPowerSeriesCondition.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem DegreeMvPowerSeriesCondition.pow (h : DegreeMvPowerSeriesCondition H A F) (k : ℕ) :
    DegreeMvPowerSeriesCondition H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using DegreeMvPowerSeriesCondition.inlMemInr (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem DegreeMvPowerSeriesCondition.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, DegreeMvPowerSeriesCondition H A fun ξ => F ξ i j) :
    DegreeMvPowerSeriesCondition H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ => (F ξ).det := by
  have htermImpl : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      DegreeMvPowerSeriesCondition H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i, F ξ (p i) i := by
    intro p _
    have hp := DegreeMvPowerSeriesCondition.inlMemInr (s := Finset.univ) (F := fun i ξ => F ξ (p i) i) fun i _ => h (p i) i
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
    · exact hp.congr fun ξ _ => by rw [e, one_smul]
    · exact hp.existsCharZeroIsAlgClosed.congr fun ξ _ => by rw [e, Units.neg_smul, one_smul]
  have hs := DegreeMvPowerSeriesCondition.mprInProof htermImpl
  rw [Finset.card_univ, Fintype.card_perm] at hs
  exact hs.congr fun ξ _ => (Matrix.det_apply (F ξ)).symm

end QExpansionSystems
