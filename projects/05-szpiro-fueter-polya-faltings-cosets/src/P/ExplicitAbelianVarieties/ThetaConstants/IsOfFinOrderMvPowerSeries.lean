import P.ExplicitAbelianVarieties.ThetaConstants.Aeval
import P.ExplicitAbelianVarieties.ThetaConstants.Shift

namespace QExpansionSystems

open MvPolynomial

variable {K : Type} [CommRing K] {m n : ℕ} {z w : K}

theorem MultisetCardCondition.mono (h : MultisetCardCondition m z) (hmn : m ≤ n) : MultisetCardCondition n z := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hmn, h2, h3⟩

theorem MultisetCardCondition.aevalIff : MultisetCardCondition n (0 : K) := by
  exact ⟨0, by simp, by simp, by simp⟩

theorem MultisetCardCondition.mvPowerSeries_13 (h : IsOfFinOrder z) : MultisetCardCondition 1 z := by
  exact ⟨{z}, by simp, by simpa using h, by simp⟩

theorem MultisetCardCondition.natAbsMvPolynomial (k : ℤ) : MultisetCardCondition k.natAbs (k : K) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  obtain ⟨a, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨Multiset.replicate a 1, by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ IsOfFinOrder.one, by simp⟩
  · exact ⟨Multiset.replicate a (-1), by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ hneg, by simp⟩

theorem MultisetCardCondition.add (hz : MultisetCardCondition m z) (hw : MultisetCardCondition n w) : MultisetCardCondition (m + n) (z + w) := by
  obtain ⟨l, h1, h2, h3⟩ := hz
  obtain ⟨l', h1Impl, h2', h3Impl⟩ := hw
  refine ⟨l + l', by simpa using Nat.add_le_add h1 h1Impl, fun ζ hζ => ?_, by simp [h3, h3Impl]⟩
  rcases Multiset.mem_add.1 hζ with h | h
  exacts [h2 ζ h, h2' ζ h]

theorem MultisetCardCondition.mul (hz : MultisetCardCondition m z) (hw : MultisetCardCondition n w) : MultisetCardCondition (m * n) (z * w) := by
  obtain ⟨l, h1, h2, rfl⟩ := hz
  obtain ⟨l', h1Impl, h2', rfl⟩ := hw
  refine ⟨l.bind fun x => l'.map fun y => x * y, ?_, fun ζ hζ => ?_, ?_⟩
  · simpa [Multiset.card_bind] using Nat.mul_le_mul h1 h1Impl
  · obtain ⟨x, hx, hζ⟩ := Multiset.mem_bind.1 hζ
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hζ
    exact (h2 x hx).mul (h2' y hy)
  · rw [Multiset.sum_bind]
    simp only [Multiset.sum_map_mul_left (f := fun y : K => y), Multiset.map_id']
    rw [Multiset.sum_map_mul_right (f := fun y : K => y), Multiset.map_id']

theorem MultisetCardCondition.existsCharZeroIsAlgClosed (hz : MultisetCardCondition m z) : MultisetCardCondition m (-z) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  simpa using (MultisetCardCondition.mvPowerSeries_13 hneg).mul hz

theorem MultisetCardCondition.mprInProof {ι : Type} {s : Finset ι} {z : ι → K} (h : ∀ i ∈ s, MultisetCardCondition n (z i)) :
    MultisetCardCondition (s.card * n) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MultisetCardCondition.aevalIff
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm _ n]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem MultisetCardCondition.isNonarchimedeanInProof_2 {K : Type} [Field K] {z : K} (h : MultisetCardCondition n z) (v : AbsoluteValue K ℝ) :
    v z ≤ n ∧ (IsNonarchimedean v → v z ≤ 1) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  have honeImpl : ∀ ζ ∈ l, v ζ = 1 := fun ζ hζ => by
    obtain ⟨k, hk, hPowIdentity_197⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2 ζ hζ)
    have : v ζ ^ k = 1 := by rw [← map_pow, hPowIdentity_197, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg ζ) hk.ne').1 this
  have key : v l.sum ≤ l.card ∧ (IsNonarchimedean v → v l.sum ≤ 1) := by
    clear h1 h2
    induction l using Multiset.induction_on with
    | empty => simp
    | cons x l ih =>
      obtain ⟨ih1, ih2⟩ := ih fun ζ hζ => honeImpl ζ (Multiset.mem_cons_of_mem hζ)
      have hx := honeImpl x (Multiset.mem_cons_self x l)
      rw [Multiset.sum_cons, Multiset.card_cons]
      refine ⟨?_, fun hvImpl => (hvImpl x l.sum).trans (max_le hx.le (ih2 hvImpl))⟩
      have := v.add_le x l.sum
      push_cast
      linarith
  exact ⟨key.1.trans (by exact_mod_cast h1), key.2⟩

variable {σ : Type} [Fintype σ] {A B : ℕ}

private theorem hasAntidiagonalLeDegree [DecidableEq σ] (d : σ →₀ ℕ) :
    (Finset.HasAntidiagonal.antidiagonal d).card ≤ (d.degree + 2) ^ Fintype.card σ := by
  have h : (Finset.HasAntidiagonal.antidiagonal d).card ≤
      (Fintype.piFinset fun _ : σ => Finset.range (d.degree + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⇑p.1) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_)
      have h1 : p.1 j + p.2 j = d j := by rw [← hp', Finsupp.add_apply]
      have h2 : d j ≤ d.degree := Finsupp.le_degree j d
      show p.1 j < d.degree + 2
      omega
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hq' : q.1 + q.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h1 : p.1 = q.1 := DFunLike.coe_injective hpq
      exact Prod.ext h1 (add_left_cancel (a := q.1) (by rw [hq', ← h1, hp']))
  simpa using h

theorem degreeCard_2 {a b : MvPowerSeries σ ℂ}
    (ha : ∀ d, MultisetCardCondition ((d.degree + 2) ^ A) (MvPowerSeries.coeff d a))
    (hb : ∀ d, MultisetCardCondition ((d.degree + 2) ^ B) (MvPowerSeries.coeff d b)) (d : σ →₀ ℕ) :
    MultisetCardCondition ((d.degree + 2) ^ (A + B + Fintype.card σ)) (MvPowerSeries.coeff d (a * b)) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  have htermImpl : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d, MultisetCardCondition ((d.degree + 2) ^ (A + B))
      (MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff p.2 b) := fun p hp => by
    have hd : p.1.degree + p.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    refine ((ha p.1).mul (hb p.2)).mono ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  refine (MultisetCardCondition.mprInProof htermImpl).mono ?_
  rw [pow_add _ (A + B), mul_comm]
  exact Nat.mul_le_mul_left _ (hasAntidiagonalLeDegree d)

theorem degreeCard {ι : Type} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i d, MultisetCardCondition ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (a i))) (e : ι →₀ ℕ)
      (d : σ →₀ ℕ) :
    MultisetCardCondition ((d.degree + 2) ^ (e.degree * (B + Fintype.card σ)))
      (MvPowerSeries.coeff d (aeval a (monomial e (1 : ℂ)))) := by
  classical
  induction hk : e.degree generalizing e d with
  | zero =>
    obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 hk
    have h1 : aeval a (monomial (0 : ι →₀ ℕ) (1 : ℂ)) = 1 := map_one _
    rw [h1, MvPowerSeries.coeff_one, zero_mul, pow_zero]
    split_ifs
    exacts [MultisetCardCondition.mvPowerSeries_13 IsOfFinOrder.one, MultisetCardCondition.aevalIff]
  | succ k ih =>
    have he : e ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 he
    have hle : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    obtain ⟨e', rfl⟩ := exists_add_of_le hle
    have hk' : e'.degree = k := by
      rw [map_add, Finsupp.degree_single] at hk
      omega
    have h1 : aeval a (monomial (Finsupp.single i 1 + e') (1 : ℂ)) = a i * aeval a
      (monomial e' (1 : ℂ)) := by
      rw [monomial_single_add, map_mul, pow_one, aeval_X]
    rw [h1]
    refine (degreeCard_2 (ha i) (fun d => ih e' d hk') d).mono (le_of_eq ?_)
    congr 1
    ring

end QExpansionSystems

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

theorem DegreeMvPowerSeriesCondition.mulGt_2 (hz : IsOfFinOrder z) (h : DegreeMvPowerSeriesCondition H A F) :
    DegreeMvPowerSeriesCondition H A fun ξ => z * F ξ := by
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

theorem DegreeMvPowerSeriesCondition.mprInProof {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s,
    DegreeMvPowerSeriesCondition H A (F i)) :
    DegreeMvPowerSeriesCondition H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := cardGt_15 h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem DegreeMvPowerSeriesCondition.inlMemInr {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s,
    DegreeMvPowerSeriesCondition H A (F i)) :
    DegreeMvPowerSeriesCondition H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegreeMvPowerSeriesCondition.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem DegreeMvPowerSeriesCondition.pow (h : DegreeMvPowerSeriesCondition H A F) (k : ℕ) :
    DegreeMvPowerSeriesCondition H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using DegreeMvPowerSeriesCondition.inlMemInr (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem DegreeMvPowerSeriesCondition.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, DegreeMvPowerSeriesCondition H A fun ξ => F ξ i j) :
    DegreeMvPowerSeriesCondition H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ =>
      (F ξ).det := by
  have htermImpl : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      DegreeMvPowerSeriesCondition H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i,
        F ξ (p i) i := by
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

namespace QExpansionSystems

open Complex MvPolynomial

private theorem pNeIsHomogeneous {τ ρ : Type} [Fintype τ] [Fintype ρ] {e D : ℕ}
    (hD : Fintype.card τ * e ≤ D)
    (hρ : Fintype.card ρ < (e + 1) ^ Fintype.card τ) (T : MvPolynomial (Option τ) ℂ →ₗ[ℂ] (ρ → ℂ)) :
    ∃ P, P ≠ 0 ∧ P.IsHomogeneous D ∧ T P = 0 := by
  classical
  let ex : (τ → Fin (e + 1)) → Option τ →₀ ℕ := fun m =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim (D - ∑ j, (m j : ℕ)) fun j => m j
  have inj : Function.Injective ex :=
    fun m m' h => funext fun j => Fin.ext (DFunLike.congr_fun h (some j))
  have deg : ∀ m, (ex m).degree = D := fun m => by
    have : ∑ j, (m j : ℕ) ≤ D := (Finset.sum_le_card_nsmul _ _ e fun j _ => (m j).is_le).trans hD
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel this
  let Φ := Fintype.linearCombination ℂ fun m => (monomial (ex m) 1 : MvPolynomial (Option τ) ℂ)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T ∘ₗ Φ) (by simpa using hρ))
  refine ⟨Φ c, fun h => c0 (funext fun m => ?_), ?_, hc⟩
  · simpa [Φ, Fintype.linearCombination_apply, coeff_sum, coeff_monomial, inj.eq_iff] using
      congrArg (fun P => P.coeff (ex m)) h
  · rw [Fintype.linearCombination_apply]
    exact IsHomogeneous.sum _ _ _ fun m _ =>
      (homogeneousSubmodule _ ℂ D).smul_mem _ (isHomogeneous_monomial _ (deg m))

private theorem powStrictBound_14 {B g n e : ℕ} (hg : g ≤ B) (hn : n ≤ B)
    (he : B * (B ^ 2 * (B + 1) + 1) ^ B < e) :
    n * (B ^ 2 * ((B + 1) * e) + 1) ^ g < (e + 1) ^ (g + 1) := by
  have e0 : 0 < e := he.trans_le' (Nat.zero_le _)
  calc n * (B ^ 2 * ((B + 1) * e) + 1) ^ g ≤ B * ((B ^ 2 * (B + 1) + 1) * e) ^ g := by
        gcongr
        nlinarith
    _ ≤ B * (B ^ 2 * (B + 1) + 1) ^ B * e ^ g := by
        rw [mul_pow, ← mul_assoc]
        gcongr
    _ < e * e ^ g := by gcongr
    _ ≤ (e + 1) ^ (g + 1) := by
        rw [← pow_succ']
        gcongr
        exact e.le_succ

theorem mvPolynomialSingle : SystemMvPolynomialCondition := by
  classical
  intro σ ι S _ _ _ B Y L
  let l : Option (Option σ) → MvPolynomial ι ℂ := fun o => ∑ i, C (L (Pi.single i 1) o) * X i
  have hl : ∀ o, (l o).IsHomogeneous 1 := fun o =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have hL : ∀ p, (fun o => eval p (l o)) = L p := fun p => funext fun o => by
    conv_rhs => rw [pi_eq_sum_univ' p]
    simp [l, mul_comm]
  let T : MvPolynomial (Option (Option σ)) ℂ →ₗ[ℂ] (S × (σ → Fin (B ^ 2 * systemInProof B + 1)) →
    ℂ) :=
    LinearMap.pi fun r => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j =>
      (r.2 j : ℕ)) ∘ₗ
      (aeval (Y.rootIff r.1)).toLinearMap ∘ₗ (aeval l).toLinearMap
  obtain ⟨P, P0, hP, hT⟩ :=
    pNeIsHomogeneous (e := B * (B ^ 2 * (B + 1) + 1) ^ B + 1) (D := systemInProof B)
    (Nat.mul_le_mul_right _ (by simpa using Y.cardLePow_3))
    (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
      exact powStrictBound_14 Y.cardLePow_3 Y.cardBound_10 (Nat.lt_succ_self _)) T
  refine ⟨P, P0, hP, fun p hp => ?_⟩
  have h := Y.evalEqZero_9 (P := aeval l P) (k := systemInProof B) (by simpa using hP.aeval l hl)
    (fun s d hd => by
      have := congrFun hT (s, fun j => ⟨d j, Nat.lt_succ_of_le ((Finsupp.le_degree j d).trans hd)⟩)
      simpa [T] using this) p hp
  rwa [← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval, ← RingHom.coe_coe,
    coe_aeval_eq_eval,
    show (fun o => aeval p (l o)) = L p from hL p] at h

end QExpansionSystems

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix QExpansionSystems

theorem addGtSum {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {c : Λ → ℂ} {n : Λ →
    σ →₀ ℕ}
    (hc : ∀ l, MultisetCardCondition (((n l).degree + 2) ^ A) (c l))
    (hn : ∀ d, ∃ s : Finset Λ, s.card ≤ (d.degree + 2) ^ B ∧ ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * expInProof_13 (n l) ξ) :
    DegreeMvPowerSeriesCondition H (A + B) fun ξ => ∑' l, c l * expInProof_13 (n l) ξ := by
  choose s hcard hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun ξ hξ => ?_, fun d => ?_⟩
  · refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
    convert hasSum_fintype _ using 1
    change (∑ x : {l // n l = d}, c x) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  · refine (MultisetCardCondition.mprInProof (n := (d.degree + 2) ^ A) fun x _ => by simpa [x.2] using hc x.1).mono ?_
    rw [pow_add, mul_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (hcard d))
    simpa using Fintype.card_le_of_injective _ (hi d)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def kindInProof (v : ν → ℤ) : Sym2 ν →₀ ℕ := Finsupp.equivFunOnFinite.symm
  (Sym2.lift ⟨fun i j => (v i + v j).natAbs ^ 2, fun i j => by simp only [add_comm]⟩)

omit [DecidableEq ν] in
private theorem natAbsIdentity_13 (v : ν → ℤ) (i j : ν) :
    kindInProof v s(i, j) = (v i + v j).natAbs ^ 2 := rfl

omit [DecidableEq ν] in
private theorem natAbsLeDegree_2 (v : ν → ℤ) (i : ν) : (v i).natAbs ≤ (kindInProof v).degree := by
  refine le_trans ?_ (Finsupp.le_degree s(i, i) _)
  rw [natAbsIdentity_13]
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

theorem sumIdentity_67 {M : ℕ} {x : ν → ℂ} {v : ν → ℤ} (h : ∀ i, M * x i = v i) (ξ : Sym2 ν → ℂ) :
    x ⬝ᵥ matrixInProof_94 M ξ *ᵥ x = ∑ s, kindInProof v s * ξ s := by
  let a : ν × ν → ℂ :=
    fun p => v p.1 * v p.2 + v p.1 ^ 2 + if p.1 = p.2 then 2 * (v p.1 : ℂ) ^ 2 else 0
  have h1 : x ⬝ᵥ matrixInProof_94 M ξ *ᵥ x = ∑ p : ν × ν, a p * ξ s(p.1, p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [matrixInProof_94, mulVec, dotProduct, of_apply, a, mul_add, add_mul, Finset.sum_add_distrib,
      ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← h, Finset.mul_sum,
        Finset.sum_mul]
    rw [add_assoc, add_comm (∑ k, (M * x i) ^ 2 * ξ s(i, k))]
    congr 2
    · exact funext fun j => by ring
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, ← Finset.sum_fiberwise Finset.univ fun p : ν × ν => s(p.1, p.2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction s using Sym2.ind with
  | h i j =>
    have h2 : (Finset.univ.filter fun p : ν × ν => s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} := by
      ext p
      simp [Prod.ext_iff]
    have h3 : ((kindInProof v s(i, j) : ℕ) : ℂ) = (v i + v j) ^ 2 := by
      rw [natAbsIdentity_13, ← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
      push_cast
      rfl
    rw [h2, h3]
    obtain rfl | hij := eq_or_ne i j
    · simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, a,
        ite_true]
      ring
    · rw [Finset.sum_pair fun e => hij (congrArg Prod.fst e)]
      simp only [a, ite_eq_right hij, ite_eq_right hij.symm, Sym2.eq_swap (a := j)]
      ring

omit [DecidableEq ν] in
theorem isOfFinOrderPhase {M : ℕ} (b : FactorialCarrier ν M) (l : ν → ℤ) :
    IsOfFinOrder (expInProof_3 ((fun i => 2 * (l i : ℂ) + (explicitBounds_4 b).1 i) ⬝ᵥ explicitBounds_5
      (explicitBounds_4 b).2)) := by
  rw [expInProof_3, dotProduct, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => ?_
  have h0 := (b.1 i).pos
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I ((2 * l i * M + (b.1 i : ℕ)) *
    (b.2 i : ℕ))]
  congr 1
  simp only [explicitBounds_4, explicitBounds_5]
  push_cast
  field_simp

end

theorem lMemS {g M : ℕ} (b : FactorialCarrier (Fin g) M) (n : ℕ) : ∃ s : Finset (Fin g → ℤ),
    s.card ≤ (n + 2) ^ (2 * g) ∧ ∀ l, (∀ i, (M * l i + (b.1 i : ℕ) : ℤ).natAbs ≤ n) → l ∈ s := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n, ?_, fun l hl => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul,
      Int.card_Icc]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    push_cast
    nlinarith [Int.natCast_nonneg n]
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 : |M * l i + (b.1 i : ℕ)| ≤ (n : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hl i
    have h2 : ((b.1 i : ℕ) : ℤ) < M := by exact_mod_cast (b.1 i).2
    have h3 : (0 : ℤ) ≤ (b.1 i : ℕ) := Int.natCast_nonneg _
    refine le_trans ?_ h1
    rcases le_or_gt 0 (l i) with h | h
    · rw [abs_of_nonneg h]
      exact le_trans (by nlinarith) (le_abs_self _)
    · rw [abs_of_neg h]
      exact le_trans (by nlinarith) (neg_le_abs _)

theorem addGtTerm {g M A : ℕ} (b : FactorialCarrier (Fin g) M) {p : (Fin g → ℤ) →
    ℤ} {w : (Fin g → ℤ) → ℂ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) l, (∀ i, M * mvPolynomialPolynomial_4 (explicitBounds_4 b) l i = v i) → w l = p v)
    (hs : ∀ Ω, IsSymmPosDefCondition Ω → Summable fun l => w l * term Ω (explicitBounds_4 b) l) :
    DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} (A + 2 * g) fun ξ => ∑' l,
      w l * term (matrixInProof_94 M ξ) (explicitBounds_4 b) l := by
  have hM : ∀ i : Fin g, (M : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun l => p (v l) * expInProof_3 ((fun i =>
    2 * (l i : ℂ) + (explicitBounds_4 b).1 i) ⬝ᵥ explicitBounds_5 (explicitBounds_4 b).2)
  have hvImpl : ∀ l i, (M : ℂ) * mvPolynomialPolynomial_4 (explicitBounds_4 b) l i = v l i := fun l i => by
    have := hM i
    simp only [mvPolynomialPolynomial_4, explicitBounds_4, v]
    push_cast
    field_simp
  have htermImpl : ∀ ξ l, w l * term (matrixInProof_94 M ξ) (explicitBounds_4 b) l = c l * expInProof_13
    (kindInProof (v l)) ξ := fun ξ l => by
    rw [hw _ l (hvImpl l), term, sumIdentity_67 (hvImpl l), expInProof_13, expInProof_3, mul_add, Complex.exp_add]
    simp only [c, expInProof_3]
    ring
  simp only [htermImpl]
  refine addGtSum (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((MultisetCardCondition.natAbsMvPolynomial (p (v l))).mul (.mvPowerSeries_13 (isOfFinOrderPhase b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (natAbsLeDegree_2 (v l)))
  · obtain ⟨s, hs, hl⟩ := lMemS b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ natAbsLeDegree_2 (v l) i⟩
  · simpa only [htermImpl] using hs _ hξ

theorem keyElim : MatrixElimCondition := by
  intro g M b j
  have key := addGtTerm (A := 2) b (p := fun v => j.elim 1 v)
    (w := fun l => j.elim 1 (fun _ => (M : ℂ)) * j.elim 1 (mvPolynomialPolynomial_4 (explicitBounds_4 b) l))
      (fun v n h => ?_)
    (fun v l h => by cases j <;> simp [h]) fun Ω h => ?_
  · rw [add_comm] at key
    simpa only [mul_assoc, tsum_mul_left, ← elimIdentity_8] using key
  · cases j with
    | none => exact Nat.one_le_pow _ _ (by omega)
    | some i => exact (h i).trans (by nlinarith)
  · simpa only [mul_assoc] using
      (summableGtElim_2 h.2 (explicitBounds_4 b) j).of_norm.mul_left (j.elim 1 fun _ =>
        (M : ℂ))

end ExplicitAbelianVarieties

end
