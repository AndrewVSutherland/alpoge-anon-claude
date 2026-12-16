import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.IsAdmissible
import P.EllipticTranscendence.MultiplicityEstimates.MvPowerSeries
import P.EllipticTranscendence.MultiplicityEstimates.MvPolynomialAeval
import P.EllipticTranscendence.MultiplicityEstimates.MulMemOfReal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def mvPowerSeries_19 (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem fIdentity_51 (f : MvPowerSeries (Fin m) ℂ) : mvPowerSeries_19 f 0 = f := by
  funext d
  simp [mvPowerSeries_19]

theorem valueEqZero_1391 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ idealMvPowerSeries_4 m) : mvPowerSeries_19 f m = 0 := by
  funext d
  simp only [mvPowerSeries_19]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [idealMvPowerSeries_4, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem mvPowerSeriesDvdAdd (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ mvPowerSeries_19 f j - mvPowerSeries_19 f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [mvPowerSeries_19]
  have e : (∀ i : Fin m, (i : ℕ) < j → d i = 0) ↔ (∀ i : Fin m, (i : ℕ) < j + 1 → d i = 0) := by
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h i hi
      · rw [show i = j from Fin.ext hi]
        exact hd
    · intro h i hi
      exact h i (by omega)
  by_cases h1 : ∀ i : Fin m, (i : ℕ) < j → d i = 0
  · rw [if_pos h1, if_pos (e.mp h1), sub_self]
  · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h)), sub_self]

theorem mvPowerSeriesIdentity_49 (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem mvPowerSeriesIdentity (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ idealMvPowerSeries_4 m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => mvPowerSeriesDvdAdd f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (mvPowerSeries_19 f j - mvPowerSeries_19 f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => mvPowerSeries_19 f j - mvPowerSeries_19 f (j + 1)) m,
      Finset.sum_range_sub', fIdentity_51, valueEqZero_1391 f hf, sub_zero]
  · rw [← mvPowerSeriesIdentity_49, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [mvPowerSeries_19]
    have h1 : ∀ i : Fin m, (i : ℕ) < j → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro i hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      rw [e] at hi
      exact lt_irrefl _ hi
    have h2 : ¬ ∀ i : Fin m, (i : ℕ) < j + 1 → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro h
      have := h j (Nat.lt_succ_self _)
      simp at this
    rw [if_pos h1, if_neg h2, sub_zero, MvPowerSeries.coeff_apply]

theorem mvPowerSeriesMembership_5 (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ idealMvPowerSeries_4 m := by
  simp [idealMvPowerSeries_4, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem fMemPow_4 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ idealMvPowerSeries_4 m)
    (hlinImpl : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ idealMvPowerSeries_4 m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := mvPowerSeriesIdentity f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (mvPowerSeriesMembership_5 j) ?_
  simp only [idealMvPowerSeries_4, RingHom.mem_ker]
  rw [hq j, hlinImpl j]

theorem powBoundInProof_1706 (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : idealMvPowerSeries_4 m ≤ H ⊔ idealMvPowerSeries_4 m ^ 2) :
    ∀ k : ℕ, idealMvPowerSeries_4 m ≤ H ⊔ idealMvPowerSeries_4 m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc idealMvPowerSeries_4 m ≤ H ⊔ idealMvPowerSeries_4 m ^ 2 := h2
      _ = H ⊔ idealMvPowerSeries_4 m * idealMvPowerSeries_4 m := by rw [pow_two]
      _ ≤ H ⊔ idealMvPowerSeries_4 m * (H ⊔ idealMvPowerSeries_4 m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (idealMvPowerSeries_4 m * H ⊔ idealMvPowerSeries_4 m * idealMvPowerSeries_4 m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ idealMvPowerSeries_4 m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem powBoundInProof_246 (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    calc (H ⊔ B) ^ (N + 1) = (H ⊔ B) ^ N * (H ⊔ B) := pow_succ _ _
      _ ≤ (H ^ N ⊔ B) * (H ⊔ B) := Ideal.mul_mono_left (ih h0)
      _ ≤ H ^ (N + 1) ⊔ B := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← pow_succ]
        exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right))
          (le_sup_of_le_right (sup_le Ideal.mul_le_left Ideal.mul_le_left))

open Pointwise in
theorem idealBound_10 {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
    (hn : Fintype.card ι * (c - 1) < n) :
    Ideal.span (Set.range hh) ^ n ≤ Ideal.span (Set.range fun i => hh i ^ c) := by
  have e : Ideal.span (Set.range hh) ^ n = Submodule.span R (Set.range hh ^ n) :=
    Submodule.span_pow _ n
  rw [e]
  refine Submodule.span_le.mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp ha
  have hf : ∀ x : Fin n, ∃ y, hh y = (f x : R) := fun x => (f x).2
  choose g hg using hf
  rw [List.prod_ofFn]
  have e2 : ∏ x : Fin n, (f x : R) = ∏ x : Fin n, hh (g x) :=
    Finset.prod_congr rfl fun x _ => (hg x).symm
  rw [e2]
  have hcard : Fintype.card ι * (c - 1) < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hcard
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => g x = y)]
  have e3Impl : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [e3Impl]
  have e4 : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e4, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem foldrEqB (L : List (Fin m)) (b : addSubmonoidInProof) :
    (L.foldr (fun j g => (⇑(Λ.natDegreeBound (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem foldrIdentity_5 (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : addSubmonoidInProof) :
    (L.foldr (fun j g => (⇑(Λ.natDegreeBound (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.natDegreeBound (u k) b else b := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih (List.nodup_cons.mp hL).2]
    by_cases hjk : j = k
    · subst hjk
      have hk : j ∉ L := (List.nodup_cons.mp hL).1
      rw [if_neg hk, if_pos List.mem_cons_self, Finsupp.single_eq_same, Function.iterate_one]
    · have h0 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
      rw [h0, Function.iterate_zero, id]
      by_cases hKStrictBound : k ∈ L
      · rw [if_pos hKStrictBound, if_pos (List.mem_cons_of_mem _ hKStrictBound)]
      · rw [if_neg hKStrictBound, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact hKStrictBound hk

theorem mvPowerSeriesEqMvPolynomial_4 (w : Fin 4 → ℂ) (b : addSubmonoidInProof) :
    MvPowerSeries.constantCoeff (addSubmonoidMvPowerSeries Λ u w b) = MvPolynomial.aeval (Λ.maxLeRange w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [addSubmonoidMvPowerSeries, mvPowerSeries_17, finRangeFoldr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [foldrEqB]
  simp

theorem mvPowerSeriesEqMvPolynomial_2 (w : Fin 4 → ℂ) (b : addSubmonoidInProof) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (addSubmonoidMvPowerSeries Λ u w b) =
      MvPolynomial.aeval (Λ.maxLeRange w) (Λ.natDegreeBound (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [addSubmonoidMvPowerSeries, mvPowerSeries_17, finRangeFoldr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [foldrIdentity_5 Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem powIdentity_439 (w : Fin 4 → ℂ) (a b : addSubmonoidInProof) (c : ℕ) :
    addSubmonoidMvPowerSeries Λ u w (a * b ^ c) = addSubmonoidMvPowerSeries Λ u w a * addSubmonoidMvPowerSeries Λ u w b ^ c := by
  show MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 _ _ (a * b ^ c) =
    MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 _ _ a * MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem castAddIdentity_11 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.maxLeRange z (Fin.castAdd 4 i) = Λ.inlEqValueNonpos i (z i) := by
  unfold PeriodPairMatrixPrimData.maxLeRange
  exact Fin.addCases_left _

theorem natAddIdentity_16 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.maxLeRange z (Fin.natAdd 4 i) = Λ.derivWeierstrassPInProof i (z i) := by
  unfold PeriodPairMatrixPrimData.maxLeRange
  exact Fin.addCases_right _

theorem addIdentity_634 (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.detEqFromCols i).lattice) :
    Λ.inlEqValueNonpos i (x + t) = Λ.inlEqValueNonpos i x := by
  simp only [PeriodPairMatrixPrimData.inlEqValueNonpos]
  rw [PeriodPair.weierstrassP_add_coe (Λ.detEqFromCols i) x ⟨t, ht⟩]

theorem natDegreeBound_8 (hinj : PeriodPairLatticeCondition_10) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq a ha
  have h2 := L.derivWeierstrassP_sq b hb
  rw [hab] at h1
  have : (PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) *
      (PeriodPair.derivWeierstrassP L a + PeriodPair.derivWeierstrassP L b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (hinj L a b ha hb hab (by linear_combination h))
  · right
    have hnb : -b ∉ L.lattice := fun hh => hb (by simpa using L.lattice.neg_mem hh)
    have := hinj L a (-b) ha hnb (by rw [L.weierstrassP_neg]; exact hab)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

def subgroupInProof_10 (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal addSubmonoidInProof) {J : Finset (Fin 4)} (h : IsCompl (subringMvPowerSeries_2 J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem tMemLattice (hV0 : ∀ (i : Fin 4) (c : ℂ), nodeInProof i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = g) (hG : GeneralPositionImpl Λ p J Γ p1) (hla : la ∈ Λ.submoduleRatFunc)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ subgroupInProof_10 (la - γ) γ p1 Γ i)
    (hφ : nodeInProof i - MvPolynomial.C (Λ.inlEqValueNonpos i t) ∈ p) : t ∈ (Λ.detEqFromCols i).lattice := by
  have hw := hV0 i _ hφ
  have submoduleSpanInProof_52 : ∀ g ∈ Γ, g i ∈ (Λ.detEqFromCols i).lattice := by
    intro g hg
    obtain ⟨la', hProdMemLa, rfl⟩ := hΓ g hg
    have h0 := hw _ (projLeDist h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact hProdMemLa i (Set.mem_univ i)
  have hv0Impl : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (projLeDist h la).2)
  have eNNRealOfReal_13 : γ i ∈ (Λ.detEqFromCols i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at hv0Impl
    rw [← hv0Impl]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [subgroupInProof_10, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [hv0Impl, neg_zero]
    exact (Λ.detEqFromCols i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, addIdentity_634 Λ i _ _ eNNRealOfReal_13]
    · rw [hp1 hi, add_zero]
      exact eNNRealOfReal_13
  · exact (Λ.detEqFromCols i).lattice.sub_mem eNNRealOfReal_13 (submoduleSpanInProof_52 g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, addIdentity_634 Λ i _ _ ((Λ.detEqFromCols i).lattice.add_mem eNNRealOfReal_13 (submoduleSpanInProof_52 g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.detEqFromCols i).lattice.add_mem eNNRealOfReal_13 (submoduleSpanInProof_52 g hg)

open Classical in
def cardEqAlgebraMap (i : Fin 4) (t : ℂ) : addSubmonoidInProof :=
  if nodeInProof i - MvPolynomial.C (Λ.inlEqValueNonpos i t) ∈ p then 1 else nodeInProof i - MvPolynomial.C (Λ.inlEqValueNonpos i t)

def ePImpl : addSubmonoidInProof := ∏ i : Fin 4, ∏ t ∈ subgroupInProof_10 (la - γ) γ p1 Γ i, cardEqAlgebraMap Λ p i t

theorem pNotMem [p.IsPrime] : ePImpl Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold cardEqAlgebraMap at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem equivLeCard (hV0 : ∀ (i : Fin 4) (c : ℂ), nodeInProof i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = g) (hG : GeneralPositionImpl Λ p J Γ p1) (hla : la ∈ Λ.submoduleRatFunc)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (ePImpl Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.detEqFromCols i).lattice)
    (hx : ∀ i, Λ.inlEqValueNonpos i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ subgroupInProof_10 (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.detEqFromCols i).lattice := by
  intro i t ht hmem
  unfold ePImpl at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold cardEqAlgebraMap at h2
  split_ifs at h2 with hφ
  · have eNNRealOfReal_9 := tMemLattice Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.detEqFromCols i).lattice.add_mem hmem eNNRealOfReal_9
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.inlEqValueNonpos i (z' i) = Λ.inlEqValueNonpos i t := by
      have := addIdentity_634 Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [nodeInProof, ← hx i, e1]

theorem lift (hon : PeriodPairLatticeCondition_16) (hPBound_11 : idealAddSubmonoid_2 Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.detEqFromCols i).lattice) ∧ Λ.maxLeRange z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.detEqFromCols i).lattice ∧
      PeriodPair.weierstrassP (Λ.detEqFromCols i) z = P (Fin.castAdd 4 i) + arrIdentity l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.detEqFromCols i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (hPBound_11 (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, eisensteinSeriesUpperHalfPlane, nodeInProof, MvPolynomial.aeval_X, PeriodPairMatrixPrimData.traceEqZero, lIdentity, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.detEqFromCols i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [castAddIdentity_11]
    simp only [PeriodPairMatrixPrimData.inlEqValueNonpos, (hz' i).2.1]
    ring
  · rw [natAddIdentity_16]
    simp only [PeriodPairMatrixPrimData.derivWeierstrassPInProof, (hz' i).2.2]
    ring

theorem yNotMemLattice {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem pointsImpl (wsInProof : IdealAddSubmonoidCondition_2) (hinj : PeriodPairLatticeCondition_10) (hon : PeriodPairLatticeCondition_16)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), nodeInProof i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = g) (hG : GeneralPositionImpl Λ p J Γ p1) (hPBound_11 : idealAddSubmonoid_2 Λ ≤ p)
    (hla : la ∈ Λ.submoduleRatFunc) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (heImpl : MvPolynomial.aeval P (ePImpl Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, IntegralIdentityLogCondition Λ p J Γ p1 z ∧ Λ.maxLeRange (z + γ) = P := by
  obtain ⟨z', hLift_6, hψ⟩ := lift Λ p hon hPBound_11 P hP
  have hx : ∀ i, Λ.inlEqValueNonpos i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, castAddIdentity_11]
  have hav := equivLeCard Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P heImpl z' hLift_6 hx
  have submoduleMatrix_217 : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (projLeDist h la).2
  have hLogLeLogIdentity : ∀ i, la i ∈ (Λ.detEqFromCols i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ subgroupInProof_10 (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have prodEqMul : ∀ i, γ i + p1 i ∈ subgroupInProof_10 (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have maxLeMaxRightMap : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ subgroupInProof_10 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have modelInProof : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ subgroupInProof_10 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have hFinrankEqSubmodule : LatticeCondition_5 Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have hPtEqBy : z' ∈ ZsImpl Λ p := ⟨hLift_6, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have hzvImpl := wsInProof l Λ p z' (la - γ) hPtEqBy submoduleMatrix_217 hFinrankEqSubmodule
  have ez : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : LatticeCondition_5 Λ (z' - γ) := by
    intro i hi
    apply hFinrankEqSubmodule i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.detEqFromCols i).lattice.add_mem hi (hLogLeLogIdentity i)
  have hfp : LatticeCondition_5 Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (prodEqMul i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [ez, addIdentity_596 Λ _ _ (Λ.submoduleRatFunc.neg_mem hla)]
    exact hzvImpl.2 b hb
  · intro i hi
    apply hav i _ (maxLeMaxRightMap i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.detEqFromCols i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.detEqFromCols i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.detEqFromCols i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.detEqFromCols i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.detEqFromCols i) (p1 i + g i) := by
      simp only [PeriodPairMatrixPrimData.inlEqValueNonpos] at heq
      linear_combination -heq
    rcases natDegreeBound_8 hinj (Λ.detEqFromCols i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (modelInProof i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (maxLeMaxRightMap i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem qMemP_2 (wsInProof : IdealAddSubmonoidCondition_2) (hinj : PeriodPairLatticeCondition_10) (hon : PeriodPairLatticeCondition_16) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), nodeInProof i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = g) (hG : GeneralPositionImpl Λ p J Γ p1) (hPBound_11 : idealAddSubmonoid_2 Λ ≤ p)
    (hla : la ∈ Λ.submoduleRatFunc) (hγ : proj h la = γ) (e : addSubmonoidInProof) (he : e ∉ p) (q : addSubmonoidInProof)
    (hq : ∀ z, IntegralIdentityLogCondition Λ p J Γ p1 z → MvPolynomial.aeval (Λ.maxLeRange (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.maxLeRange (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * ePImpl Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (ePImpl Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := pointsImpl Λ p h Γ p1 γ la wsInProof hinj hon hV0 hΓ hG hPBound_11 hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.maxLeRange (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (pNotMem Λ p Γ p1 γ la)
  · exact h1

theorem sumIdentity_589 {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : addSubmonoidInProof) (s : Finset (Fin m)) :
    Λ.natDegreeBound (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.natDegreeBound (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.valueEqZero_133]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.matrixNegRight, Derivation.add_apply, Z.smulSumSmulSmulEq,
      Derivation.smul_apply, ih]

end Points

end

end IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

theorem hprimeIdealQuotient : Z.MvPolynomialIdealCondition_9 := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime hPBound_11 hIr he hep _ hm hu hli hΓ hG γ hprimeInProof_2 k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ hprimeInProof_2
  have hV0 := idealQuotient_9 hinj l Λ p hprime hPBound_11
  have hc : 1 ≤ c := by
    by_contra hc0
    have hCoeffEqPosOfNeZero : c = 0 := by omega
    subst hCoeffEqPosOfNeZero
    apply he
    apply hIr
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := qMemP_2 Λ p h Γ p1 γ la latticeConditionZeroSmul hinj hon hV0 hΓ hG hPBound_11 hla hγ e he
  let setInProof_15 : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ IntegralIdentityLogCondition Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.maxLeRange (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.maxLeRange (z + γ)) (Λ.natDegreeBound (u j) b)}
  have hspanImpl : Submodule.span ℂ setInProof_15 = ⊤ := by
    by_contra hNeInProof
    obtain ⟨f, rEqZero, hPreEqConstantCoeff⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hNeInProof) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have hSumIdentity_82 : (∑ j, cc j • u j) ∈ subringMvPowerSeries_2 J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have hStabEqBy : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz hValueEqZero_24 => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.maxLeRange (z + γ)) (Λ.natDegreeBound (u j) b)) ∈ setInProof_15 :=
        ⟨b, z, hb, hz, hValueEqZero_24, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.maxLeRange (z + γ)) (Λ.natDegreeBound (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [hPreEqConstantCoeff] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [sumIdentity_589, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have hNeZeroDistinct_2 : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ hSumIdentity_82 hStabEqBy
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc hNeZeroDistinct_2
    apply rEqZero
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, hExistsLinearIndependentGen, hLinearIndependentEqBy⟩ := exists_linearIndependent ℂ setInProof_15
  have : Finite B := hLinearIndependentEqBy.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := hLinearIndependentEqBy.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose bbImpl zzImpl hbbImpl hzzImpl hValueEqZero_24 hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => addSubmonoidMvPowerSeries Λ u (zzImpl x + γ) (bbImpl x)
  have listHeightLog : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [mvPowerSeriesEqMvPolynomial_4]
    have := mvPolynomialEqZero_50 Λ latticeConditionZeroSmul p h (zzImpl x) la hla (hzzImpl x).1
      (by rw [hγ]; exact ((hzzImpl x).2.2 γ hprimeInProof_2).1) (bbImpl x) (hbbImpl x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : idealMvPowerSeries_4 m ≤ H ⊔ idealMvPowerSeries_4 m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := mvPowerSeriesIdentity f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have hej : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, hExistsLinearIndependentGen, hspanImpl]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hej
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ idealMvPowerSeries_4 m ^ 2 := by
      refine fMemPow_4 _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, listHeightLog,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, mvPowerSeriesEqMvPolynomial_2, smul_eq_mul, hxe x]
        rw [Finset.sum_congr rfl fun x _ => e1 x]
        have e2 := congrFun ha k'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
        rw [e2, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial]
        by_cases hjk : j = k'
        · subst hjk; simp
        · rw [if_neg (fun e => hjk (Finsupp.single_left_injective one_ne_zero e).symm), if_neg hjk,
            sub_zero]
    have := Submodule.add_mem_sup hg hr
    rwa [add_sub_cancel] at this
  have hk := powBoundInProof_1706 H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ idealMvPowerSeries_9 Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : addSubmonoidMvPowerSeries Λ u (zzImpl x + γ) (e * bbImpl x ^ c) ∈ idealMvPowerSeries_9 Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨zzImpl x, e * bbImpl x ^ c, hzzImpl x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (hbbImpl x) c)),
        rfl⟩
    rw [powIdentity_439] at hmem
    have hu' : IsUnit (addSubmonoidMvPowerSeries Λ u (zzImpl x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, mvPowerSeriesEqMvPolynomial_4]
      exact Ne.isUnit (hValueEqZero_24 x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc idealMvPowerSeries_4 m ^ (4 * c) ≤ (H ⊔ idealMvPowerSeries_4 m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ idealMvPowerSeries_4 m ^ k := powBoundInProof_246 H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ idealMvPowerSeries_4 m ^ k := by
      refine sup_le_sup_right (idealBound_10 hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ idealMvPowerSeries_9 Λ F n p J Γ p1 u γ ⊔ idealMvPowerSeries_4 m ^ k := sup_le_sup_right hgen _

end IsogenyEstimates.TranscendenceMethod
