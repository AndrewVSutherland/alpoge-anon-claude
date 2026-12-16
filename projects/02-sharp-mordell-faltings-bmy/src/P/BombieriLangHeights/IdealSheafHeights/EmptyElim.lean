module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.BombieriLangHeights.IdealSheafHeights.HOGermToFunctionField
public import P.VarietiesOverNumberFields.RegularFunctions.IsSeparatedValuativeCommSq
public import P.VarietiesOverNumberFields.PlacesAndVarieties.RangeFromSpec
public import P.VarietiesOverNumberFields.LocalHeightSums.ExistsIsMaxOrderIndexSet
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

noncomputable section

namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AlgebraicGeometry NumberField Finset Arithmetic.V.SchemeSetting Variety

namespace ArithmeticCondition_148

section Norms
variable (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

theorem boundBound {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

theorem boundIdentity_3 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

theorem finsuppLeM {ι : Type} (S : Finset ι) (x : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, w.norm (x i) ≤ M) : w.norm (∑ i ∈ S, x i) ≤ w.bound 2 ^ S.card * M := by
  classical
  have hb := ((hL F).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    calc w.norm (x a + ∑ i ∈ S, x i)
        ≤ w.bound 2 * max (w.norm (x a)) (w.norm (∑ i ∈ S, x i)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ S.card * M) :=
          mul_le_mul_of_nonneg_left (max_le ((hx a (mem_insert_self a S)).trans
            (le_mul_of_one_le_left hM (one_le_pow₀ hb)))
            (ih fun i hi => hx i (mem_insert_of_mem hi))) (zero_le_one.trans hb)
      _ = w.bound 2 ^ (S.card + 1) * M := by ring

end Norms

theorem logBound_643 {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ B) (hab : a ≤ B * b)
    (hba : b ≤ B * a) : |-Real.log a + Real.log b| ≤ Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 0 := le_antisymm (by simpa using hba) hb
    simp [this, Real.log_nonneg hB]
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := le_antisymm (not_lt.1 h) hb
    rw [this, mul_zero] at hab
    exact absurd hab (not_le.2 ha')
  rw [abs_le]
  constructor
  · have := Real.log_le_log ha' hab
    rw [Real.log_mul hB0.ne' hb'.ne'] at this
    linarith
  · have := Real.log_le_log hb' hba
    rw [Real.log_mul hB0.ne' ha'.ne'] at this
    linarith

section MatrixLinearIndependentCondition
variable {k : Type} [Field k] {V : Variety k}

theorem regAt_4 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : RegAt x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem regAt_7 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K}
    (hf : f ∈ affineOpensIdeal Y x) : RegAt x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

theorem singleSingleApplyMem {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : RegAtCondition_2 Y U h) {x : V.X} (hx : x ∈ U.1) (l : Fin n) :
    h l ∈ affineOpensIdeal Y x := by
  classical
  refine (hh x hx (h l)).2 ⟨Pi.single l 1, fun i => ?_, by simp [Pi.single_apply]⟩
  by_cases hi : i = l
  · rw [hi, Pi.single_eq_same]
    exact (localRingImpl x).one_mem
  · rw [Pi.single_eq_of_ne hi]
    exact (localRingImpl x).zero_mem

theorem gMemO_3 (hC : AffineOpensValuationSubringCondition) (hU : ValuationSubringDominatesCondition) {U U' : V.X.affineOpens}
    {s s' : ℕ} {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t)
    (ht' : IdealMvPolynomialAevalEqZeroLinear U' t') (hNeInProof : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (O : ValuationSubring V.K)
    (hO : (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring ≤ O.toSubring) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, RegAt x g → g ∈ O := by
  have hsub : ∀ {r : ℕ} (u : Fin r → V.K), Set.range u ⊆ Set.range (Sum.elim t t') →
      ∀ f ∈ Algebra.adjoin k (Set.range u), f ∈ O :=
    fun u hu f hf => hO (Algebra.adjoin_mono hu hf)
  obtain ⟨x, hx, hdx⟩ := hC k V U O hNeInProof fun f hf =>
    hsub t (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hsub t' (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

theorem prodMembership_13 {x : V.X} {ι : Type} (S : Finset ι) (b : ι → V.K)
    (hb : ∀ i ∈ S, IsUnitAt x (b i)) : IsUnitAt x (∏ i ∈ S, b i) := by
  refine Finset.prod_induction b (IsUnitAt x) (fun _ _ h h' => h.mul h') ?_ hb
  have h1 : RegAt x 1 := (localRingImpl x).one_mem
  exact ⟨one_ne_zero, h1, by simpa using h1⟩

theorem rangeIdentity_14 (hC : AffineOpensValuationSubringCondition) (hU : ValuationSubringDominatesCondition) (hS : IsDomainIsFractionRingCondition)
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t)
    (ht' : IdealMvPolynomialAevalEqZeroLinear U' t') (hNeInProof : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : RegAtCondition_2 Y U h) (hh' : RegAtCondition_2 Y U' h') (j : Fin n') :
    ∃ a : Fin n → V.K, (∀ l, a l ∈ Algebra.adjoin k (Set.range (Sum.elim t t'))) ∧
      h' j = ∑ l, a l * h l := by
  classical
  let R : Subring V.K := (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring
  let N : Submodule R V.K := Submodule.span R (Set.range h)
  suffices hmem : h' j ∈ N by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
    exact ⟨fun l => c l, fun l => (c l).2, by rw [← hc]; rfl⟩
  by_contra hnot
  have htop : N.colon {h' j} ≠ ⊤ := fun htop =>
    hnot (by simpa using Submodule.mem_colon_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _))
  obtain ⟨B, hAlgebraMapMemO, hCB⟩ := Ideal.image_subset_nonunits_valuationSubring _ htop
  obtain ⟨x, hx, hx', hxB⟩ := gMemO_3 hC hU ht ht' hNeInProof hne' B hAlgebraMapMemO
  obtain ⟨c, hc, hfc⟩ := (hh x hx (h' j)).1 (singleSingleApplyMem hh' hx' j)
  choose a b hab hb hba using fun l => hS k V U x (c l) hx (hc l)
  have hR : ∀ f, (∀ y ∈ U.1, RegAt y f) → f ∈ R := fun f hf =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) ((ht f).1 hf)
  have hβ : IsUnitAt x (∏ l, b l) := prodMembership_13 _ _ fun l _ => hb l
  have hMulBound_33 : (∏ l, b l) ∈ R := R.prod_mem fun l _ => hR _ fun y hy => (hab l y hy).2
  have hScEqHR : (⟨_, hMulBound_33⟩ : R) ∈ N.colon {h' j} := by
    refine Submodule.mem_colon_singleton.2 ?_
    have : (∏ l, b l) * h' j = ∑ l, ((∏ m ∈ univ.erase l, b m) * a l) * h l := by
      rw [hfc, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← hba l, ← prod_erase_mul _ _ (mem_univ l)]
      ring
    change (∏ l, b l) * h' j ∈ N
    rw [this]
    refine N.sum_mem fun l _ => ?_
    have hcoefImpl : (∏ m ∈ univ.erase l, b m) * a l ∈ R :=
      R.mul_mem (R.prod_mem fun m _ => hR _ fun y hy => (hab m y hy).2) (hR _ fun y hy => (hab l y hy).1)
    exact N.smul_mem (⟨_, hcoefImpl⟩ : R) (Submodule.subset_span ⟨l, rfl⟩)
  have hnon := hCB ⟨_, hScEqHR, rfl⟩
  rcases (ValuationSubring.mem_nonunits_iff_or B).1 hnon with h0 | hinv
  · exact hβ.1 h0
  · exact hinv (hxB _ hβ.2.2)

end MatrixLinearIndependentCondition

section Values
variable {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F]

theorem valueIdentity_4 (P : V.Point F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, RegAt P.pt (u i)) : P.value (∑ i ∈ S, u i) = ∑ i ∈ S, P.value (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), Point.schemeIdentity, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha,
      P.valueIdentity_2 (hu a) ((localRingImpl P.pt).sum_mem fun i _ => hu i), ih]

end Values

theorem normLeBound_10 (hL : NumberFieldPlaceCondition) (logHeightInProof_8 : NumberFieldAdjoinCondition) (hC : AffineOpensValuationSubringCondition)
    (hU : ValuationSubringDominatesCondition) (hS : IsDomainIsFractionRingCondition) {k : Type} [Field k] [NumberField k] {V : Variety k}
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t)
    (ht' : IdealMvPolynomialAevalEqZeroLinear U' t') (hNeInProof : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : RegAtCondition_2 Y U h) (hh' : RegAtCondition_2 Y U' h') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.value (t' j)) ≤ w.bound N) →
          (⨆ j, w.norm (P.value (h' j))) ≤ w.bound M * ⨆ l, w.norm (P.value (h l)) := by
  choose a ha hsum using rangeIdentity_14 hC hU hS ht ht' hNeInProof hne' hh hh'
  choose mulIdentity_60 hNa using fun j l => logHeightInProof_8 k V _ (Sum.elim t t') (a j l) (ha j l) N
  refine ⟨2 ^ n * ∏ j, ∏ l, mulIdentity_60 j l, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hPowEqMatrix := (hL F).1 w
  have hreg : ∀ i, RegAt P.pt (Sum.elim t t' i) := by
    rintro (i | i)
    · exact regAt_4 ht i hP
    · exact regAt_4 ht' i hP'
  have hbdImpl : ∀ i, w.norm (P.value (Sum.elim t t' i)) ≤ w.bound N := by
    rintro (i | i)
    · exact hb i
    · exact hb' i
  have hRegAtIdentity_3 : ∀ l, RegAt P.pt (h l) := fun l =>
    regAt_7 (singleSingleApplyMem hh hP l)
  set S := ⨆ l, w.norm (P.value (h l))
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun l => (hPowEqMatrix _ 0).2.2.1
  have hle : ∀ l, w.norm (P.value (h l)) ≤ S := fun l =>
    le_ciSup (Set.finite_range fun l => w.norm (P.value (h l))).bddAbove l
  have hM1 := ((hL F).2.1 w (∏ j, ∏ l, mulIdentity_60 j l) 1).1
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS0)
  rw [hsum j, valueIdentity_4 P _ fun l => (localRingImpl P.pt).mul_mem (hNa j l F P w hreg hbdImpl).1 (hRegAtIdentity_3 l),
    ← boundIdentity_3 hL, mul_assoc]
  have := finsuppLeM hL w univ (fun l => P.value (a j l * h l))
    (mul_nonneg (zero_le_one.trans hM1) hS0) fun l _ => by
      rw [P.mulDistinct (hNa j l F P w hreg hbdImpl).1 (hRegAtIdentity_3 l), (hPowEqMatrix _ _).1]
      refine mul_le_mul ((hNa j l F P w hreg hbdImpl).2.trans (boundBound hL w ?_)) (hle l)
        (hPowEqMatrix _ 0).2.2.1 (zero_le_one.trans hM1)
      exact (dvd_prod_of_mem (fun l => mulIdentity_60 j l) (mem_univ l)).trans
        (dvd_prod_of_mem (fun j => ∏ l, mulIdentity_60 j l) (mem_univ j))
  simpa using this

end ArithmeticCondition_148

open ArithmeticCondition_148 in
theorem emptyElim_3 : ArithmeticCondition_148 := by
  intro hL isIntegralInProof_181 logHeightInProof_8 leMaxRight k _ _ V Y
  obtain ⟨q, s, 𝒜, hNeInProof, -⟩ := isIntegralInProof_181 k V Empty Empty.elim
  choose n₀ g hg₀ hgen using fun i => (leMaxRight k V Y).2 (𝒜.U i)
  clear hg₀
  let H : Fin (q + 1) → Fin (∑ i, n₀ i) → V.K := fun i l => g i l
  have hH : ∀ i, RegAtCondition_2 Y (𝒜.U i) (H i) := fun i =>
    hgen i _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hbest := fun (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F) =>
    ArithmeticCondition_9.exists_isMaxOrderIndexSet 𝒜 P (𝒜.covers P.pt) w
  refine ⟨fun F _ _ _ P w => -Real.log (⨆ l, w.norm (P.value (H (hbest F P w).choose l))),
    fun x => ?_⟩
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, _, H i₀, s, 𝒜.t i₀, hx, hH i₀, 𝒜.coordinates i₀, fun N => ?_⟩
  choose M hM using fun i => normLeBound_10 hL logHeightInProof_8 hOGermToFunctionField isSeparatedValuativeCommSq
    rangeFromSpec (𝒜.coordinates i₀) (𝒜.coordinates i) (hNeInProof i₀) (hNeInProof i) (hH i₀) (hH i) N
  choose M' hM' using fun i => normLeBound_10 hL logHeightInProof_8 hOGermToFunctionField isSeparatedValuativeCommSq
    rangeFromSpec (𝒜.coordinates i) (𝒜.coordinates i₀) (hNeInProof i) (hNeInProof i₀) (hH i) (hH i₀) N
  refine ⟨∏ i, M i * M' i, fun F _ _ _ P w hP _ hbdImpl => ?_⟩
  obtain ⟨hc, hHbest⟩ := (hbest F P w).choose_spec
  set c := (hbest F P w).choose
  have hNormIdentity_51 : ∀ j, w.norm (P.value (𝒜.t c j)) ≤ w.bound N :=
    hHbest i₀ hP _ ((hL F).2.1 w N 1).1 hbdImpl
  have hPowEqMatrix := (hL F).1 w
  have hdvd : ∀ {m : ℕ+}, m ∣ M c * M' c → w.bound m ≤ w.bound (∏ i, M i * M' i) := fun hm =>
    boundBound hL w (hm.trans (dvd_prod_of_mem (fun i => M i * M' i) (mem_univ c)))
  have h₁ := hM c F P w hP hc hbdImpl hNormIdentity_51
  have h₂ := hM' c F P w hc hP hNormIdentity_51 hbdImpl
  refine logBound_643 (Real.iSup_nonneg fun l => (hPowEqMatrix _ 0).2.2.1)
    (Real.iSup_nonneg fun l => (hPowEqMatrix _ 0).2.2.1) ((hL F).2.1 w _ 1).1 ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_right _ _))
      (Real.iSup_nonneg fun l => (hPowEqMatrix _ 0).2.2.1))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_left _ _))
      (Real.iSup_nonneg fun l => (hPowEqMatrix _ 0).2.2.1))

end Arithmetic.CompleteVarieties.IdealSheafHeights
