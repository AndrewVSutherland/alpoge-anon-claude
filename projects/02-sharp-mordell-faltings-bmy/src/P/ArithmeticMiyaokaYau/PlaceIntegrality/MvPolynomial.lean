import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace mvPolynomialInProof_168

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K]

theorem valuationIdentityEqZero_15 (P : PlaceImpl AlgebraicClosureCarrier K) : P.valuationIdentity 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.sSupIsLocalRing 0 = 0 := by
    unfold PlaceImpl.sSupIsLocalRing
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [PlaceImpl.valuationIdentity, P.R.zero_mem, h0]

variable [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]

theorem valuationIdentityEqZero_7 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl AlgebraicClosureCarrier K) : P.valuationIdentity 1 = 0 := by
  have := L.unfoldVAdd AlgebraicClosureCarrier K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem algebraMapInProof_3 (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {m n : ℤ} {a c : K} (ha : P.oneLeFinrank m a)
    (hc : P.oneLeFinrank n c) : P.oneLeFinrank (m + n) (a * c) := by
  by_cases a0 : a = 0
  · left; simp [a0]
  by_cases c0 : c = 0
  · left; simp [c0]
  rcases ha with h | h
  · exact absurd h a0
  rcases hc with h' | h'
  · exact absurd h' c0
  right
  rw [L.unfoldVAdd AlgebraicClosureCarrier K P a c a0 c0]
  omega

theorem placeCondition_7 (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {a : K} (h : a ∈ P.R) : P.oneLeFinrank 0 a :=
  (L.placeCondition_2 AlgebraicClosureCarrier K P a).mp h

theorem aMembership_48 (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {a : K} (h : P.oneLeFinrank 0 a) : a ∈ P.R :=
  (L.placeCondition_2 AlgebraicClosureCarrier K P a).mpr h

theorem succPowSucc_2 (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {n : ℤ} {a : K} (ha : P.oneLeFinrank n a) (m : ℕ) :
    P.oneLeFinrank (m * n) (a ^ m) := by
  induction m with
  | zero => right; simp [valuationIdentityEqZero_7 L P]
  | succ m ih =>
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℤ) * n = m * n + n := by push_cast; ring
    rw [e]
    exact algebraMapInProof_3 L ih ha

theorem unfoldMapNeg (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {n : ℤ} {a : K} (ha : P.oneLeFinrank n a) :
    P.oneLeFinrank n (-a) := by
  have h1 : P.oneLeFinrank 0 (-1 : K) := placeCondition_7 L (P.R.neg_mem _ P.R.one_mem)
  have := algebraMapInProof_3 L h1 ha
  rwa [zero_add, neg_one_mul] at this

theorem subEqAddNeg (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {n : ℤ} {a c : K} (ha : P.oneLeFinrank n a)
    (hc : P.oneLeFinrank n c) : P.oneLeFinrank n (a - c) := by
  rw [sub_eq_add_neg]
  exact L.addValuationWithTop AlgebraicClosureCarrier K P n a (-c) ha (unfoldMapNeg L hc)

theorem aevalEqC (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {a : K} {c : AlgebraicClosureCarrier}
    (h : P.oneLeFinrank 1 (a - algebraMap AlgebraicClosureCarrier K c)) : P.val a = c := by
  have hex : ∃ c : AlgebraicClosureCarrier, P.oneLeFinrank 1 (a - algebraMap AlgebraicClosureCarrier K c) := ⟨c, h⟩
  have hvImpl : P.val a = Classical.choose hex := by
    unfold PlaceImpl.val
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [hvImpl]
  by_contra hNeInProof
  have hd := subEqAddNeg L hs h
  have e : a - algebraMap AlgebraicClosureCarrier K (Classical.choose hex) - (a - algebraMap AlgebraicClosureCarrier K c) =
      algebraMap AlgebraicClosureCarrier K (c - Classical.choose hex) := by
    rw [map_sub]; ring
  rw [e] at hd
  have hne' : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm hNeInProof)
  rcases hd with h0 | h1
  · exact hne' ((map_eq_zero_iff _ (algebraMap AlgebraicClosureCarrier K).injective).mp h0)
  · rw [L.ratFunc AlgebraicClosureCarrier K P _ hne'] at h1
    omega

theorem algebraMapEqC (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl AlgebraicClosureCarrier K) (c : AlgebraicClosureCarrier) :
    P.val (algebraMap AlgebraicClosureCarrier K c) = c :=
  aevalEqC L (by left; simp)

theorem algebraMapInProof_2 (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {a c : K} (ha : P.oneLeFinrank 0 a) (hc : P.oneLeFinrank 0 c) :
    P.val (a * c) = P.val a * P.val c := by
  apply aevalEqC L
  have h1 := L.ratFunc_2 AlgebraicClosureCarrier K P a ha
  have h2 := L.ratFunc_2 AlgebraicClosureCarrier K P c hc
  have hk : P.oneLeFinrank 0 (algebraMap AlgebraicClosureCarrier K (P.val a)) := placeCondition_7 L (P.hAlgebraMapMemR _)
  have e : a * c - algebraMap AlgebraicClosureCarrier K (P.val a * P.val c) =
      (a - algebraMap AlgebraicClosureCarrier K (P.val a)) * c +
        algebraMap AlgebraicClosureCarrier K (P.val a) * (c - algebraMap AlgebraicClosureCarrier K (P.val c)) := by
    rw [map_mul]; ring
  rw [e]
  apply L.addValuationWithTop AlgebraicClosureCarrier K P 1
  · have := algebraMapInProof_3 L h1 hc
    rwa [add_zero] at this
  · have := algebraMapInProof_3 L hk h2
    rwa [zero_add] at this

theorem powMem (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {a : K} (ha : P.oneLeFinrank 0 a) (m : ℕ) :
    P.oneLeFinrank 0 (a ^ m) :=
  placeCondition_7 L (pow_mem (aMembership_48 L ha) m)

theorem valuationEqUnder (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {a : K} (ha : P.oneLeFinrank 0 a) (m : ℕ) :
    P.val (a ^ m) = P.val a ^ m := by
  induction m with
  | zero => simpa using algebraMapEqC L P 1
  | succ m ih => rw [pow_succ, algebraMapInProof_2 L (powMem L ha m) ha, ih, pow_succ]

theorem prodIdentity_4 (L : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl AlgebraicClosureCarrier K} {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, P.oneLeFinrank 0 (f i)) : P.val (∏ i ∈ S, f i) = ∏ i ∈ S, P.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using algebraMapEqC L P 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      algebraMapInProof_2 L (hf a) (placeCondition_7 L (prod_mem fun i _ => aMembership_48 L (hf i))), ih]

theorem algebraMapSubMem (L : CardInjectiveSupportMonomialPrimes) (hV : Val.ModelCondition) {X : Frame AlgebraicClosureCarrier K} {s : ℕ} {b : Fin s → AlgebraicClosureCarrier}
    (hB : AnalyticOnNhdSubfieldCondition X b) (y : PlaceImpl AlgebraicClosureCarrier K) (hy : y.oneLeFinrank 0 X.x) : y.oneLeFinrank (X.K y) (endInProof_2 X b) := by
  obtain ⟨-, -, -, -, hO⟩ := hV.cardIffValuationIdentity AlgebraicClosureCarrier K X s b hB
  have hc := L.ratFunc_2 AlgebraicClosureCarrier K y X.x hy
  obtain ⟨-, -, hK, hK0, -⟩ := (hO y).2 _ hc
  have hmem : ∀ l, X.x - algebraMap AlgebraicClosureCarrier K (b l) ∈ y.R := fun l =>
    y.R.sub_mem (aMembership_48 L hy) (y.hAlgebraMapMemR _)
  have hrestImpl : ∀ S : Finset (Fin s), y.oneLeFinrank 0 (∏ l ∈ S, (X.x - algebraMap AlgebraicClosureCarrier K (b l))) :=
    fun S => placeCondition_7 L (prod_mem fun l _ => hmem l)
  by_cases hcb : y.val X.x ∈ Set.range b
  · obtain ⟨i0, hi0Impl⟩ := hcb
    unfold endInProof_2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h1 : y.oneLeFinrank (X.K y) (X.x - algebraMap AlgebraicClosureCarrier K (b i0)) := by
      rw [hi0Impl]
      by_cases h0 : X.x - algebraMap AlgebraicClosureCarrier K (y.val X.x) = 0
      · left; exact h0
      · right; rw [hK]; omega
    have h2 := algebraMapInProof_3 L h1 (hrestImpl (Finset.univ.erase i0))
    rwa [add_zero] at h2
  · rw [hK0 hcb]
    exact hrestImpl Finset.univ

theorem algebraMapNegAddCancel (L : CardInjectiveSupportMonomialPrimes) (hV : Val.ModelCondition) {X : Frame AlgebraicClosureCarrier K} {s : ℕ} {b : Fin s → AlgebraicClosureCarrier}
    (hB : AnalyticOnNhdSubfieldCondition X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : PlaceImpl AlgebraicClosureCarrier K)
    (hy : y.oneLeFinrank 0 X.x) : y.oneLeFinrank 0 (φ * endInProof_2 X b ^ w) := by
  have h1 : y.oneLeFinrank (-((w : ℤ) * X.K y)) φ := by
    have := (L.placeCondition AlgebraicClosureCarrier K (((w : ℤ)) • X.K + 0) φ).mp hφ y
    simpa using this
  have h2 := succPowSucc_2 L (algebraMapSubMem L hV hB y hy) w
  have := algebraMapInProof_3 L h1 h2
  rwa [neg_add_cancel] at this

theorem finrankLeNcard (L : CardInjectiveSupportMonomialPrimes) {X : Frame AlgebraicClosureCarrier K} (hx : Transcendental AlgebraicClosureCarrier X.x) (x0 : AlgebraicClosureCarrier)
    (T : Finset (PlaceImpl AlgebraicClosureCarrier K)) (hT : ∀ y ∈ T, y.oneLeFinrank 1 (X.x - algebraMap AlgebraicClosureCarrier K x0)) :
    T.card ≤ asIdealEqP X := by
  have hu0 : X.x - algebraMap AlgebraicClosureCarrier K x0 ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero] at h
    rw [h]
    exact isAlgebraic_algebraMap x0
  have rEqZero : (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹ ≠ 0 := inv_ne_zero hu0
  have hxe : X.x = ((X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹)⁻¹ + algebraMap AlgebraicClosureCarrier K x0 := by
    rw [inv_inv]; ring
  have hnc : ∀ c : AlgebraicClosureCarrier, (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹ ≠ algebraMap AlgebraicClosureCarrier K c := by
    intro c hc
    apply hx
    rw [hxe, hc, ← map_inv₀, ← map_add]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, hdInProof⟩ := L.sumMax AlgebraicClosureCarrier K _ hnc
  have hadj : AlgebraicClosureCarrier⟮(X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹⟯ = AlgebraicClosureCarrier⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicClosureCarrier X.x)
        (IntermediateField.algebraMap_mem _ x0))
    · rw [adjoin_simple_le_iff]
      have h := add_mem (inv_mem (mem_adjoin_simple_self AlgebraicClosureCarrier ((X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹)))
        (IntermediateField.algebraMap_mem AlgebraicClosureCarrier⟮(X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹⟯ x0)
      rwa [← hxe] at h
  have hfin := L.ratFunc_4 AlgebraicClosureCarrier K _ rEqZero
  have hdivImpl : ∀ P : PlaceImpl AlgebraicClosureCarrier K, (FunctionFieldCurves.evalLePow AlgebraicClosureCarrier (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹) P =
      P.valuationIdentity (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹ := by
    intro P
    unfold FunctionFieldCurves.evalLePow EqnLocallyOpensToBaseData.wittVector_11
    rw [dif_pos (show (Function.support fun P : PlaceImpl AlgebraicClosureCarrier K =>
      P.valuationIdentity (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹).Finite from hfin)]
    rfl
  have hordImpl : ∀ y ∈ T, y.valuationIdentity (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹ ≤ -1 := by
    intro y hy
    have h1 := L.unfoldVAdd AlgebraicClosureCarrier K y _ _ rEqZero hu0
    rw [inv_mul_cancel₀ hu0, valuationIdentityEqZero_7 L] at h1
    rcases hT y hy with h | h
    · exact absurd h hu0
    · omega
  have hsub : T ⊆ (FunctionFieldCurves.evalLePow AlgebraicClosureCarrier (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹).support := by
    intro y hy
    rw [Finsupp.mem_support_iff, hdivImpl]
    have := hordImpl y hy
    omega
  have key : (T.card : ℤ) ≤ (FunctionFieldCurves.evalLePow AlgebraicClosureCarrier (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹).sumMax := by
    unfold EqnLocallyOpensToBaseData.sumMax Finsupp.sum
    calc (T.card : ℤ) = ∑ y ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ T, max 0 (-((FunctionFieldCurves.evalLePow AlgebraicClosureCarrier (X.x - algebraMap AlgebraicClosureCarrier K x0)⁻¹) y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [hdivImpl]
            have := hordImpl y hy
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [hdInProof] at key
  unfold asIdealEqP
  rw [← hadj]
  exact_mod_cast key

theorem sumEqRange {s : ℕ} (d M : Fin s → ℝ) (a C : ℝ) (w : ℕ) (i : Fin s) (ha : 0 ≤ a)
    (hd0Impl : ∀ l, 0 ≤ d l) (hC : 0 ≤ C) (hMulBound_28 : ∀ l, d l ≤ C * M l) (hLe_76 : ∀ l, M i ≤ M l)
    (hM0Impl : ∀ l, 0 ≤ M l) (hEvalGtElim : a * (⨅ l, d l) ^ w ≤ 1) :
    a * (∏ l, d l) ^ w ≤ (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
  have hNeInProof : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := d)
  rw [← hm] at hEvalGtElim
  have hAevalGtElim : 0 ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l :=
    mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun l _ => hM0Impl l)
  have hD : ∏ l, d l ≤ d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ m)]
    apply mul_le_mul_of_nonneg_left _ (hd0Impl m)
    calc ∏ l ∈ Finset.univ.erase m, d l ≤ ∏ l ∈ Finset.univ.erase m, (C * M l) :=
          Finset.prod_le_prod₀ (fun l _ => hd0Impl l) (fun l _ => hMulBound_28 l)
      _ = C ^ (s - 1) * ∏ l ∈ Finset.univ.erase m, M l := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      _ ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
          by_cases hmi : m = i
          · rw [hmi]
          · rw [← Finset.mul_prod_erase (Finset.univ.erase m) M
              (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩),
              ← Finset.mul_prod_erase (Finset.univ.erase i) M
              (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩), Finset.erase_right_comm]
            exact mul_le_mul_of_nonneg_right (hLe_76 m) (Finset.prod_nonneg fun l _ => hM0Impl l)
  calc a * (∏ l, d l) ^ w
      ≤ a * (d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l)) ^ w :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => hd0Impl l) hD w) ha
    _ = (a * d m ^ w) * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
        rw [mul_pow]; ring
    _ ≤ 1 * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w :=
        mul_le_mul_of_nonneg_right hEvalGtElim (pow_nonneg hAevalGtElim w)
    _ = _ := one_mul _

theorem rangeLeS {s : ℕ} (b : Fin s → AlgebraicClosureCarrier) (c e : AlgebraicClosureCarrier) (he : e ≠ 0) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun l : ℕ => c + (l : AlgebraicClosureCarrier) * e ∈ Set.range b)).card ≤ s := by
  calc _ ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun l : ℕ => c + (l : AlgebraicClosureCarrier) * e)
        · intro l hl
          rw [Finset.mem_coe, Finset.mem_filter] at hl
          obtain ⟨-, k, hk⟩ := hl
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, hk⟩
        · intro l _ l' _ h
          have h' : (l : AlgebraicClosureCarrier) * e = (l' : AlgebraicClosureCarrier) * e := add_left_cancel h
          have : (l : AlgebraicClosureCarrier) = l' := mul_right_cancel₀ he h'
          exact_mod_cast this
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = s := Finset.card_fin s

theorem sumLeC_2 {ι : Type} (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hna : IsNonarchimedean v) (T : Finset ι)
    (g : ι → AlgebraicClosureCarrier) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ T, v (g y) ≤ t) : v (∑ y ∈ T, g y) ≤ t := by
  induction T using Finset.induction_on with
  | empty => simpa using ht
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a T))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem valuationIdentity_4 (L : CardInjectiveSupportMonomialPrimes) (hV : Val.ModelCondition) {X : Frame AlgebraicClosureCarrier K} {s : ℕ} {b : Fin s → AlgebraicClosureCarrier}
    (hB : AnalyticOnNhdSubfieldCondition X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (N : ℕ) (v : AbsoluteValue AlgebraicClosureCarrier ℝ)
    (hEvalGtElim : Pt v X b N w φ) (n : ℕ) (i j : Fin s) (l : ℕ) (hl : l ≤ N)
    (hx0 : b i + l * (b j - b i) ∉ Set.range b) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ l', v (b i + l * (b j - b i) - b l') ≤ C * max (v (b i - b j)) (v (b i - b l'))) :
    ∃ T : Finset (PlaceImpl AlgebraicClosureCarrier K), T.card ≤ asIdealEqP X ∧
      (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ n)).eval (b i + l * (b j - b i)) =
        ∑ y ∈ T, y.val ((φ * endInProof_2 X b ^ w) ^ n) ∧
      ∀ y ∈ T, v (y.val ((φ * endInProof_2 X b ^ w) ^ n)) ≤
        ((C ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ w) ^
          n := by
  obtain ⟨htrImpl, -, -, hfinite, hO⟩ := hV.cardIffValuationIdentity AlgebraicClosureCarrier K X s b hB
  have hreg : ∀ y : PlaceImpl AlgebraicClosureCarrier K, y.oneLeFinrank 0 X.x → y.oneLeFinrank 0 ((φ * endInProof_2 X b ^ w) ^ n) := fun y hy =>
    powMem L (algebraMapNegAddCancel L hV hB hφ y hy) n
  have htv := hV.valuationInProof_7 AlgebraicClosureCarrier K X s b hB _ hreg _ hx0
  have hfin := hfinite (b i + l * (b j - b i))
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact finrankLeNcard L htrImpl _ _ (fun y hy => hfin.mem_toFinset.mp hy)
  · rw [htv]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  · intro y hy
    have hy1 := hfin.mem_toFinset.mp hy
    obtain ⟨hy0, hyv, -, hK0, -⟩ := (hO y).2 _ hy1
    have hContDiffAtIdentity_3 : y.oneLeFinrank 0 φ := by
      have := (L.placeCondition AlgebraicClosureCarrier K (((w : ℤ)) • X.K + 0) φ).mp hφ y
      simpa [hK0 hx0] using this
    have hmem : ∀ l', y.oneLeFinrank 0 (X.x - algebraMap AlgebraicClosureCarrier K (b l')) := fun l' =>
      placeCondition_7 L (y.R.sub_mem (aMembership_48 L hy0) (y.hAlgebraMapMemR _))
    have hErase_2 : y.oneLeFinrank 0 (endInProof_2 X b) :=
      placeCondition_7 L (prod_mem fun l' _ => aMembership_48 L (hmem l'))
    have hψ : y.oneLeFinrank 0 (φ * endInProof_2 X b ^ w) := by
      have := algebraMapInProof_3 L hContDiffAtIdentity_3 (powMem L hErase_2 w)
      rwa [add_zero] at this
    have hvl : ∀ l', y.val (X.x - algebraMap AlgebraicClosureCarrier K (b l')) = b i + l * (b j - b i) - b l' := by
      intro l'
      apply aevalEqC L
      have e : X.x - algebraMap AlgebraicClosureCarrier K (b l') - algebraMap AlgebraicClosureCarrier K (b i + l * (b j - b i) - b l') =
          X.x - algebraMap AlgebraicClosureCarrier K (b i + l * (b j - b i)) := by
        rw [map_sub (algebraMap AlgebraicClosureCarrier K) (b i + l * (b j - b i))]; ring
      rw [e]
      exact hy1
    have hValuationPolynomial : y.val (endInProof_2 X b) = ∏ l', (b i + l * (b j - b i) - b l') := by
      unfold endInProof_2
      rw [prodIdentity_4 L _ _ hmem]
      exact Finset.prod_congr rfl (fun l' _ => hvl l')
    rw [valuationEqUnder L hψ, algebraMapInProof_2 L hContDiffAtIdentity_3 (powMem L hErase_2 w), valuationEqUnder L hErase_2, hValuationPolynomial, map_pow]
    apply pow_le_pow_left₀ (v.nonneg _) _ n
    rw [map_mul, map_pow, map_prod]
    have hMvPolynomialIdentity_25 := hEvalGtElim y ⟨hy0, i, j, l, hl, hyv⟩
    rw [hyv] at hMvPolynomialIdentity_25
    refine sumEqRange (fun l' => v (b i + l * (b j - b i) - b l'))
      (fun l' => max (v (b i - b j)) (v (b i - b l'))) _ C w i (v.nonneg _) (fun _ => v.nonneg _)
      hC hd ?_ (fun _ => (v.nonneg _).trans (le_max_left _ _)) hMvPolynomialIdentity_25
    intro l'
    rw [sub_self, map_zero]
    exact max_le (le_max_left _ _) ((v.nonneg _).trans (le_max_left _ _))

end mvPolynomialInProof_168

theorem mvPolynomialInProof_168 : ValCondition_28 := by
  intro L hV _ hI N₀ N w
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), ?_⟩
  intro K _ _ _ X s b hB hdegImpl hN hw v φ hφ hEvalGtElim n hn0Impl hnN
  have hfp := (hV.mvPolynomialInProof_55 AlgebraicClosureCarrier K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have hDLeN : asIdealEqP X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : AlgebraicClosureCarrier) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := mvPolynomialInProof_168.rangeLeS b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : AlgebraicClosureCarrier) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : AlgebraicClosureCarrier) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : AlgebraicClosureCarrier) * (b j - b i) ∉ Set.range b := by
    intro i j l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  constructor
  · intro hna i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hg := (hI v _ (b i) (b j - b i) N _
      ((∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n)) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).1 hna
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      rw [one_mul]
      exact hg
    · obtain ⟨hGLeLamIdentity, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, hbdImpl⟩ := mvPolynomialInProof_168.valuationIdentity_4 L hV hB hφ N v hEvalGtElim n i j l hGLeLamIdentity hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have hl1Impl : v (l : AlgebraicClosureCarrier) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : AlgebraicClosureCarrier) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right hl1Impl (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine mvPolynomialInProof_168.sumLeC_2 v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := hbdImpl y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro hExpBound_8 i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 hExpBound_8
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hpowImpl : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [hpowImpl] at hg
      have inlInr : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have hNLeP : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * algebraicIndependentIdentity (⇑v) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) inlInr) hNLeP
        _ = _ := by ring
    · obtain ⟨hGLeLamIdentity, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, hbdImpl⟩ := mvPolynomialInProof_168.valuationIdentity_4 L hV hB hφ N v hEvalGtElim n i j l hGLeLamIdentity hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), hExpBound_8 l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast hGLeLamIdentity
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ hbdImpl).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans hDLeN

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
