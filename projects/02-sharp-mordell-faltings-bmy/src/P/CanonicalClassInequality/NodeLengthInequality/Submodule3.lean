import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubmoduleIntegralIdentityCondition_2

open Module FunctionFieldCurves
open scoped NNReal

theorem rangeLeAdd_14 (s : ℕ → ℝ) (n : ℕ) (k c : ℝ) (hc : 0 ≤ c)
    (hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + c)
    (hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k) :
    ∑ i ∈ Finset.range n, max 0 (s i) ≤ k + n * n * c := by
  classical
  by_cases h : ∃ j, j < n ∧ s j < 0
  · have hj : Nat.find h < n ∧ s (Nat.find h) < 0 := Nat.find_spec h
    set j := Nat.find h
    have hlt : ∀ i < j, 0 ≤ s i := fun i hi => by
      have := Nat.find_min h hi
      push Not at this
      exact this (hi.trans hj.1)
    have hValueNonneg_35 : ∀ i, j ≤ i → i < n → s i ≤ s j + ((i - j : ℕ) : ℝ) * c := by
      intro i hji
      induction i, hji using Nat.le_induction with
      | base => intro _; simp
      | succ i hji ih =>
        intro hinImpl
        have h1 := hmono i hinImpl
        have h2 := ih (by omega)
        have h3 : ((i + 1 - j : ℕ) : ℝ) = ((i - j : ℕ) : ℝ) + 1 := by
          rw [show i + 1 - j = (i - j) + 1 by omega]; push_cast; ring
        rw [h3]; linarith
    rw [← Finset.sum_range_add_sum_Ico _ hj.1.le]
    have h1 : ∑ i ∈ Finset.range j, max 0 (s i) = ∑ i ∈ Finset.range j, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (hlt i (Finset.mem_range.1 hi))
    have h2 : ∑ i ∈ Finset.Ico j n, max 0 (s i) ≤ ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hji, hinImpl⟩ := Finset.mem_Ico.1 hi
      have hg := hValueNonneg_35 i hji hinImpl
      have hb : ((i - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i - j ≤ n)
      have hb' := mul_le_mul_of_nonneg_right hb hc
      exact max_le (by positivity) (by linarith [hj.2])
    have h3 : ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) ≤ n * (n * c) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 := hpre j hj.1.le
    rw [h1]
    nlinarith
  · push Not at h
    have h1 : ∑ i ∈ Finset.range n, max 0 (s i) = ∑ i ∈ Finset.range n, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (h i (Finset.mem_range.1 hi))
    rw [h1]
    have h2 := hpre n le_rfl
    have h3 : 0 ≤ (n : ℝ) * n * c := by positivity
    linarith

theorem rangeIdentity_260 {V : Type} (e : ℕ → V) (i : ℕ) : Set.range (fun j : Fin i => e j) = e '' {j | j < i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

variable (Ω) in
def submoduleInProof_653 (e : ℕ → V) (i : ℕ) : Submodule Ω V := Submodule.span Ω (e '' {j | j < i})

theorem submoduleEqBot_5 (e : ℕ → V) : submoduleInProof_653 Ω e 0 = ⊥ := by simp [submoduleInProof_653]

theorem submoduleIdentity_239 (e : ℕ → V) (i : ℕ) : submoduleInProof_653 Ω e (i + 1) = submoduleInProof_653 Ω e i ⊔ Ω ∙ e i := by
  have : e '' {j | j < i + 1} = insert (e i) (e '' {j | j < i}) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  rw [submoduleInProof_653, submoduleInProof_653, this, Submodule.span_insert, sup_comm]

theorem submoduleBound_118 (e : ℕ → V) {i j : ℕ} (h : i ≤ j) : submoduleInProof_653 Ω e i ≤ submoduleInProof_653 Ω e j :=
  Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem submoduleIdentity_246 {e e' : ℕ → V} {i : ℕ} (h : ∀ j < i, e j = e' j) : submoduleInProof_653 Ω e i = submoduleInProof_653 Ω e' i := by
  simp only [submoduleInProof_653]
  congr 1
  exact Set.image_congr fun j hj => h j hj

theorem submoduleLeW_4 {e : ℕ → V} {i : ℕ} {W : Submodule Ω V} (h : ∀ j < i, e j ∈ W) : submoduleInProof_653 Ω e i ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)

theorem finrankEqI {e : ℕ → V} {i : ℕ} (h : LinearIndependent Ω (fun j : Fin i => e j)) :
    finrank Ω (submoduleInProof_653 Ω e i) = i := by
  rw [submoduleInProof_653, ← rangeIdentity_260, finrank_span_eq_card h, Fintype.card_fin]

theorem linearIndependentGt_17 {e : ℕ → V} {i m : ℕ} (h : LinearIndependent Ω (fun j : Fin m => e j)) (hi : i ≤ m) :
    LinearIndependent Ω (fun j : Fin i => e j) :=
  h.comp (Fin.castLE hi) (Fin.castLE_injective hi)

theorem submoduleBound_34 (W : Submodule Ω V) [FiniteDimensional Ω W] (d : Submodule Ω V → ℝ) (k δ : ℝ)
    (hk : ∀ U ≤ W, d U ≤ k) (hδ : 0 < δ) : ∀ m ≤ finrank Ω W, ∃ e : ℕ → V, (∀ i < m, e i ∈ W) ∧
      LinearIndependent Ω (fun i : Fin m => e i) ∧
      ∀ i < m, ∀ v ∈ W, v ∉ submoduleInProof_653 Ω e i → d (submoduleInProof_653 Ω e i ⊔ Ω ∙ v) ≤ d (submoduleInProof_653 Ω e (i + 1)) + δ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, by simp, linearIndependent_empty_type, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, hW, hli, hmax⟩ := ih (by omega)
    have hProjectiveVarietiesBound : submoduleInProof_653 Ω e m ≤ W := submoduleLeW_4 hW
    have hlt : submoduleInProof_653 Ω e m < W := by
      refine lt_of_le_of_ne hProjectiveVarietiesBound fun h => ?_
      have := finrankEqI hli
      rw [h] at this
      omega
    obtain ⟨v₀, hExistsOfLt, hExistsOfLt_2⟩ := SetLike.exists_of_lt hlt
    let S : Set ℝ := {x | ∃ v ∈ W, v ∉ submoduleInProof_653 Ω e m ∧ x = d (submoduleInProof_653 Ω e m ⊔ Ω ∙ v)}
    have hS : S.Nonempty := ⟨_, v₀, hExistsOfLt, hExistsOfLt_2, rfl⟩
    have hSb : BddAbove S := ⟨k, by
      rintro _ ⟨v, hvImpl, -, rfl⟩
      exact hk _ (sup_le hProjectiveVarietiesBound ((Submodule.span_singleton_le_iff_mem _ _).2 hvImpl))⟩
    obtain ⟨_, ⟨v, hvW, algebraMapInProof_153, rfl⟩, hvImpl⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ)
    have elimPos : ∀ i < m, Function.update e m v i = e i := fun i hi =>
      Function.update_of_ne (Nat.ne_of_lt hi) _ _
    have hnew : Function.update e m v m = v := Function.update_self _ _ _
    have hpre : ∀ i ≤ m, submoduleInProof_653 Ω (Function.update e m v) i = submoduleInProof_653 Ω e i := fun i hi =>
      submoduleIdentity_246 fun j hj => elimPos j (by omega)
    refine ⟨Function.update e m v, fun i hi => ?_, ?_, fun i hi u hu hnot => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [elimPos i hi]; exact hW i hi
      · rw [hnew]; exact hvW
    · have hfunImpl : (fun i : Fin (m + 1) => Function.update e m v i) =
          Fin.snoc (fun i : Fin m => e i) v := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact elimPos i i.2
      rw [hfunImpl]
      refine linearIndependent_finSnoc.2 ⟨hli, ?_⟩
      rw [rangeIdentity_260]
      exact algebraMapInProof_153
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hpre i hi.le] at hnot ⊢
        rw [hpre (i + 1) hi]
        exact hmax i hi u hu hnot
      · rw [hpre i le_rfl] at hnot ⊢
        rw [submoduleIdentity_239, hpre i le_rfl, hnew]
        have := le_csSup hSb ⟨u, hu, hnot, rfl⟩
        linarith

end Arithmetic.Parshin.CanonicalClassInequality.SubmoduleIntegralIdentityCondition_2

namespace Arithmetic.Parshin.CanonicalClassInequality.SubmoduleIntegralIdentityCondition_2

open Module FunctionFieldCurves
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem framePreMembership (U : Submodule Ω V) (j : Fin (finrank Ω U)) : algebraMapIdentity U j ∈ U := by
  unfold algebraMapIdentity
  split_ifs <;> simp

theorem integralIdentityIdentity_11 {ν ν' : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {U : Submodule Ω V}
    (h : ∀ b, ∀ x ∈ U, ν b x = ν' b x) : integralIdentity_2 ν U = integralIdentity_2 ν' U := by
  unfold integralIdentity_2 integralIdentity
  congr 1
  funext b
  congr 2
  funext g
  exact Finset.prod_congr rfl fun i _ =>
    h b _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (framePreMembership U j))

theorem submoduleEqZero_2 (aevalEqZero : BothOffVData L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) : integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V) (b : FieldPointAbsoluteValueStrictData L t), r = 0 → integralIdentity Ω (ν b) e = 1 := by
    rintro r e b rfl
    simp [integralIdentity]
  calc integralIdentity_2 ν (⊥ : Submodule Ω V) = eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 1)) := by
        unfold integralIdentity_2
        congr 1
        funext b
        rw [h _ _ b (finrank_bot Ω V), map_one]
    _ = 0 := (aevalEqZero.product 1 one_ne_zero).2

theorem kerEquiv {V' : Type} [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0) (f : V →ₗ[Ω] V')
    {W₁ W₂ : Submodule Ω V} (h12 : W₁ ≤ W₂) (hk : W₂ ⊓ LinearMap.ker f ≤ W₁) {y : V'}
    (hy : y ∈ W₁.map f) : adjoinRootMaximalIdeal ν f W₁ y = adjoinRootMaximalIdeal ν f W₂ y := by
  obtain ⟨w, hw, rfl⟩ := hy
  unfold adjoinRootMaximalIdeal
  congr 1
  ext s
  constructor
  · rintro ⟨v, hvImpl, hfv, rfl⟩
    exact ⟨v, h12 hvImpl, hfv, rfl⟩
  · rintro ⟨v, hvImpl, hfv, rfl⟩
    refine ⟨v, ?_, hfv, rfl⟩
    have : v - w ∈ W₂ ⊓ LinearMap.ker f :=
      Submodule.mem_inf.2 ⟨W₂.sub_mem hvImpl (h12 hw), LinearMap.mem_ker.2 (by rw [map_sub, hfv, sub_self])⟩
    simpa using W₁.add_mem (hk this) hw

theorem coeffLeCard (la : NormValuationMeanVData) (hb : ElimInrCondition L t) {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V}
    (hA : SubmoduleSpanCondition_2 ν W) {δ : ℝ} (hδ : 0 < δ) {e : ℕ → V} {i : ℕ} (hW : submoduleInProof_653 Ω e (i + 1 + 1) ≤ W)
    (hli : LinearIndependent Ω (fun j : Fin (i + 1 + 1) => e j))
    (hmax : ∀ v ∈ W, v ∉ submoduleInProof_653 Ω e i → integralIdentity_2 ν (submoduleInProof_653 Ω e i ⊔ Ω ∙ v) ≤ integralIdentity_2 ν (submoduleInProof_653 Ω e (i + 1)) + δ) :
    integralIdentity_2 ν (submoduleInProof_653 Ω e (i + 1 + 1)) - integralIdentity_2 ν (submoduleInProof_653 Ω e (i + 1)) ≤
      integralIdentity_2 ν (submoduleInProof_653 Ω e (i + 1)) - integralIdentity_2 ν (submoduleInProof_653 Ω e i) + 4 * δ := by
  set A := submoduleInProof_653 Ω e i
  set A₂ := submoduleInProof_653 Ω e (i + 1 + 1)
  have hSubmoduleBoundIdentity : A ≤ A₂ := submoduleBound_118 e (by omega)
  have D := la.degree L Ω t hb V (V ⧸ A) V
  have D' := la.degree L Ω t hb (V ⧸ A) V V
  have hA₂ : SubmoduleSpanCondition_2 ν A₂ := D.sub ν W A₂ hA hW
  have hkerImpl : A₂ ⊓ LinearMap.ker A.mkQ = A := by rw [Submodule.ker_mkQ]; exact inf_eq_right.2 hSubmoduleBoundIdentity
  obtain ⟨hq, hdegImpl⟩ := D.parEqShift ν A.mkQ A₂ hA₂
  rw [hkerImpl] at hdegImpl
  have : FiniteDimensional Ω A₂ := FiniteDimensional.span_of_finite Ω ((Set.finite_lt_nat _).image e)
  have hfin : finrank Ω (A₂.map A.mkQ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mkQ.domRestrict A₂)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hSubmoduleBoundIdentity).finrank_eq, finrankEqI hli,
      finrankEqI (linearIndependentGt_17 hli (by omega))] at h
    omega
  have hNeInProof : A₂.map A.mkQ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨y, hy, hy0, finsuppSingle_53⟩ := D'.small _ _ δ hq hNeInProof hδ
  obtain ⟨v, hMkQ_4, rfl⟩ := hy
  have algebraMapInProof_153 : v ∉ A := fun h => hy0 (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)
  have hvW : v ∈ W := hW hMkQ_4
  have hBMemW : A ⊔ Ω ∙ v ≤ W := sup_le (hSubmoduleBoundIdentity.trans hW) ((Submodule.span_singleton_le_iff_mem _ _).2 hvW)
  have hSupLeIdentity : A ⊔ Ω ∙ v ≤ A₂ := sup_le hSubmoduleBoundIdentity ((Submodule.span_singleton_le_iff_mem _ _).2 hMkQ_4)
  have hB : SubmoduleSpanCondition_2 ν (A ⊔ Ω ∙ v) := D.sub ν W _ hA hBMemW
  obtain ⟨-, hNatDegreeEqNatDegreeMulLe⟩ := D.parEqShift ν A.mkQ _ hB
  have hLinearMapIdentity_5 : (A ⊔ Ω ∙ v) ⊓ LinearMap.ker A.mkQ = A := by
    rw [Submodule.ker_mkQ]; exact inf_eq_right.2 le_sup_left
  rw [hLinearMapIdentity_5] at hNatDegreeEqNatDegreeMulLe
  have hAlgebraMapEqAeval_6 : (A ⊔ Ω ∙ v).map A.mkQ = Ω ∙ A.mkQ v := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hcong : integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) A.mkQ (A ⊔ Ω ∙ v)) ((A ⊔ Ω ∙ v).map A.mkQ) =
      integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) A.mkQ A₂) ((A ⊔ Ω ∙ v).map A.mkQ) :=
    integralIdentityIdentity_11 fun b y hy => kerEquiv (ν b) A.mkQ hSupLeIdentity (by rw [hkerImpl]; exact le_sup_left) hy
  rw [hAlgebraMapEqAeval_6] at hcong
  obtain ⟨-, hLogBound_36⟩ := D'.line _ _ (A.mkQ v) hq (Submodule.mem_map_of_mem hMkQ_4) hy0
  rw [hAlgebraMapEqAeval_6] at hNatDegreeEqNatDegreeMulLe
  have h2 : ((finrank Ω (A₂.map A.mkQ) : ℕ) : ℝ) = 2 := by rw [hfin]; norm_num
  rw [h2, hdegImpl] at finsuppSingle_53
  have hm := hmax v hvW algebraMapInProof_153
  linarith

end Arithmetic.Parshin.CanonicalClassInequality.SubmoduleIntegralIdentityCondition_2

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves SubmoduleIntegralIdentityCondition_2
open scoped NNReal

theorem spanRangeFiniteDimensional : GroundConditionCondition_4 := by
  intro evalEqPow L Ω _ _ _ t hb V _ _ ν W k ε hA hk hε
  have la := evalEqPow.spanRange_3
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, he, -⟩ := hA
    rw [← he]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  set n := finrank Ω W
  set δ := ε / (4 * ((n : ℝ) * n + 1)) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  obtain ⟨e, heW, hli, hmax⟩ := submoduleBound_34 W (integralIdentity_2 ν) k δ hk hδ n le_rfl
  have hSubmoduleIdentity_136 : ∀ j ≤ n, submoduleInProof_653 Ω e j ≤ W := fun j hj => submoduleLeW_4 fun i hi => heW i (by omega)
  refine ⟨n, fun i => e i, hli, ?_, ?_⟩
  · rw [rangeIdentity_260]
    exact Submodule.eq_of_le_of_finrank_eq (hSubmoduleIdentity_136 n le_rfl) (finrankEqI hli)
  · have himgImpl : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j ≤ i} = e '' {j | j < (i : ℕ) + 1} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hj), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) + 1 := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.le_iff_val_le_val.2 (show j ≤ (i : ℕ) by omega), rfl⟩
    have hMkQ : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j < i} = e '' {j | j < (i : ℕ)} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Fin.lt_def.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.lt_def.2 (show j < (i : ℕ) by omega), rfl⟩
    have hstepImpl : ∀ i : Fin n, polynomialIdentity_2 (Ω := Ω) ν (fun j : Fin n => e j) i =
        integralIdentity_2 ν (submoduleInProof_653 Ω e ((i : ℕ) + 1)) - integralIdentity_2 ν (submoduleInProof_653 Ω e i) := by
      intro i
      simp only [polynomialIdentity_2]
      rw [himgImpl, hMkQ]
      rfl
    let s : ℕ → ℝ := fun i => integralIdentity_2 ν (submoduleInProof_653 Ω e (i + 1)) - integralIdentity_2 ν (submoduleInProof_653 Ω e i)
    have hsum : ∑ i, max 0 (polynomialIdentity_2 (Ω := Ω) ν (fun j : Fin n => e j) i) =
        ∑ i ∈ Finset.range n, max 0 (s i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => max 0 (s i)) n]
      exact Finset.sum_congr rfl fun i _ => by rw [hstepImpl i]
    have hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + 4 * δ := fun i hi =>
      coeffLeCard la hb hA hδ (hSubmoduleIdentity_136 _ (by omega)) (linearIndependentGt_17 hli (by omega)) (hmax i (by omega))
    have hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => integralIdentity_2 ν (submoduleInProof_653 Ω e i)) j, submoduleEqBot_5,
        submoduleEqZero_2 (la.mean L Ω t hb) ν, sub_zero]
      exact hk _ (hSubmoduleIdentity_136 j hj)
    have hbound := rangeLeAdd_14 s n k (4 * δ) (by positivity) hmono hpre
    have h4 : 4 * δ * ((n : ℝ) * n + 1) = ε := by
      rw [hAddIdentity_8]
      field_simp
    have h5 : (n : ℝ) * n * (4 * δ) = ε - 4 * δ := by rw [← h4]; ring
    rw [hsum]
    linarith

end Arithmetic.Parshin.CanonicalClassInequality
