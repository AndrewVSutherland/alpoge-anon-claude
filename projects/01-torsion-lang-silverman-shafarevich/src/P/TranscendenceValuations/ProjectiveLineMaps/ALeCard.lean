import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.CoeffEqSupport
import P.TranscendenceValuations.ProjectiveLineMaps.SetupSplits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Matrix

namespace X

variable {L : Type} [Field L]

lemma detLeCard_25 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) :
    v M.det ≤ coeffEqSupport v (Fintype.card ι).factorial * ∏ i, isUnitIffEval v M i :=
  detBound_4 v M _ (Finset.prod_nonneg fun i _ => valueNonneg_64 v M i)
    (fun σ => Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => leCiSupOfLeLeRflLe v M i (σ i)))

lemma factorialPos_6 (v : AbsoluteValue L ℝ) (n : ℕ) : 0 < coeffEqSupport v n.factorial :=
  lt_of_lt_of_le one_pos (oneBound_157 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)))

lemma factorialBound_37 (v : AbsoluteValue L ℝ) (n : ℕ) :
    coeffEqSupport v n.factorial ≤ n.factorial := by
  by_cases hvImpl : IsNonarchimedean ⇑v
  · rw [oneIdentity_183 hvImpl]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  · rw [nIdentity_24 hvImpl]

lemma logLeSubmodule_6 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log (coeffEqSupport v (Fintype.card ι).factorial) ≤ submoduleInProof_43 v M := by
  have hP : 0 < ∏ i, isUnitIffEval v M i := Finset.prod_pos fun i _ => valuePos_140 v M hM i
  have hc := factorialPos_6 v (Fintype.card ι)
  have h := Real.log_le_log (v.pos hM) (detLeCard_25 v M)
  rw [Real.log_mul hc.ne' hP.ne',
    Real.log_prod (fun i _ => (valuePos_140 v M hM i).ne')] at h
  unfold submoduleInProof_43
  linarith

lemma logLeSubmodule_5 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log ((Fintype.card ι).factorial : ℝ) ≤ submoduleInProof_43 v M :=
  le_trans (neg_le_neg (Real.log_le_log (factorialPos_6 v _) (factorialBound_37 v _)))
    (logLeSubmodule_6 v M hM)

lemma submoduleNonneg_6 {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue L ℝ} (hvImpl : IsNonarchimedean ⇑v) (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    0 ≤ submoduleInProof_43 v M := by
  have h := logLeSubmodule_6 v M hM
  rwa [oneIdentity_183 hvImpl, Real.log_one, neg_zero] at h

lemma isRatLeSqrt {E α : Type} [AddCommGroup E] [Module L E] [Module.Finite L E]
    (W : Submodule L E) (F : α → E) (hF : Submodule.span L (Set.range F) = W) (n : ℕ)
    (hn : Module.finrank L W = n) :
    ∃ c : Fin n → α, LinearIndependent L (F ∘ c) ∧ Submodule.span L (Set.range (F ∘ c)) = W := by
  obtain ⟨κ', a, _, hspImpl, hli⟩ := exists_linearIndependent' L F
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = n := by
    rw [← finrank_span_eq_card hli, hspImpl, hF, hn]
  let e : Fin n ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← hF, ← hspImpl]
  congr 1
  exact e.surjective.range_comp (F ∘ a)

theorem logLeSubmodule_4 {r r' : ℕ} (v : AbsoluteValue L ℝ) (M M' : Matrix (Fin r) (Fin r) L)
    (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (hT : ∀ d, T.mulVec d = 0 → d = 0)
    (submoduleFrame_2 : M * S = diagonal la * (M * T)) (hMulEqDiagonal : M' * S = diagonal la' * (M' * T))
    (ha : 0 < a) (hla : ∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i))
    (hProdMemLa : ∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤ submoduleInProof_43 v M + submoduleInProof_43 v M' + 2 * Real.log (isNonarchimedeanFactorial v r) := by
  classical
  have hcf := factorialPos_6 v r
  have hFactorialEqBy_9 : coeffEqSupport v r.factorial ≤ isNonarchimedeanFactorial v r := by
    rw [factorialIdentity_7]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · exact le_mul_of_one_le_right hcf.le (one_le_pow₀ (oneBound_157 v hpos))
  rcases Nat.eq_zero_or_pos r' with h0 | hk
  · subst h0
    have h1 := hla ∅ (by simp)
    have h2 := hProdMemLa ∅ (by simp)
    rw [Finset.prod_empty] at h1 h2
    have hl1Impl := Real.log_le_log ha h1
    rw [Real.log_one] at hl1Impl
    have hl2Impl := Real.log_nonneg h2
    have hD := logLeSubmodule_6 v M hM
    have hD' := logLeSubmodule_6 v M' hM'
    have hk := Real.log_le_log hcf hFactorialEqBy_9
    rw [Fintype.card_fin] at hD hD'
    linarith
  · have hcol : ∀ (N : Matrix (Fin r) (Fin r') L) (d : Fin r' → L),
        (∑ b, d b • fun l => N l b) = N.mulVec d := by
      intro N d
      funext l
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hLinearIndependentIdentity_3 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => T l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have h := hT d (by rw [← hcol]; exact hd)
        exact fun i => congrFun h i
    have hrrImpl : r' ≤ r := by simpa using hLinearIndependentIdentity_3.fintype_card_le_finrank
    have hLamNeZero : ∀ i, la i ≠ 0 := by
      intro i hi
      obtain ⟨J, hJImpl, hJcImpl⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
        (n := r' - 1) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega)
      have hIMemRange : i ∉ J := fun h => by simpa using hJImpl h
      have hc : (insert i J).card = r' := by
        rw [Finset.card_insert_of_notMem hIMemRange, hJcImpl]
        omega
      have h := hla _ hc
      rw [Finset.prod_insert hIMemRange, hi, map_zero, zero_mul] at h
      linarith
    have hLinearIndependentIdentity_14 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => S l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have hSd : S.mulVec d = 0 := by rw [← hcol]; exact hd
        have h1 : (diagonal la * (M * T)).mulVec d = 0 := by
          rw [← submoduleFrame_2, ← Matrix.mulVec_mulVec, hSd, Matrix.mulVec_zero]
        have h2 : (M * T).mulVec d = 0 := by
          funext i
          have h3 := congrFun h1 i
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at h3
          exact (mul_eq_zero.mp h3).resolve_left (hLamNeZero i)
        rw [← Matrix.mulVec_mulVec] at h2
        have h4 := hT d (Matrix.eq_zero_of_mulVec_eq_zero hM h2)
        exact fun i => congrFun h4 i
    have h := ProjectiveLineDynamics.logLeSubmodule v M M' S T hM hM' hLinearIndependentIdentity_14 hLinearIndependentIdentity_3 la la'
      (by rw [Matrix.mul_assoc]; exact submoduleFrame_2) (by rw [Matrix.mul_assoc]; exact hMulEqDiagonal) a a' ha
      (by rw [Fintype.card_fin]; exact hk) (by rw [Fintype.card_fin]; exact hla)
      (by rw [Fintype.card_fin]; exact hProdMemLa)
    rwa [Fintype.card_fin] at h

end X

open NumberField in
theorem finitePlaceLeHeight {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    (∀ S : Finset (FinitePlace L),
      ∑ w ∈ S, X.submoduleInProof_43 w.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) ∧
    (∀ v : InfinitePlace L,
      X.submoduleInProof_43 v.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) := by
  classical
  set natDegreeEqQ : ℝ := Real.log ((Fintype.card ι).factorial : ℝ) with logCard_18
  have canonicalHeights_8 : 0 ≤ natDegreeEqQ := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have mulLeAdd : ∀ i, M i ≠ 0 := fun i h =>
    hM (Matrix.det_eq_zero_of_row_eq_zero i (fun l => by simp [h]))
  let E : Set (FinitePlace L) :=
    (⋃ p ∈ ({p : ι × ι | M p.1 p.2 ≠ 0} : Set (ι × ι)),
      Function.mulSupport (fun w : FinitePlace L => w.1 (M p.1 p.2))) ∪
    Function.mulSupport (fun w : FinitePlace L => w.1 M.det)
  have hE : E.Finite := by
    refine Set.Finite.union ?_ (FinitePlace.hasFiniteMulSupport hM)
    exact Set.Finite.biUnion (Set.toFinite _) (fun p hp => FinitePlace.hasFiniteMulSupport hp)
  have hLa : ∀ w ∉ E, ∀ i, X.isUnitIffEval w.1 M i = 1 := by
    intro w hw i
    obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ : ∃ l, M i l ≠ 0 := Function.ne_iff.mp (mulLeAdd i)
    have : Nonempty ι := ⟨analyticAtInProof⟩
    have honeImpl : ∀ l, M i l ≠ 0 → w.1 (M i l) = 1 := by
      intro l hl
      by_contra h
      exact hw (Or.inl (Set.mem_biUnion (x := (i, l)) hl h))
    apply le_antisymm
    · apply ciSup_le
      intro l
      by_cases hl : M i l = 0
      · simp [hl]
      · exact (honeImpl l hl).le
    · exact (honeImpl analyticAtInProof hAlgebraMapNeZero).symm.le.trans (X.leCiSupOfLeLeRflLe w.1 M i analyticAtInProof)
  have hh : ∀ T : Finset (FinitePlace L), E ⊆ ↑T → ∀ i, Height.logHeight (M i) =
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.isUnitIffEval v.1 M i) +
        ∑ w ∈ T, Real.log (X.isUnitIffEval w.1 M i) := by
    intro T hT i
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (mulLeAdd i)]
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply]
    have hsub : Function.mulSupport (fun w : FinitePlace L => ⨆ l, w.val (M i l)) ⊆ ↑T := by
      intro w hw
      by_contra hwTImpl
      exact hw (hLa w (fun h => hwTImpl (hT h)) i)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hpi : ∀ v : InfinitePlace L, 0 < ⨆ l, v.val (M i l) :=
      fun v => X.valuePos_140 v.1 M hM i
    have hpf : ∀ w : FinitePlace L, 0 < ⨆ l, w.val (M i l) :=
      fun w => X.valuePos_140 w.1 M hM i
    have hA : (∏ v : InfinitePlace L, (⨆ l, v.val (M i l)) ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne'
    have hB : (∏ w ∈ T, ⨆ l, w.val (M i l)) ≠ 0 := (Finset.prod_pos fun w _ => hpf w).ne'
    rw [Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'),
      Real.log_prod (fun w _ => (hpf w).ne')]
    simp only [Real.log_pow]
    rfl
  have hpf : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (v.1 M.det) +
        ∑ w ∈ T, Real.log (w.1 M.det) = 0 := by
    intro T hT
    have h := NumberField.prod_abs_eq_one hM
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at h
    have hsub : Function.mulSupport (fun w : FinitePlace L => w.val M.det) ⊆ ↑T :=
      fun w hw => hT (Or.inr hw)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
    have hA : (∏ v : InfinitePlace L, v.val M.det ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (v.1.pos hM) _).ne'
    have hB : (∏ w ∈ T, w.val M.det) ≠ 0 := (Finset.prod_pos fun w _ => w.1.pos hM).ne'
    have h2 := congrArg Real.log h
    rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (v.1.pos hM) _).ne'),
      Real.log_prod (fun w _ => (w.1.pos hM).ne')] at h2
    simp only [Real.log_pow] at h2
    exact h2
  have key : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ i, Height.logHeight (M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.submoduleInProof_43 v.1 M + ∑ w ∈ T, X.submoduleInProof_43 w.1 M := by
    intro T hT
    have h0 := hpf T hT
    have e1 : ∑ i, ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.isUnitIffEval v.1 M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.isUnitIffEval v.1 M i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have e2 : ∑ i, ∑ w ∈ T, Real.log (X.isUnitIffEval w.1 M i) = ∑ w ∈ T, ∑ i, Real.log (X.isUnitIffEval w.1 M i) :=
      Finset.sum_comm
    calc ∑ i, Height.logHeight (M i)
        = ∑ i, (∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.isUnitIffEval v.1 M i) +
            ∑ w ∈ T, Real.log (X.isUnitIffEval w.1 M i)) := Finset.sum_congr rfl fun i _ => hh T hT i
      _ = ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.isUnitIffEval v.1 M i) +
            ∑ w ∈ T, ∑ i, Real.log (X.isUnitIffEval w.1 M i) := by rw [Finset.sum_add_distrib, e1, e2]
      _ = _ := by
          simp only [X.submoduleInProof_43, mul_sub, Finset.sum_sub_distrib]
          linarith
  have hSubmoduleIdentity_43 : ∀ w : FinitePlace L, 0 ≤ X.submoduleInProof_43 w.1 M := fun w =>
    X.submoduleNonneg_6 (fun x y => FinitePlace.add_le w x y) M hM
  have hSubmoduleIdentity_116 : ∀ v : InfinitePlace L, -natDegreeEqQ ≤ X.submoduleInProof_43 v.1 M := fun v =>
    X.logLeSubmodule_5 v.1 M hM
  have hInfinitePlaceEqFinrank_2 : ∑ v : InfinitePlace L, (v.mult : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hlowImpl : -(Module.finrank ℚ L * natDegreeEqQ) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * X.submoduleInProof_43 v.1 M := by
    have h : ∑ v : InfinitePlace L, (v.mult : ℝ) * (-natDegreeEqQ) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.submoduleInProof_43 v.1 M :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hSubmoduleIdentity_116 v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hInfinitePlaceEqFinrank_2] at h
    linarith
  refine ⟨fun S => ?_, fun v0 => ?_⟩
  · have hT : E ⊆ ↑(S ∪ hE.toFinset) := by
      intro w hw
      simp [hw]
    have hk := key _ hT
    have hST : ∑ w ∈ S, X.submoduleInProof_43 w.1 M ≤ ∑ w ∈ S ∪ hE.toFinset, X.submoduleInProof_43 w.1 M :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => hSubmoduleIdentity_43 w)
    linarith
  · have hk := key hE.toFinset (by intro w hw; simpa using hw)
    have hT0Impl : 0 ≤ ∑ w ∈ hE.toFinset, X.submoduleInProof_43 w.1 M := Finset.sum_nonneg fun w _ => hSubmoduleIdentity_43 w
    have hv0Impl : (v0.mult : ℝ) * (X.submoduleInProof_43 v0.1 M + natDegreeEqQ) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.submoduleInProof_43 v.1 M + natDegreeEqQ) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * (X.submoduleInProof_43 v.1 M + natDegreeEqQ))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [hSubmoduleIdentity_116 v])) (Finset.mem_univ v0)
    have hexpImpl : ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.submoduleInProof_43 v.1 M + natDegreeEqQ) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.submoduleInProof_43 v.1 M + Module.finrank ℚ L * natDegreeEqQ := by
      rw [← hInfinitePlaceEqFinrank_2, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hm1 : (1 : ℝ) ≤ v0.mult := InfinitePlace.one_le_mult
    have hnn : 0 ≤ X.submoduleInProof_43 v0.1 M + natDegreeEqQ := by linarith [hSubmoduleIdentity_116 v0]
    have h3 : X.submoduleInProof_43 v0.1 M + natDegreeEqQ ≤ (v0.mult : ℝ) * (X.submoduleInProof_43 v0.1 M + natDegreeEqQ) :=
      le_mul_of_one_le_left hnn hm1
    linarith

theorem aLeCard {L Pt ι : Type} [Field L] [Fintype ι] (V V' : Submodule L (Pt → L))
    (g : ι → Pt → L) (Z Z' : Finset Pt) (hVV : V' ≤ V)
    (hg : Submodule.span L (Set.range g) = V)
    (hZZ : ∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) :
    ∃ (z z' : Fin (finrankLeMinpoly V Z) ↪ Pt) (c : Fin (finrankLeMinpoly V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
      (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧
      (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
      ∀ (v : AbsoluteValue L ℝ) (s t : Pt → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
        (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
        (∀ I : Finset (Fin (finrankLeMinpoly V Z)), I.card = finrankLeMinpoly V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
        (∀ I : Finset (Fin (finrankLeMinpoly V Z)), I.card = finrankLeMinpoly V' Z →
          ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
          Real.log a - Real.log a' ≤ X.submoduleInProof_43 v (Matrix.of fun i l => g (c l) (z i)) +
            X.submoduleInProof_43 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * Real.log (X.isNonarchimedeanFactorial v (finrankLeMinpoly V Z)) := by
  classical
  set hValuationSubringEqRangeStep : (Pt → L) →ₗ[L] (Z → L) := LinearMap.funLeft L L (Subtype.val : Z → Pt) with hLinearIndependentEqBy_3
  have hLa_6 : ∀ (φ : Pt → L) (x : Z), hValuationSubringEqRangeStep φ x = φ x.1 := fun φ x => rfl
  have hgV : ∀ a, g a ∈ V := fun a => by rw [← hg]; exact Submodule.subset_span ⟨a, rfl⟩
  have logHeightLeFinrank : ∀ (d : Fin (finrankLeMinpoly V Z) → L) (c : Fin (finrankLeMinpoly V Z) → ι) (p : Pt),
      (∑ l, d l • g (c l)) p = ∑ l, g (c l) p * d l := by
    intro d c p
    simp [Finset.sum_apply, mul_comm]
  obtain ⟨c, hLinearIndependentEqBy_6, hLa_10⟩ := X.isRatLeSqrt (V.map hValuationSubringEqRangeStep) (fun a => hValuationSubringEqRangeStep (g a)) (by
      rw [← hg, Submodule.map_span]
      congr 1
      ext y
      simp) (finrankLeMinpoly V Z) rfl
  have hcoord : ∀ φ ∈ V, ∃ d : Fin (finrankLeMinpoly V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      φ p = ∑ l, g (c l) p * d l := by
    intro φ hφ
    have hmem : hValuationSubringEqRangeStep φ ∈ Submodule.span L (Set.range ((fun a => hValuationSubringEqRangeStep (g a)) ∘ c)) := by
      rw [hLa_10]
      exact Submodule.mem_map_of_mem hφ
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
    refine ⟨d, ?_⟩
    have hψ : (φ - ∑ l, d l • g (c l)) ∈ V :=
      V.sub_mem hφ (V.sum_mem fun l _ => V.smul_mem _ (hgV (c l)))
    have hZ0 : ∀ z ∈ Z, (φ - ∑ l, d l • g (c l)) z = 0 := by
      intro z hz
      have h1 := congrFun hd ⟨z, hz⟩
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, Function.comp_apply, hLa_6, smul_eq_mul] at h1
      rw [Pi.sub_apply, logHeightLeFinrank, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hToRealEqENNReal_3 := (hZZ _ hψ).mp hZ0
    intro p hp
    have h0 : (φ - ∑ l, d l • g (c l)) p = 0 := hp.elim (hZ0 p) (hToRealEqENNReal_3 p)
    rw [Pi.sub_apply, logHeightLeFinrank, sub_eq_zero] at h0
    exact h0
  have hAlgebraicIndependentEqRestrict_3 : ∀ d : Fin (finrankLeMinpoly V Z) → L, (∀ x : Z, ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    have h := (Fintype.linearIndependent_iff.mp hLinearIndependentEqBy_6) d (by
      funext x
      rw [Finset.sum_apply]
      simpa [hLa_6, mul_comm] using hd x)
    funext l
    exact h l
  have hDIdentity_7 : ∀ d : Fin (finrankLeMinpoly V Z) → L, (∀ x : Z', ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    apply hAlgebraicIndependentEqRestrict_3
    have hψ : (∑ l, d l • g (c l)) ∈ V := V.sum_mem fun l _ => V.smul_mem _ (hgV (c l))
    have h' := (hZZ _ hψ).mpr (fun z hz => (logHeightLeFinrank d c z).trans (hd ⟨z, hz⟩))
    intro x
    exact (logHeightLeFinrank d c x.1).symm.trans (h' x.1 x.2)
  obtain ⟨zzImpl, hzzImpl, hdetImpl⟩ :=
    X.injectiveNeZero (fun (x : Z) (l : Fin (finrankLeMinpoly V Z)) => g (c l) x.1) hAlgebraicIndependentEqRestrict_3
  obtain ⟨hHdet_8, hHdet_6, hdet'⟩ :=
    X.injectiveNeZero (fun (x : Z') (l : Fin (finrankLeMinpoly V Z)) => g (c l) x.1) hDIdentity_7
  let z : Fin (finrankLeMinpoly V Z) ↪ Pt := ⟨fun i => (zzImpl i).1, Subtype.val_injective.comp hzzImpl⟩
  let z' : Fin (finrankLeMinpoly V Z) ↪ Pt := ⟨fun i => (hHdet_8 i).1, Subtype.val_injective.comp hHdet_6⟩
  obtain ⟨σ, hLinearIndependentEqBy_9, -⟩ := X.isRatLeSqrt (V'.map hValuationSubringEqRangeStep) (fun φ : V' => hValuationSubringEqRangeStep φ.1) (by
      conv_rhs => rw [← Submodule.span_eq V']
      rw [Submodule.map_span]
      congr 1
      ext y
      simp) (finrankLeMinpoly V' Z) rfl
  refine ⟨z, z', c, fun i => (zzImpl i).2, fun i => (hHdet_8 i).2, hdetImpl, hdet', ?_⟩
  intro v s t a a' hst ht ha hla hProdMemLa
  have hS : ∀ b : Fin (finrankLeMinpoly V' Z), ∃ d : Fin (finrankLeMinpoly V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (s * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => hcoord _ (hst _ (σ b).2).1
  have hT : ∀ b : Fin (finrankLeMinpoly V' Z), ∃ d : Fin (finrankLeMinpoly V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (t * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => hcoord _ (hst _ (σ b).2).2
  choose zMod_16 hdSImpl using hS
  choose natDegreeLeIffCoeffEqZeroCoeffEq hdT using hT
  let subringInProof_5 : Matrix (Fin (finrankLeMinpoly V Z)) (Fin (finrankLeMinpoly V' Z)) L := Matrix.of fun l b => zMod_16 b l
  let matrixInProof_24 : Matrix (Fin (finrankLeMinpoly V Z)) (Fin (finrankLeMinpoly V' Z)) L := Matrix.of fun l b => natDegreeLeIffCoeffEqZeroCoeffEq b l
  have hNormLeX : ∀ (w : Fin (finrankLeMinpoly V Z) → Pt), (∀ i, w i ∈ Z ∨ w i ∈ Z') → ∀ i b,
      ((Matrix.of fun i l => g (c l) (w i)) * subringInProof_5) i b = s (w i) * (σ b).1 (w i) ∧
      ((Matrix.of fun i l => g (c l) (w i)) * matrixInProof_24) i b = t (w i) * (σ b).1 (w i) := by
    intro w hw i b
    constructor
    · rw [Matrix.mul_apply]
      exact (hdSImpl b (w i) (hw i)).symm
    · rw [Matrix.mul_apply]
      exact (hdT b (w i) (hw i)).symm
  have hdiag : ∀ (w : Fin (finrankLeMinpoly V Z) → Pt), (∀ i, w i ∈ Z ∨ w i ∈ Z') → (∀ i, t (w i) ≠ 0) →
      (Matrix.of fun i l => g (c l) (w i)) * subringInProof_5 = Matrix.diagonal (fun i => s (w i) / t (w i)) *
        ((Matrix.of fun i l => g (c l) (w i)) * matrixInProof_24) := by
    intro w hw hwt
    ext i b
    rw [Matrix.diagonal_mul, (hNormLeX w hw i b).1, (hNormLeX w hw i b).2, div_mul_eq_mul_div,
      eq_div_iff (hwt i)]
    ring
  have hInjectiveIdentity_2 : ∀ d, matrixInProof_24.mulVec d = 0 → d = 0 := by
    intro d hd
    have hSumEqSumMem : (∑ b, d b • (σ b).1) ∈ V' := V'.sum_mem fun b _ => V'.smul_mem _ (σ b).2
    have hDivNeZeroDistinct_2 : ∀ i, (∑ b, d b • (σ b).1) (z i) = 0 := by
      intro i
      have h1 : ((Matrix.of fun i l => g (c l) (z i)) * matrixInProof_24).mulVec d = 0 := by
        rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero]
      have h2 := congrFun h1 i
      have h3 : ((Matrix.of fun i l => g (c l) (z i)) * matrixInProof_24).mulVec d i =
          t (z i) * (∑ b, d b • (σ b).1) (z i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by
          rw [(hNormLeX z (fun i => Or.inl (zzImpl i).2) i b).2]
          ring
      rw [h3, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ht i).1
    obtain ⟨e, he⟩ := hcoord _ (hVV hSumEqSumMem)
    have he0 : e = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hdetImpl
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact (he (zzImpl i).1 (Or.inl (zzImpl i).2)).symm.trans (hDivNeZeroDistinct_2 i)
    have hXMemSubmoduleDep_2 : hValuationSubringEqRangeStep (∑ b, d b • (σ b).1) = 0 := by
      funext x
      rw [hLa_6, he x.1 (Or.inl x.2), he0]
      simp
    have h := (Fintype.linearIndependent_iff.mp hLinearIndependentEqBy_9) d (by
      refine Eq.trans ?_ hXMemSubmoduleDep_2
      rw [map_sum]
      simp only [map_smul, Function.comp_apply])
    funext b
    exact h b
  exact X.logLeSubmodule_4 v (Matrix.of fun i l => g (c l) (z i)) (Matrix.of fun i l => g (c l) (z' i)) subringInProof_5 matrixInProof_24
    _ _ a a' hdetImpl hdet' hInjectiveIdentity_2 (hdiag z (fun i => Or.inl (zzImpl i).2) (fun i => (ht i).1))
    (hdiag z' (fun i => Or.inr (hHdet_8 i).2) (fun i => (ht i).2)) ha hla hProdMemLa

end ProjectiveLineDynamics
