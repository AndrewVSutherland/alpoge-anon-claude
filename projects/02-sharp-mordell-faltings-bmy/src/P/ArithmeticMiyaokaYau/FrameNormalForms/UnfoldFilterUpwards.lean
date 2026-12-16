import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Module NumberField DynamicalSetting Filter
open scoped Classical Pointwise

namespace LogHeightEqZeroOfSubsingletonTheory

theorem disjointUnionIdentity_3 {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (T : Ext E)
    {f g : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ} (hf : (Function.support fun v => f (T.fin v)).Finite)
    (hg : (Function.support fun v => g (T.fin v)).Finite) :
    T.disjointUnionImpl (fun v => f v + g v) = T.disjointUnionImpl f + T.disjointUnionImpl g := by
  unfold Ext.disjointUnionImpl
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem countableEqEval (hP : PluricanonicalDegree.NumberFieldPlaceCondition) (Z : Finset AlgebraicClosureCarrier) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E AlgebraicClosureCarrier) (T : Ext E),
      PluricanonicalDegree.Std T ∧ ∀ a ∈ Z, subalgebraInProof E a := by
  obtain ⟨-, h2, -⟩ := hP.plain ℚ
  obtain ⟨E, _, _, _, -, hE⟩ := h2 Z
  obtain ⟨T, hT⟩ := hP.ext E
  exact ⟨E, _, _, _, T, hT, hE⟩

theorem finrankStrictBound_4 (E : Type) [Field E] [NumberField E] : (0 : ℝ) < finrank ℚ E :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem supportEqFinrank_3 (hP : PluricanonicalDegree.NumberFieldPlaceCondition) {K E : Type} [Field K] [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier]
    (T : Ext E) (φ : K → AlgebraicClosureCarrier) (S : Finset K) (hE : ∀ s ∈ S, subalgebraInProof E (φ s)) (hS : ∃ s ∈ S, φ s ≠ 0) :
    (Function.support fun v => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ, T.fin v⟩ S)).Finite ∧
      T.disjointUnionImpl (fun v => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ, v⟩ S)) = finrank ℚ E * mvPowerSeriesDvdDiagonal φ S := by
  obtain ⟨s, hs, h0⟩ := hS
  have hNeInProof : (fun a : S => φ a) ≠ 0 := fun h => h0 (congrFun h ⟨s, hs⟩)
  exact (hP.sum E T S (fun a : S => φ a) (fun a => hE a a.2)).1 hNeInProof

theorem valueNonneg_158 {K : Type} (φ : K → AlgebraicClosureCarrier) (S : Finset K) : 0 ≤ mvPowerSeriesDvdDiagonal φ S := by
  unfold mvPowerSeriesDvdDiagonal heightImpl
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem univIdentity_28 {K ι : Type} [Fintype ι] [DecidableEq K] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (Finset.univ.image c : Finset K) :=
      ⟨fun ⟨a, ha⟩ => by obtain ⟨j, -, -⟩ := Finset.mem_image.mp ha; exact hι.false j⟩
    simp
  · have : Nonempty (Finset.univ.image c : Finset K) :=
      ⟨⟨c hι.some, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨a, ha⟩ => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact le_ciSup (Finite.bddAbove_range fun j => g (c j)) j
    · exact ciSup_le fun j => le_ciSup (f := fun a : (Finset.univ.image c : Finset K) => g a)
        (Finite.bddAbove_range _) ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem disjointUnionBound (hP : PluricanonicalDegree.NumberFieldPlaceCondition) {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (T : Ext E)
    (hT : PluricanonicalDegree.Std T) {A B : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ} {M L : ℕ} (hM : M ≠ 0)
    (hA : (Function.support fun v => A (T.fin v)).Finite) (hB : (Function.support fun v => B (T.fin v)).Finite)
    (h : ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, Real.log (v (M : AlgebraicClosureCarrier)) + A v ≤ Real.log L + B v ∧
      (IsNonarchimedean v → Real.log (v (M : AlgebraicClosureCarrier)) + A v ≤ B v)) :
    T.disjointUnionImpl A ≤ T.disjointUnionImpl B + finrank ℚ E * Real.log L := by
  obtain ⟨-, -, -, -, hn⟩ := hP.plain E
  obtain ⟨hnfImpl, hns⟩ := hn M hM
  have hMq : (M : AlgebraicClosureCarrier) = up (M : E) := (map_natCast (algebraMap E AlgebraicClosureCarrier) M).symm
  have hinf : ∀ u, A (T.inf u) ≤ B (T.inf u) + (Real.log L - Real.log M) := fun u => by
    obtain ⟨σ, hσ⟩ := hT.inf u
    have h1 := (h (T.inf u)).1
    rw [hσ, map_natCast, Complex.norm_natCast] at h1
    linarith
  have hfin : ∀ u : FinitePlace E, A (T.fin u) ≤ B (T.fin u) - Real.log (u (M : E)) := fun u => by
    have h1 := (h (T.fin u)).2 (hT.fin u)
    rw [hMq, T.evalEqZero_10] at h1
    linarith
  have hm : (∑ u : InfinitePlace E, (u.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have sInf : ∑ u : InfinitePlace E, (u.mult : ℝ) * A (T.inf u) ≤
      ∑ u : InfinitePlace E, (u.mult : ℝ) * B (T.inf u) + finrank ℚ E * (Real.log L - Real.log M) := by
    calc _ ≤ ∑ u : InfinitePlace E, (u.mult : ℝ) * (B (T.inf u) + (Real.log L - Real.log M)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinf u) (Nat.cast_nonneg _)
      _ = _ := by rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]; simp only [mul_add]
  have hFinEqBy : ∑ᶠ u, A (T.fin u) ≤ ∑ᶠ u, B (T.fin u) + finrank ℚ E * Real.log M := by
    have hg : (Function.support fun u : FinitePlace E => B (T.fin u) - Real.log (u (M : E))).Finite :=
      (hB.union hnfImpl).subset (Function.support_sub _ _)
    calc _ ≤ ∑ᶠ u : FinitePlace E, (B (T.fin u) - Real.log (u (M : E))) := finsum_le_finsum hA hg hfin
      _ = _ := by rw [finsum_sub_distrib hB hnfImpl, hns]; ring
  unfold Ext.disjointUnionImpl
  linarith

end LogHeightEqZeroOfSubsingletonTheory

open LogHeightEqZeroOfSubsingletonTheory in
theorem unfoldFilterUpwards : AlgebraicDualCondition_3 := by
  unfold AlgebraicDualCondition_3 HyperbolicUniformPointsCondition FilterCharZeroCondition
  intro hP hSup linkInProof_4 I U K _ _ _ φ κ _ a hφ _
  refine ⟨fun S T hS hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, ht0Impl⟩ := hT
    filter_upwards [genTendsto hφ (hSup K S T).2, genTendsto hφ (hSup K T S).2, hφ.lamNeZero hs0, hφ.lamNeZero ht0Impl,
      hφ.mul s t] with i h1 h2 h3 h4 h5
    refine ⟨valueNonneg_158 _ _, ?_⟩
    obtain ⟨E, _, _, _, sumEqSub, -, hE⟩ := countableEqEval hP ((S ∪ T ∪ S * T).image (φ i))
    have hinImpl : ∀ x ∈ S ∪ T ∪ S * T, subalgebraInProof E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨dualInProof_2, eSImpl⟩ := supportEqFinrank_3 hP sumEqSub (φ i) S (fun x hx => hinImpl x (by simp [hx])) ⟨s, hsS, h3⟩
    obtain ⟨submoduleInProof_51, eT⟩ := supportEqFinrank_3 hP sumEqSub (φ i) T (fun x hx => hinImpl x (by simp [hx])) ⟨t, htT, h4⟩
    obtain ⟨-, hInfInProof_6⟩ := supportEqFinrank_3 hP sumEqSub (φ i) (S * T) (fun x hx => hinImpl x (by simp [hx]))
      ⟨s * t, Finset.mul_mem_mul hsS htT, by rw [h5]; exact mul_ne_zero h3 h4⟩
    have hfunImpl : (fun v => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ (S * T))) =
        fun v => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ S) + Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ T) := by
      funext v
      have pS : 0 < IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ S := (h1 v).2.mpr ⟨s, hsS, hs0⟩
      have idealMvPolynomial_4 : 0 < IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ T := (h2 v).2.mpr ⟨t, htT, ht0Impl⟩
      rw [← Real.log_mul pS.ne' idealMvPolynomial_4.ne']
      exact congrArg Real.log (h1 v).1
    exact mul_left_cancel₀ (finrankStrictBound_4 E).ne' (by rw [← hInfInProof_6, hfunImpl, disjointUnionIdentity_3 sumEqSub dualInProof_2 submoduleInProof_51, eSImpl, eT, mul_add])
  · intro hD
    obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, ht0Impl⟩ := hT
    obtain ⟨M, L, hM, hL, hC⟩ := linkInProof_4 K S T hD
    refine ⟨Real.log L, ?_⟩
    filter_upwards [genTendsto hφ hC, genTendsto hφ (hSup K S T).2, genTendsto hφ (hSup K T S).2, hφ.lamNeZero hs0,
      hφ.lamNeZero ht0Impl] with i h1 h2 h3 h4 h5
    obtain ⟨E, _, _, _, sumEqSub, hstdImpl, hE⟩ := countableEqEval hP ((S ∪ T).image (φ i))
    have hinImpl : ∀ x ∈ S ∪ T, subalgebraInProof E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨dualInProof_2, eSImpl⟩ := supportEqFinrank_3 hP sumEqSub (φ i) S (fun x hx => hinImpl x (by simp [hx])) ⟨s, hsS, h4⟩
    obtain ⟨submoduleInProof_51, eT⟩ := supportEqFinrank_3 hP sumEqSub (φ i) T (fun x hx => hinImpl x (by simp [hx])) ⟨t, htT, h5⟩
    have hMq : (M : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ,
        Real.log (v (M : AlgebraicClosureCarrier)) + Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ S) ≤
          Real.log L + Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ T) ∧
        (IsNonarchimedean v → Real.log (v (M : AlgebraicClosureCarrier)) + Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ S) ≤
          Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ T)) := by
      intro v
      have hvImpl : 0 < v (M : AlgebraicClosureCarrier) := v.pos hMq
      have pS : 0 < IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ S := (h2 v).2.mpr ⟨s, hsS, hs0⟩
      have idealMvPolynomial_4 : 0 < IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ T := (h3 v).2.mpr ⟨t, htT, ht0Impl⟩
      refine ⟨?_, fun hna => ?_⟩
      · rw [← Real.log_mul hvImpl.ne' pS.ne', ← Real.log_mul hL'.ne' idealMvPolynomial_4.ne']
        exact Real.log_le_log (mul_pos hvImpl pS) (h1 v).1
      · rw [← Real.log_mul hvImpl.ne' pS.ne']
        exact Real.log_le_log (mul_pos hvImpl pS) ((h1 v).2 hna)
    have key := disjointUnionBound hP sumEqSub hstdImpl hM dualInProof_2 submoduleInProof_51 hle
    rw [eSImpl, eT] at key
    have hd := finrankStrictBound_4 E
    nlinarith
  · intro f i
    have : Subsingleton (({f} : Finset K) : Type) :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
    unfold mvPowerSeriesDvdDiagonal heightImpl
    rw [Height.logHeight_eq_zero_of_subsingleton, zero_div]
  · intro ι _ c
    filter_upwards [hφ.one] with i h1
    obtain ⟨E, _, _, _, sumEqSub, -, hE⟩ := countableEqEval hP ((insert 1 (Finset.univ.image c)).image (φ i))
    have hinImpl : ∀ x ∈ insert 1 (Finset.univ.image c), subalgebraInProof E (φ i x) :=
      fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨-, e1⟩ := supportEqFinrank_3 hP sumEqSub (φ i) _ hinImpl ⟨1, Finset.mem_insert_self _ _, by rw [h1]; exact one_ne_zero⟩
    have e2 := (hP.sum E sumEqSub ι (fun j => φ i (c j))
      (fun j => hinImpl _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2.2
    have hsup : ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ (insert 1 (Finset.univ.image c)) =
        max 1 (⨆ j, v (φ i (c j))) := by
      intro v
      obtain ⟨-, hU, -, hsingImpl, -⟩ := (hSup K {1} (Finset.univ.image c)).1 ⟨AlgebraicClosureCarrier, φ i, v⟩
      rw [Finset.insert_eq, hU, hsingImpl]
      show max (v (φ i 1)) (⨆ a : (Finset.univ.image c : Finset K), v (φ i a)) = _
      rw [h1, map_one, univIdentity_28 (fun x => v (φ i x)) c]
    have hfunImpl : (fun v => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨AlgebraicClosureCarrier, φ i, v⟩ (insert 1 (Finset.univ.image c)))) =
        fun v => Real.log (max 1 (⨆ j, v (φ i (c j)))) := by
      funext v
      rw [hsup v]
    exact mul_left_cancel₀ (finrankStrictBound_4 E).ne' (by rw [← e1, hfunImpl]; exact e2)

end Arithmetic.Parshin.SpecialisationHeights
