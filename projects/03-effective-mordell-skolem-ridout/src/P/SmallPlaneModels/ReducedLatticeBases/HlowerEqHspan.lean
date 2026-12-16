module
public import P.SmallPlaneModels.ReducedLatticeBases.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

open NumberField Module
open scoped nonZeroDivisors

theorem NumberFieldToFunInfinitePlaceData.valueNonneg_3 {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E]
    [Module K E] (N : NumberFieldToFunInfinitePlaceData K E) (w : InfinitePlace K) (s : E) : 0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by
    have := N.smul w 0 0
    simpa using this
  have hneg : N.toFun w (-s) = N.toFun w s := by
    have h1 : w (-1 : K) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
    have := N.smul w (-1) s
    rw [h1, one_mul, neg_one_smul] at this
    exact this
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

theorem discrBound_3 (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
  have : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact_mod_cast this

theorem discrNatAbs_3 (hP : NumberFieldIntermediateField_8) (hR : NumberFieldIntermediateField_16)
    (hW : NumberFieldIntermediateField_11) (hA : NumberFieldIntermediateField_10)
    (hS : NumberFieldCondition_36) (hC : RangeCondition_14) : NumberFieldFinrankCondition_177 := by
  choose c hc using hC
  refine ⟨c, fun K _ _ => ?_⟩
  obtain ⟨θ, hθ, hH⟩ := hP K
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hW' := hW hR K θ _ hθ hH
  refine ⟨1 + ∑ i ∈ Finset.range (finrank ℚ K),
    ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i, ?_, ?_, hW',
    hA hR K θ _ hθ hH, hS K _ hW'⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (finrank ℚ K),
        ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  · exact hc (finrank ℚ K) _ hD

theorem lamLeDiscr (aevalCoeff_5 : NumberFieldFractionalIdealCondition_3) (hInsertNotMem : NumberFieldFinrankCondition_177) (hCD : NumberFieldSubmoduleCondition_9)
    (hSV : NormedAddCommGroupInnerProduct_8) (hIooIdentity : NumberFieldFiniteDimensional_2) (hFV : NumberFieldSubmoduleCondition_14) (polynomialCondition_12 : NumberFieldSubmoduleCondition_17)
    (hLogLeJ : NumberFieldSubmoduleCondition_16) (hlowerEq : NumberFieldSubmoduleCondition_7) (hbal : NumberFieldBasisCondition_12) (cInProof_3 : NumberFieldSubmoduleCondition_15)
    (hCS : ArithmeticCondition_235) (m : ℕ) : ∀ d : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = d → ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E], finrank K E = m →
      ∀ (N : NumberFieldToFunInfinitePlaceData K E) (M : Submodule (𝓞 K) E), M.FG →
      Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        SubmoduleInfinitePlaceLamNormLeData N M b lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c := by
  obtain ⟨hCardLeR_2, hPowBound_83⟩ := hInsertNotMem
  induction m with
  | zero =>
    intro d
    refine ⟨1, fun K _ _ _ E _ _ _ _ _ hE N M _ _ => ?_⟩
    have hD := discrBound_3 K
    refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
      ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩, le_rfl, ?_, ?_⟩ <;> simpa using hD
  | succ m ih =>
    intro d
    obtain ⟨c', hc'⟩ := ih d
    obtain ⟨c, hc⟩ := hCS d m (hCardLeR_2 d) c'
    refine ⟨c, fun K _ _ hd E _ _ _ _ _ hE N M hFG hspanImpl => ?_⟩
    have hD := discrBound_3 K
    set D : ℝ := ((discr K).natAbs : ℝ) with denInProof_12
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
    obtain ⟨f, hfM, rEqZero, lam, hlam, hfleImpl, hminImpl⟩ := hSV hCD K E N M hFG hspanImpl hnt
    obtain ⟨I, I₁, hHnorm_3, hI₁, hnorm, hint⟩ := hIooIdentity hCD K E M f hFG hfM rEqZero
    obtain ⟨hCInProof_12, hbal_2⟩ := hFV aevalCoeff_5 K E N M f lam I I₁ rEqZero hlam hHnorm_3 hnorm hfleImpl hminImpl
    obtain ⟨N', hq1Impl, hq2Impl⟩ := polynomialCondition_12 K E N f
    have hEImpl : finrank K (E ⧸ Submodule.span K {f}) = m := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
      rw [finrank_span_singleton rEqZero, hE] at h1
      omega
    have hIsMaxOrderIndexSetEqHbest : (submoduleSpanInProof_6 M f).FG := hFG.map _
    have hspan' :
        Submodule.span K (submoduleSpanInProof_6 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
      have hcoe : (submoduleSpanInProof_6 M f : Set (E ⧸ Submodule.span K {f})) =
          (Submodule.span K {f}).mkQ '' (M : Set E) := by
        simp [submoduleSpanInProof_6]
      rw [hcoe, Submodule.span_image, hspanImpl, Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨ι, hι, b', mvPolynomialInProof_1020, I', C', primeCondition_25, hHCIdentity, hIndexIdentity, hCInProof_13⟩ :=
      hc' K hd (E ⧸ Submodule.span K {f}) hEImpl N' (submoduleSpanInProof_6 M f) hIsMaxOrderIndexSetEqHbest hspan'
    obtain ⟨hHint_4, expInProof_154, hHint_6, hint', hHint_7, hHint_5⟩ := primeCondition_25
    obtain ⟨κ, hOneStrictBound_3, hLogFactorial, schemeInProof_21, hProjectiveVarietiesBound, -⟩ := hPowBound_83 K
    rw [hd] at hLogFactorial hProjectiveVarietiesBound
    have hcard : Fintype.card ι = m := by
      rw [← hEImpl, Module.finrank_eq_card_basis b']
    obtain ⟨b, hb0Impl, hHbHlift, hbMImpl, hNormIdentity_11⟩ := hlowerEq K E N M f κ N' b' schemeInProof_21 hfM rEqZero hq2Impl hHint_4
    set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
    have hlowImpl : ∀ a, lam ≤ 8 * Q * C' * mvPolynomialInProof_1020 a := by
      intro a
      have hOneLeSM : b (some a) ∈ M := hbMImpl _
      have hsn : b (some a) ∉ Submodule.span K {f} := by
        intro hmem
        have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [hHbHlift a] at this
        exact b'.ne_zero a this
      choose t ht using fun w => hq2Impl w (b (some a))
      obtain ⟨w, hw⟩ := hLogLeJ K E N M Q f lam hProjectiveVarietiesBound hfM hfleImpl hminImpl (b (some a)) hOneLeSM hsn t
      have ht := ht w
      rw [hHbHlift a] at ht
      have hupImpl := (hHint_7 a w).2
      have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    have hMaxEqLeMaxRight_5 : (0 : ℝ) ≤ C' := by linarith
    have hValueNonneg_22 : (0 : ℝ) ≤ κ := by linarith
    set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
    have hCEqBy_2 : 1 ≤ C'' := by
      have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
      nlinarith
    have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * mvPolynomialInProof_1020 a := by
      intro a w
      have h1 := hNormIdentity_11 a w
      have h2 := (hHint_7 a w).2
      have h3 := hfleImpl w
      have h4 := hlowImpl a
      have hla := expInProof_154 a
      calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
        _ ≤ 2 * (C' * mvPolynomialInProof_1020 a) + κ * lam := by gcongr
        _ ≤ 2 * (C' * mvPolynomialInProof_1020 a) + κ * (8 * Q * C' * mvPolynomialInProof_1020 a) := by gcongr
        _ = C'' * mvPolynomialInProof_1020 a := by rw [hC'']; ring
    set δ : ℝ := 2 ^ d * D with hδ
    have hδ1 : 1 ≤ δ := by
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hd] at hCInProof_12 hbal_2
    subst hb0Impl
    have hSpanGtWithLp := hbal K E N b N' b' mvPolynomialInProof_1020 lam δ C' C'' hq1Impl hHbHlift expInProof_154 hlam hMaxEqLeMaxRight_5 (by linarith)
      hHint_5 hbal_2 hlift
    have hHintIdentity_2 := cInProof_3 K E M b b' I₁ I' hbMImpl hHbHlift (fun a ha => hint a ((hHnorm_3 a).2 ha)) hint'
    rw [hcard] at hSpanGtWithLp
    set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with hCdef
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hByIdentity_133 : δ ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    have hcomapImpl : 1 ≤ C := le_trans hδ1 hByIdentity_133
    have hCEqBy_3 : ∀ a : ι, C' * C'' ≤ C := by
      intro a
      have hm1 : (1 : ℝ) ≤ m := by
        have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
        rw [hcard] at this
        exact_mod_cast this
      have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
        have : 0 ≤ C' * C'' := by positivity
        nlinarith
      have h2 : (m : ℝ) * C' * C'' ≤ C := by
        have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
        nlinarith
      linarith
    have hCInProof_7 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [hCEqBy_3 a]
    have hCIdentity_5 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [hCEqBy_3 a]
    have hN := N.valueNonneg_3
    refine ⟨Option ι, inferInstance, b, fun o => o.elim lam mvPolynomialInProof_1020, I₁ * I', C,
      ⟨hbMImpl, ?_, ?_, ?_, ?_, ?_⟩, hcomapImpl, ?_, ?_⟩
    · rintro (_ | a)
      · exact hlam
      · exact expInProof_154 a
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact hHintIdentity_2
    · rintro (_ | a) w
      · refine ⟨?_, ?_⟩
        · change lam / C ≤ N.toFun w (b none)
          rw [div_le_iff₀ (by linarith)]
          have h1 := hbal_2 w
          have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
            mul_le_mul_of_nonneg_right hByIdentity_133 (hN _ _)
          linarith
        · change N.toFun w (b none) ≤ C * lam
          have h1 := hfleImpl w
          have h2 : lam ≤ C * lam := le_mul_of_one_le_left hlam.le hcomapImpl
          linarith
      · refine ⟨?_, ?_⟩
        · change mvPolynomialInProof_1020 a / C ≤ N.toFun w (b (some a))
          have h1 := (hHint_7 a w).1
          have h2 := hq1Impl w (b (some a))
          rw [hHbHlift a] at h2
          have h3 : mvPolynomialInProof_1020 a / C ≤ mvPolynomialInProof_1020 a / C' :=
            div_le_div_of_nonneg_left (expInProof_154 a).le (by linarith) (hCInProof_7 a)
          linarith
        · change N.toFun w (b (some a)) ≤ C * mvPolynomialInProof_1020 a
          exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (hCIdentity_5 a) (expInProof_154 a).le)
    · rintro (_ | a) w s
      · exact (hSpanGtWithLp w s).1
      · change w (b.repr s (some a)) ≤ C * N.toFun w s / mvPolynomialInProof_1020 a
        have h1 := (hSpanGtWithLp w s).2 a
        have h2 : C' * N.toFun w s / mvPolynomialInProof_1020 a ≤ C * N.toFun w s / mvPolynomialInProof_1020 a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hCInProof_7 a) (hN w s)) (expInProof_154 a).le
        linarith
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' hOneStrictBound_3 hLogFactorial hHCIdentity
        hCInProof_13).2
      have hCastNonnegIdentity_11 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
      have hCastNonnegIdentity_14 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul hCInProof_12 hIndexIdentity hCastNonnegIdentity_14 (by positivity)) h
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' hOneStrictBound_3 hLogFactorial hHCIdentity
        hCInProof_13).1
      exact h

theorem hlowerEqHspan (aevalCoeff_5 : NumberFieldFractionalIdealCondition_3) (hInsertNotMem : NumberFieldFinrankCondition_177) (hCD : NumberFieldSubmoduleCondition_9)
    (hSV : NormedAddCommGroupInnerProduct_8) (hIooIdentity : NumberFieldFiniteDimensional_2) (hFV : NumberFieldSubmoduleCondition_14) (polynomialCondition_12 : NumberFieldSubmoduleCondition_17)
    (hLogLeJ : NumberFieldSubmoduleCondition_16) (hlowerEq : NumberFieldSubmoduleCondition_7) (hbal : NumberFieldBasisCondition_12) (cInProof_3 : NumberFieldSubmoduleCondition_15)
    (hCS : ArithmeticCondition_235) : NormedAddCommGroupInnerProduct_5 := by
  have hclImpl := lamLeDiscr aevalCoeff_5 hInsertNotMem hCD hSV hIooIdentity hFV polynomialCondition_12 hLogLeJ hlowerEq hbal cInProof_3 hCS
  choose c hc using hclImpl
  refine ⟨fun m d => c m d ^ 2 + 2 * c m d, fun K _ _ E _ _ _ _ _ N M hFG hspanImpl => ?_⟩
  have hD := discrBound_3 K
  obtain ⟨ι, hι, b, lam, N₀, C, hred, hcomapImpl, hN₀, hC⟩ :=
    hc (finrank K E) (finrank ℚ K) K rfl E rfl N M hFG hspanImpl
  obtain ⟨hbMImpl, hlam, hOneLeRpowIdentity, hint, hbdImpl, hSpanGtWithLp⟩ := hred
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := c (finrank K E) (finrank ℚ K)
  have hbig : (c₀ : ℝ) * ((discr K).natAbs : ℝ) ^ c₀ ≤
      ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
    have h1 : (c₀ : ℝ) ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by
      have : c₀ ≤ c₀ ^ 2 + 2 * c₀ := by nlinarith
      exact_mod_cast this
    have h2 : ((discr K).natAbs : ℝ) ^ c₀ ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
      pow_le_pow_right₀ hD (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine ⟨b.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, fun a => ?_,
    by omega, fun s hs a => ?_, fun a w => ?_, fun a w s => ?_, le_trans hN₀ hbig, ?_⟩
  · rw [Basis.reindex_apply]; exact hbMImpl _
  · exact mul_pos (by linarith) (hlam _)
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (hbdImpl _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := hSpanGtWithLp (e.symm a) w s
    have hl := hlam (e.symm a)
    rw [le_div_iff₀ hl] at h
    have hC0Impl : (0 : ℝ) ≤ C := by linarith
    calc w (b.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (b.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h hC0Impl
      _ = C ^ 2 * N.toFun w s := by ring
  · have hC0Impl : (0 : ℝ) ≤ C := by linarith
    have h1 : C ^ 2 ≤ ((c₀ : ℝ) *     ((discr K).natAbs : ℝ) ^ c₀) ^ 2 := pow_le_pow_left₀ hC0Impl hC 2
    have h2 : ((c₀ : ℝ) * ((discr     K).natAbs : ℝ) ^ c₀) ^ 2 ≤
        ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ)   * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : ((c₀ : ℝ)) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : ((discr K).natAbs     : ℝ) ^ (c₀ * 2) ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
        pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact le_trans h1 h2

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
