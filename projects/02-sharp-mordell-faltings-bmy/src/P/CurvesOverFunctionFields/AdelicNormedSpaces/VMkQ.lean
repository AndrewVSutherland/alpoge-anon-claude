import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.BotLeftApplyMemMapTheory

open Module
open scoped NNReal

section Linear

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']

theorem finrankIdentity_29 (h : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map h) + finrank Ω (W ⊓ LinearMap.ker h : Submodule Ω V) = finrank Ω W := by
  have h1 := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : (LinearMap.ker h).comap W.subtype = (W ⊓ LinearMap.ker h).comap W.subtype := by
    ext x
    simp
  rw [h2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h1
  exact h1

theorem valuePos_143 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : PeriodPairMatrixPrimData b ν W) {v : V}
    (hvImpl : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 v (by rw [hs]; exact hvImpl)
  rw [he, pos_iff_ne_zero]
  intro hz
  apply h0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)).trans hz.le
  rw [(Valuation.zero_iff b).mp (le_antisymm hi (by positivity)), zero_smul]

theorem valuationBound_37 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) {v : V} (hvImpl : v ∈ W) :
    adjoinRootMaximalIdeal ν f W (f v) ≤ ν v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, hvImpl, rfl, rfl⟩

theorem mulIdentity_787 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') {W Y : Submodule Ω V} (hY : Y ≤ W)
    {X : Submodule Ω V'} (hYX : ∀ v ∈ W, f v ∈ X → v ∈ Y) {y : V'} (hy : y ∈ X) :
    adjoinRootMaximalIdeal ν f W y = adjoinRootMaximalIdeal ν f Y y := by
  unfold adjoinRootMaximalIdeal
  congr 1
  ext s
  constructor
  · rintro ⟨v, hvImpl, hfv, rfl⟩
    exact ⟨v, hYX v hvImpl (hfv ▸ hy), hfv, rfl⟩
  · rintro ⟨v, hvImpl, hfv, rfl⟩
    exact ⟨v, hY hvImpl, hfv, rfl⟩

end Linear

theorem mulLeX_2 {c F X : ℝ} (hF : 0 ≤ F) (h : ∀ ε : ℝ, 0 < ε → -((c + ε) * F) ≤ X) :
    -(c * F) ≤ X := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < -(c * F) - X := by linarith
  have h1 := h ((-(c * F) - X) / (F + 1)) (by positivity)
  have h2 : (-(c * F) - X) / (F + 1) * F < -(c * F) - X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section NumberFieldFinrankCondition_13

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem finiteDimensionalInProof_37 {V : Type} [AddCommGroup V] [Module Ω V] {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0}
    {W : Submodule Ω V} (h : SubmoduleSpanCondition_2 ν W) : FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem submoduleEqZero_2 (hM : ArithmeticCondition_247) (hb : ElimInrCondition L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) : integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 := by
  have h := ((hM L Ω t hb).product 1 one_ne_zero).2
  have h1 : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 1)) = fun _ => (0 : ℝ) := by
    funext b
    simp [logLeNatAbs]
  have h2 : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω V)))) = fun _ => 0 := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by
      rw [finrank_bot]
      infer_instance
    simp [integralIdentity, logLeNatAbs]
  unfold integralIdentity_2
  rw [h2]
  rw [h1] at h
  exact h

theorem mkQEqIntegralIdentity (hQ : VSubmoduleCondition_3) (hb : ElimInrCondition L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) {U S : Submodule Ω V} (hU : SubmoduleSpanCondition_2 ν U) (hS : S ≤ U) :
    SubmoduleSpanCondition_2 (fun b => adjoinRootMaximalIdeal (ν b) S.mkQ U) (U.map S.mkQ) ∧
      integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) S.mkQ U) (U.map S.mkQ) = integralIdentity_2 ν U - integralIdentity_2 ν S ∧
      (finrank Ω (U.map S.mkQ) : ℝ) = finrank Ω U - finrank Ω S := by
  have hq := hQ L Ω t hb V (V ⧸ S) V ν S.mkQ U hU
  have hk : U ⊓ LinearMap.ker S.mkQ = S := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.mpr hS
  have := finiteDimensionalInProof_37 hU
  have hr := finrankIdentity_29 S.mkQ U
  rw [hk] at hq hr
  refine ⟨hq.1, hq.2, ?_⟩
  rw [← hr]
  push_cast
  ring

theorem mkQGt (hQ : VSubmoduleCondition_3) (hD : VSubmoduleCondition) (hb : ElimInrCondition L t) {V : Type} [AddCommGroup V]
    [Module Ω V] (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) {W S : Submodule Ω V} {a : ℝ} (hW : SubmoduleSpanCondition_2 ν W)
    (hS : S ≤ W) (hn : FinrankIntegralIdentityCondition ν W a) : FinrankIntegralIdentityCondition (fun b => adjoinRootMaximalIdeal (ν b) S.mkQ W) (W.map S.mkQ) a := by
  unfold FinrankIntegralIdentityCondition
  intro X hX
  have hYW : W ⊓ X.comap S.mkQ ≤ W := inf_le_left
  have hSYImpl : S ≤ W ⊓ X.comap S.mkQ := by
    refine le_inf hS fun x hx => ?_
    show S.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact X.zero_mem
  have hYX : (W ⊓ X.comap S.mkQ).map S.mkQ = X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact inf_le_right
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hX hx
      exact Submodule.mem_map_of_mem ⟨hw, hx⟩
  have hY : SubmoduleSpanCondition_2 ν (W ⊓ X.comap S.mkQ) := hD L Ω t hb V V V ν W _ hW hYW
  obtain ⟨-, h1, d1⟩ := mkQEqIntegralIdentity hQ hb ν hW hS
  obtain ⟨-, h2, d2⟩ := mkQEqIntegralIdentity hQ hb ν hY hSYImpl
  have hc : integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) S.mkQ W) X =
      integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) S.mkQ (W ⊓ X.comap S.mkQ)) X :=
    integralIdentityIdentity_11 fun b y hy => mulIdentity_787 (ν b) S.mkQ hYW (fun v hvImpl hfv => ⟨hvImpl, hfv⟩) hy
  rw [hYX] at h2 d2
  rw [hc, h1, h2, d1, d2]
  have := hn _ hYW
  linarith

theorem submoduleLeIntegralIdentity (hN : ValuationCondition_14) (hM : ArithmeticCondition_247) (hD : VSubmoduleCondition) (hL : VSubmoduleCondition_2) (hQ : VSubmoduleCondition_3)
    (hzInProof_2 : VSubmoduleCondition_7) (hS : VSubmoduleCondition_5) (hb : ElimInrCondition L t) {V' : Type} [AddCommGroup V'] [Module Ω V']
    (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (W' : Submodule Ω V') (a a' ε : ℝ) (hε : 0 < ε)
    (hW' : SubmoduleSpanCondition_2 ν' W') (hn' : FinrankIntegralIdentityCondition ν' W' a') :
    ∀ (n : ℕ) (V V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V''] [Module Ω V'']
      (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (hZeroGe_7 : FieldPointAbsoluteValueStrictData L t → V'' → ℝ≥0) (g : V →ₗ[Ω] V' →ₗ[Ω] V'')
      (W : Submodule Ω V), finrank Ω W = n → SubmoduleSpanCondition_2 ν W → FinrankIntegralIdentityCondition ν W a →
      SubmoduleSpanCondition_2 hZeroGe_7 (Submodule.map₂ g W W') →
      (∀ b, ∀ v ∈ W, ∀ v' ∈ W', hZeroGe_7 b (g v v') ≤ ν b v * ν' b v') →
      -((a + a' + ε) * finrank Ω (Submodule.map₂ g W W')) ≤ integralIdentity_2 hZeroGe_7 (Submodule.map₂ g W W') := by
  have := finiteDimensionalInProof_37 hW'
  intro n
  induction n with
  | zero =>
    intro V V'' _ _ _ _ ν hZeroGe_7 g W hr hW hn hU hg
    have := finiteDimensionalInProof_37 hW
    have : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst this
    rw [Submodule.map₂_bot_left, submoduleEqZero_2 hM hb, finrank_bot]
    simp
  | succ n ih =>
    intro V V'' _ _ _ _ ν hZeroGe_7 g W hr hW hn hU hg
    have := finiteDimensionalInProof_37 hW
    have hPolynomialGtAlgebraMap : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hr
      exact Nat.succ_ne_zero n hr.symm
    obtain ⟨v, hvW, hv0Impl, hValuationPolynomial⟩ := hS L Ω t hb V V V ν W ε hW hPolynomialGtAlgebraMap hε
    have equationInProof : -a ≤ integralIdentity_2 ν W / finrank Ω W := by
      have h0 := hn ⊥ bot_le
      rw [submoduleEqZero_2 hM hb, finrank_bot] at h0
      have hpos : (0 : ℝ) < finrank Ω W := by
        rw [hr]
        positivity
      rw [le_div_iff₀ hpos]
      push_cast at h0
      linarith
    have hDistIdentity_16 : -a - ε ≤ arithmeticInProof_9 ν v := by linarith
    have hSubmoduleEqBy_30 : W'.map (g v) ≤ Submodule.map₂ g W W' := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact Submodule.apply_mem_map₂ g hvW hx
    have hA₁ : SubmoduleSpanCondition_2 hZeroGe_7 (W'.map (g v)) := hD L Ω t hb V'' V'' V'' hZeroGe_7 _ _ hU hSubmoduleEqBy_30
    have hLogBound_36 := hL L Ω t hb V V V ν W v hW hvW hv0Impl
    have hmapImpl := hzInProof_2 L Ω t hb V' V'' V' ν' hZeroGe_7 (g v) W' (fun b => ν b v) hW' hA₁
      (fun b => valuePos_143 (hW.1 b) hvW hv0Impl) hLogBound_36.1 (fun b v' hv' => hg b v hvW v' hv')
    have hr₁ := finrankIdentity_29 (g v) W'
    have hn₁ := hn' (W' ⊓ LinearMap.ker (g v)) inf_le_left
    have hNatDegreeIdentity_5 : -((a + a' + ε) * finrank Ω (W'.map (g v))) ≤ integralIdentity_2 hZeroGe_7 (W'.map (g v)) := by
      have e1 : (finrank Ω W' : ℝ) - finrank Ω (W' ⊓ LinearMap.ker (g v) : Submodule Ω V') =
          finrank Ω (W'.map (g v)) := by
        rw [← hr₁]
        push_cast
        ring
      rw [e1] at hn₁
      have hvv : arithmeticInProof_9 ν v = eNNRealLeBall fun b => logLeNatAbs (ν b v) := rfl
      rw [← hvv] at hmapImpl
      have hf : (0 : ℝ) ≤ finrank Ω (W'.map (g v)) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨P, hP⟩ := W'.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W')
    have hPW : ∀ v' ∈ W', (P v' : V') = v' := by
      intro v' hv'
      have h1 := LinearMap.congr_fun hP ⟨v', hv'⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
      rw [h1]
    obtain ⟨g', hg'⟩ : ∃ g' : (V ⧸ (Ω ∙ v)) →ₗ[Ω] V' →ₗ[Ω] (V'' ⧸ W'.map (g v)),
        ∀ w v', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w (P v')) := by
      refine ⟨(Ω ∙ v).liftQ ((g.compl₂ (W'.subtype ∘ₗ P)).compr₂ (W'.map (g v)).mkQ) ?_,
        fun w v' => rfl⟩
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun v' => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (P v').2
    have hMkQIdentity : ∀ w, ∀ v' ∈ W', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w v') := by
      intro w v' hv'
      rw [hg', hPW v' hv']
    have hSubmoduleIdentity_150 : Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W' =
        (Submodule.map₂ g W W').map (W'.map (g v)).mkQ := by
      apply le_antisymm
      · rw [Submodule.map₂_le]
        intro x hx v' hv'
        obtain ⟨w, hw, rfl⟩ := hx
        rw [hMkQIdentity w v' hv']
        exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ g hw hv')
      · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
        intro w hw v' hv'
        show (W'.map (g v)).mkQ (g w v') ∈ Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W'
        rw [← hMkQIdentity w v' hv']
        exact Submodule.apply_mem_map₂ g' (Submodule.mem_map_of_mem hw) hv'
    have hSLeMul : Ω ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr hvW
    obtain ⟨hFderiv_8, -, fderivInProof_2⟩ := mkQEqIntegralIdentity hQ hb ν hW hSLeMul
    obtain ⟨hAU, hVInProof_71, logDetGt⟩ := mkQEqIntegralIdentity hQ hb hZeroGe_7 hU hSubmoduleEqBy_30
    have hFinrankIdentity_67 : finrank Ω (W.map (Ω ∙ v).mkQ) = n := by
      have h1 : (finrank Ω (W.map (Ω ∙ v).mkQ) : ℝ) = n := by
        rw [fderivInProof_2, hr, finrank_span_singleton hv0Impl]
        push_cast
        ring
      exact_mod_cast h1
    have hMkQGtIdentity := mkQGt hQ hD hb ν hW hSLeMul hn
    have hbound : ∀ b, ∀ x ∈ W.map (Ω ∙ v).mkQ, ∀ v' ∈ W',
        adjoinRootMaximalIdeal (hZeroGe_7 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W') (g' x v') ≤
          adjoinRootMaximalIdeal (ν b) (Ω ∙ v).mkQ W x * ν' b v' := by
      intro b x hx v' hv'
      obtain ⟨w, hw, hfw, hWiEqLeFloor⟩ :=
        ((hN Ω V (V ⧸ (Ω ∙ v)) b.1).realInProof_16 (ν b) (Ω ∙ v).mkQ W (hW.1 b)).2 x hx
      rw [← hWiEqLeFloor, ← hfw, hMkQIdentity w v' hv']
      exact (valuationBound_37 _ _ _ (Submodule.apply_mem_map₂ g hw hv')).trans (hg b w hw v' hv')
    rw [← hSubmoduleIdentity_150] at hAU hVInProof_71 logDetGt
    have hihImpl := ih (V ⧸ (Ω ∙ v)) (V'' ⧸ W'.map (g v)) (fun b => adjoinRootMaximalIdeal (ν b) (Ω ∙ v).mkQ W)
      (fun b => adjoinRootMaximalIdeal (hZeroGe_7 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W')) g'
      (W.map (Ω ∙ v).mkQ) hFinrankIdentity_67 hFderiv_8 hMkQGtIdentity hAU hbound
    rw [hVInProof_71, logDetGt] at hihImpl
    linarith

end NumberFieldFinrankCondition_13

end Arithmetic.FunctionFieldCurves.BotLeftApplyMemMapTheory

namespace Arithmetic.FunctionFieldCurves

open Module BotLeftApplyMemMapTheory

theorem vHW : ValuationConditionVSubmodule_5 := by
  intro hN hM hD _ hL hQ hzInProof_2 _ hS L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' hZeroGe_7 f W W' a a' hW hW'
    hU hf hn hn'
  unfold FinrankIntegralIdentityCondition
  intro U' hU'
  obtain ⟨hALeAdd, hDLtQ, hrq⟩ := mkQEqIntegralIdentity hQ hb hZeroGe_7 hU hU'
  rw [Submodule.map_map₂] at hALeAdd hDLtQ hrq
  rw [← hrq, ← hDLtQ]
  refine mulLeX_2 (Nat.cast_nonneg _) fun ε hε => ?_
  refine submoduleLeIntegralIdentity hN hM hD hL hQ hzInProof_2 hS hb ν' W' a a' ε hε hW' hn' _ V (V'' ⧸ U') ν _
    (f.compr₂ U'.mkQ) W rfl hW hn hALeAdd fun b v hvImpl v' hv' => ?_
  rw [LinearMap.compr₂_apply]
  exact (valuationBound_37 _ _ _ (Submodule.apply_mem_map₂ f hvImpl hv')).trans (hf b v hvImpl v' hv')

end Arithmetic.FunctionFieldCurves
