import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical Matrix

namespace SubmoduleConditionMatrixCondition

section Transport

variable {L Ω V₁ V₂ : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]

theorem submoduleIdentity_45 {E : V₁ →ₗ[Ω] V₂} (hE : Function.Injective E) {U : Submodule Ω V₁} {r : ℕ}
    {f : Fin r → V₂} (hf : Submodule.span Ω (Set.range f) = U.map E) :
    ∃ g : Fin r → V₁, Submodule.span Ω (Set.range g) = U ∧ ∀ i, E (g i) = f i := by
  have hmem : ∀ i, ∃ u ∈ U, E u = f i := fun i =>
    (Submodule.mem_map).1 (hf ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g _ hg using hmem
  refine ⟨g, Submodule.map_injective_of_injective hE ?_, hg⟩
  rw [Submodule.map_span, ← Set.range_comp, show (E ∘ g) = f from funext hg, hf]

theorem mapSumMapSmul {b : Valuation Ω ℝ≥0} {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hν : ∀ v, ν₁ v = ν₂ (E v)) {r : ℕ} {g : Fin r → V₁} {f : Fin r → V₂} (hg : ∀ i, E (g i) = f i)
    (h : UnivSupCondition b ν₂ f) : UnivSupCondition b ν₁ g := by
  intro a
  rw [hν, map_sum]
  simp only [map_smul, hg]
  exact h a

theorem submoduleIdentity_253 {ν₁ : FieldPointAbsoluteValueStrictData L t → V₁ → ℝ≥0} {ν₂ : FieldPointAbsoluteValueStrictData L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    (h : SubmoduleSpanCondition_2 ν₂ (U.map E)) : SubmoduleSpanCondition_2 ν₁ U := by
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, f, hs, hon⟩ := h.1 b
    obtain ⟨g, hgs, hg⟩ := submoduleIdentity_45 hE hs
    exact ⟨r, g, hgs, mapSumMapSmul (hν b) hg hon⟩
  · obtain ⟨N, r, f, hs, logHeightLeNum, a, ha, halImpl⟩ := h.2
    obtain ⟨g, hgs, hg⟩ := submoduleIdentity_45 hE hs
    refine ⟨N, r, g, hgs, ?_, a, ha, fun b hb => mapSumMapSmul (hν b) hg (halImpl b hb)⟩
    intro γ b b' hm c
    rw [hν, hν, map_sum, map_sum]
    simp only [map_smul, hg]
    exact logHeightLeNum γ b b' hm c

theorem integralIdentityIdentity_43 {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂} (hν : ∀ v, ν₁ v = ν₂ (E v))
    {r : ℕ} (g : Fin r → V₁) : integralIdentity Ω ν₁ g = integralIdentity Ω ν₂ (E ∘ g) := by
  unfold integralIdentity
  congr 1
  funext m
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν, map_sum]
  simp only [map_smul, Function.comp_apply]

theorem submoduleSpanEq (d₁ : TopologicalSpaceLogCondition L t V₁ V₁ V₁) (d₂ : TopologicalSpaceLogCondition L t V₂ V₂ V₂)
    {ν₁ : FieldPointAbsoluteValueStrictData L t → V₁ → ℝ≥0} {ν₂ : FieldPointAbsoluteValueStrictData L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    [FiniteDimensional Ω U] (h₁ : SubmoduleSpanCondition_2 ν₁ U) (h₂ : SubmoduleSpanCondition_2 ν₂ (U.map E)) : integralIdentity_2 ν₁ U = integralIdentity_2 ν₂ (U.map E) := by
  obtain ⟨hli, hspImpl⟩ := linearIndependentEqW U
  have hSubmoduleIdentity_33 : Submodule.span Ω (Set.range (E ∘ algebraMapIdentity U)) = U.map E := by
    rw [Set.range_comp, ← Submodule.map_span, hspImpl]
  have hLinearIndependentEqInlInjective : LinearIndependent Ω (E ∘ algebraMapIdentity U) := hli.map' E (LinearMap.ker_eq_bot.2 hE)
  have a₁ := (d₁.basis ν₁ _ (algebraMapIdentity U) (by rw [hspImpl]; exact h₁) hli).2.1
  have a₂ := (d₂.basis ν₂ _ (E ∘ algebraMapIdentity U) (by rw [hSubmoduleIdentity_33]; exact h₂) hLinearIndependentEqInlInjective).2.1
  rw [hspImpl] at a₁
  rw [hSubmoduleIdentity_33] at a₂
  rw [a₁, a₂]
  congr 1
  funext b
  rw [integralIdentityIdentity_43 (hν b)]

end Transport

section ArithmeticRelativeFormCarrier

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {m : ℕ}

variable (Ω) in
def gramEqDet (e : Fin m → V) : (Fin m → Ω) →ₗ[Ω] V where
  toFun w := ∑ i, w i • e i
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem lamIdentity_33 (e : Fin m → V) (w : Fin m → Ω) : gramEqDet Ω e w = ∑ i, w i • e i := rfl

theorem injectiveInProof_82 {e : Fin m → V} (he : LinearIndependent Ω e) : Function.Injective (gramEqDet Ω e) := by
  intro w w' h
  have h0 := Fintype.linearIndependent_iff.1 he (w - w') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  funext i
  exact sub_eq_zero.1 (h0 i)

theorem algebraMapIdentity_56 (e : Fin m → V) : (⊤ : Submodule Ω (Fin m → Ω)).map (gramEqDet Ω e) = .span Ω (Set.range e) := by
  ext x
  simp [Submodule.mem_span_range_iff_exists_fun, lamIdentity_33]

theorem padicNormLeOne_2 (i : Fin m) : (1 : Matrix (Fin m) (Fin m) Ω) i = Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem matrixIdentity_583 (e : Fin m → V) (i : Fin m) : gramEqDet Ω e ((1 : Matrix (Fin m) (Fin m) Ω) i) = e i := by
  rw [padicNormLeOne_2, lamIdentity_33, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem submoduleEqSpan_3 (e : Fin m → V) (S : Set (Fin m)) :
    (Submodule.span Ω ((1 : Matrix (Fin m) (Fin m) Ω) '' S)).map (gramEqDet Ω e) = .span Ω (e '' S) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (matrixIdentity_583 e j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, matrixIdentity_583 e j⟩

end ArithmeticRelativeFormCarrier


section Line

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem submoduleEqZero_2 (aevalEqZero : BothOffVData L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) :
    integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 := by
  have hvImpl : (fun b => logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω V)))) = (0 : FieldPointAbsoluteValueStrictData L t → ℝ) := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [integralIdentity, logLeNatAbs]
  unfold integralIdentity_2
  rw [hvImpl]
  exact aevalEqZero.vInProof.aevalIff

variable (L t) in
def lineInProof (b : FieldPointAbsoluteValueStrictData L t) (w : Fin 1 → Ω) : ℝ≥0 := b.1 (w 0)

theorem univUniqueGt (b : FieldPointAbsoluteValueStrictData L t) : UnivSupCondition b.1 (lineInProof L t b) (fun _ : Fin 1 => (1 : Fin 1 → Ω)) := by
  intro a
  simp [lineInProof, Finset.univ_unique]

theorem topIdentity_89 : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Fin 1 → Ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  have hw : w = w 0 • (1 : Fin 1 → Ω) := by
    funext i
    fin_cases i
    simp
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem submoduleInProof_531 : SubmoduleSpanCondition_2 (lineInProof L t) (⊤ : Submodule Ω (Fin 1 → Ω)) := by
  refine ⟨fun b => ⟨1, _, topIdentity_89, univUniqueGt b⟩, GenElimCondition.numberFieldEqOne, 1, _, topIdentity_89, ?_, 1, one_ne_zero,
    fun b _ => univUniqueGt b⟩
  intro γ b b' hm a
  simp only [lineInProof, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact hm _

theorem valueEqZero_1407 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) : integralIdentity_2 (lineInProof L t) (⊤ : Submodule Ω (Fin 1 → Ω)) = 0 := by
  have d := k.spanRange_3.degree L Ω t hB (Fin 1 → Ω) (Fin 1 → Ω) (Fin 1 → Ω)
  have h := (d.line (lineInProof L t) ⊤ 1 submoduleInProof_531 Submodule.mem_top one_ne_zero).2
  have hs : (Ω ∙ (1 : Fin 1 → Ω)) = ⊤ := by
    rw [← topIdentity_89, Set.range_const]
  rw [hs] at h
  rw [h]
  unfold arithmeticInProof_9
  simp only [lineInProof, Pi.one_apply, map_one, valueEqZero_15]
  exact (k.spanRange_3.mean L Ω t hB).vInProof.aevalIff

theorem polynomialIdentity_172 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (i : Fin 1) :
    polynomialIdentity_2 (Ω := Ω) (lineInProof L t) (1 : Matrix (Fin 1) (Fin 1) Ω) i = 0 := by
  have h1 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j ≤ i}) = ⊤ := by
    rw [eq_top_iff, ← topIdentity_89]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨0, show (0 : Fin 1) ≤ i from (Subsingleton.elim _ _).le, ?_⟩
    funext x
    rw [Subsingleton.elim x 0]
    exact Matrix.one_apply_eq (0 : Fin 1)
  have h2 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j < i}) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨j, hj, -⟩
    exact absurd (show j < i from hj) (by simp [Subsingleton.elim j i])
  unfold polynomialIdentity_2
  rw [h1, h2, valueEqZero_1407 k hB, submoduleEqZero_2 (k.spanRange_3.mean L Ω t hB)]
  ring

end Line

end SubmoduleConditionMatrixCondition

open SubmoduleConditionMatrixCondition in
theorem meanInrGt : ArithmeticConditionCondition_39 := by
  intro k hSub lineInProof_4 groundCondition_33 L Ω _ _ _ t hB r ν hν s Ξ κ ε hκ differentiableOnEqExp hε
  have aevalEqZero : BothOffVData L t := k.spanRange_3.mean L Ω t hB
  have inrGt := k.spanRange_3.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  have zMod_16 := k.spanRange_3.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hμ := (inrGt.parEqShift ν Ξ.mulVecLin ⊤ hν).1
  have hk := hSub L Ω t hB r ν hν s Ξ
  have hk0Impl : 0 ≤ eNNRealLeBall (logInProof ν Ξ) := by
    have h := hk ⊥ bot_le
    rwa [submoduleEqZero_2 aevalEqZero] at h
  have hle : ∀ b v, adjoinRootMaximalIdeal (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) ≤ ν b v := fun b v =>
    csInf_le (OrderBot.bddBelow _) ⟨v, Submodule.mem_top, Matrix.mulVecLin_apply Ξ v, rfl⟩
  have hfac : ∀ a a', Ξ *ᵥ a = Ξ *ᵥ a' → κ ⬝ᵥ a = κ ⬝ᵥ a' := fun a a' h =>
    sub_eq_zero.1 (by rw [← dotProduct_sub]; exact hκ _ (by rw [Matrix.mulVec_sub, h, sub_self]))
  obtain ⟨n', e, hli, hspImpl, hsum⟩ := lineInProof_4 L Ω t hB (Fin s → Ω) (fun b => adjoinRootMaximalIdeal (ν b) Ξ.mulVecLin ⊤)
    ((⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin) (eNNRealLeBall (logInProof ν Ξ)) (ε / 2) hμ hk (half_pos hε)
  rcases n' with _ | n
  ·
    have hz : ∀ v, Ξ *ᵥ v = 0 := fun v => by
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := ⟨v, trivial, rfl⟩
      rw [← hspImpl, Set.range_eq_empty, Submodule.span_empty] at h
      exact (Submodule.mem_bot Ω).1 h
    have hValueNonneg_22 : κ = 0 := funext fun i => by
      have h := hκ (Pi.single i 1) (hz _)
      rwa [dotProduct_single, mul_one] at h
    refine ⟨0, 0, 0, lineInProof L t, submoduleInProof_531, fun b v => ?_, by rw [hValueNonneg_22, Matrix.vecMul_zero],
      ⟨{0}, fun b => ⟨0, by simp, fun v _ => by simp⟩⟩, fun i => (polynomialIdentity_172 k hB i).ge, ?_⟩
    · rw [Matrix.zero_mulVec]
      simp [lineInProof]
    · rw [valueEqZero_1407 k hB]
      linarith
  ·
    have hEi := injectiveInProof_82 hli
    have hrange : (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (gramEqDet Ω e) =
        (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
      rw [algebraMapIdentity_56, hspImpl]
    obtain ⟨hZeroGe_7, hLine_5⟩ : ∃ hZeroGe_7 : FieldPointAbsoluteValueStrictData L t → (Fin (n + 1) → Ω) → ℝ≥0,
        ∀ b w, hZeroGe_7 b w = adjoinRootMaximalIdeal (ν b) Ξ.mulVecLin ⊤ (gramEqDet Ω e w) := ⟨_, fun _ _ => rfl⟩
    have hA : SubmoduleSpanCondition_2 hZeroGe_7 ⊤ := submoduleIdentity_253 hEi hLine_5 (by rw [hrange]; exact hμ)
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (gramEqDet Ω e) (LinearMap.ker_eq_bot.2 hEi)
    obtain ⟨π, hπ⟩ : ∃ π : Matrix (Fin (n + 1)) (Fin r) Ω, ∀ v, gramEqDet Ω e (π *ᵥ v) = Ξ *ᵥ v := by
      refine ⟨LinearMap.toMatrix' (P ∘ₗ Ξ.mulVecLin), fun v => ?_⟩
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (gramEqDet Ω e) := by
        rw [hrange]
        exact ⟨v, trivial, rfl⟩
      obtain ⟨w, -, hw⟩ := h
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hw,
        ← LinearMap.comp_apply P (gramEqDet Ω e), hP, LinearMap.id_apply]
    have hpre : ∀ j, ∃ u, Ξ *ᵥ u = e j := fun j => by
      have h : e j ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := hspImpl ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨u, -, hu⟩ := h
      exact ⟨u, hu⟩
    choose u hu using hpre
    obtain ⟨realInProof_77, hLine_8⟩ : ∃ realInProof_77 : Fin (n + 1) → Ω, ∀ j, realInProof_77 j = κ ⬝ᵥ u j := ⟨_, fun _ => rfl⟩
    have hAddEqSumUnivFour : ∀ w, Ξ *ᵥ (∑ j, w j • u j) = gramEqDet Ω e w := fun w => by
      rw [← Matrix.mulVecLin_apply, map_sum, lamIdentity_33]
      simp only [map_smul, Matrix.mulVecLin_apply, hu]
    have hElim : ∀ w, κ ⬝ᵥ (∑ j, w j • u j) = realInProof_77 ⬝ᵥ w := fun w => by
      simp only [dotProduct, hLine_8, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hkeyImpl : ∀ w a, gramEqDet Ω e w = Ξ *ᵥ a → realInProof_77 ⬝ᵥ w = κ ⬝ᵥ a := fun w a h => by
      rw [← hElim]
      exact hfac _ _ (by rw [hAddEqSumUnivFour, h])
    have hLogBound_82 : AlgebraMapCondition_13 hZeroGe_7 realInProof_77 := by
      obtain ⟨Z, hZImpl⟩ := differentiableOnEqExp
      refine ⟨Z, fun b => ?_⟩
      obtain ⟨c, hc, hcvImpl⟩ := hZImpl b
      refine ⟨c, hc, fun w hw => ?_⟩
      have hmem : gramEqDet Ω e w ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
        rw [← hrange]
        exact ⟨w, trivial, rfl⟩
      obtain ⟨a, -, ha, hna⟩ :=
        ((k.spanRange_3.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).realInProof_16 (ν b) Ξ.mulVecLin ⊤ (hν.1 b)).2 _ hmem
      rw [hkeyImpl w a (by rw [← ha, Matrix.mulVecLin_apply])]
      exact hcvImpl a (by rw [hna, ← hLine_5]; exact hw)
    have sumSubDistribSubEqAddNegGt := k.spanRange_3.degree L Ω t hB (Fin (n + 1) → Ω) (Fin (n + 1) → Ω) (Fin (n + 1) → Ω)
    have hstepImpl : ∀ i, polynomialIdentity_2 (Ω := Ω) hZeroGe_7 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i =
        polynomialIdentity_2 (Ω := Ω) (fun b => adjoinRootMaximalIdeal (ν b) Ξ.mulVecLin ⊤) e i := fun i => by
      have hS : ∀ S : Set (Fin (n + 1)),
          integralIdentity_2 hZeroGe_7 (Submodule.span Ω ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) '' S)) =
            integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) Ξ.mulVecLin ⊤) (Submodule.span Ω (e '' S)) := fun S => by
        rw [← submoduleEqSpan_3 (Ω := Ω) e S]
        exact submoduleSpanEq sumSubDistribSubEqAddNegGt zMod_16 hEi hLine_5 (sumSubDistribSubEqAddNegGt.sub _ _ _ hA le_top)
          (zMod_16.sub _ _ _ hμ (by rw [← hrange]; exact Submodule.map_mono le_top))
      unfold polynomialIdentity_2
      rw [hS, hS]
    obtain ⟨ν', hν', hle', hFinrankIdentity_3, hst', hHdet⟩ := groundCondition_33 L Ω t hB (n + 1) hZeroGe_7 hA realInProof_77 (ε / 2) hLogBound_82 (half_pos hε)
    refine ⟨n, π, realInProof_77, ν', hν', fun b v => ?_, ?_, hFinrankIdentity_3, hst', ?_⟩
    · calc ν' b (π *ᵥ v) ≤ hZeroGe_7 b (π *ᵥ v) := hle' b _
        _ = adjoinRootMaximalIdeal (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) := by rw [hLine_5, hπ]
        _ ≤ ν b v := hle b v
    · funext i
      have h := hkeyImpl (π *ᵥ Pi.single i 1) (Pi.single i 1) (hπ _)
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    · simp only [hstepImpl] at hHdet
      linarith

end Arithmetic.Parshin.CanonicalClassInequality
