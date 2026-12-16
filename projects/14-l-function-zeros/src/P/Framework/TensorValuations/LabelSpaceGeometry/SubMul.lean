module

public import Q.WittVectorsAndTensors.TensorValuationMetrics.CommProdSum

@[expose] public section

open Finset MulUnusedSectionVarsTheory valuationSubringInProof

namespace ArithmeticProofFramework.SpaceAnalyticAtCondition

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

structure PosMatrixSubData (φ : DerivationConstLinOrdCases K V → ℝ) (𝒲 : Set (DerivationConstLinOrdCases K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (matrixInProof_26 (cjImpl f w.1.f)) ≤ w.2

noncomputable def lift (φ : DerivationConstLinOrdCases K V → ℝ) (𝒲 : Set (DerivationConstLinOrdCases K (V ⊕ J) × ℝ)) (U : DerivationConstLinOrdCases K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (matrixInProof_26 (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) / w.2}

variable {φ : DerivationConstLinOrdCases K V → ℝ} {𝒲 : Set (DerivationConstLinOrdCases K (V ⊕ J) × ℝ)}

private lemma oneIdentity_111 (y : V ⊕ J → Unit) : (1 : DerivationConstLinOrdCases K (V ⊕ J)).f y = 1 := rfl

private lemma mulIdentity_383 (S T : DerivationConstLinOrdCases K (V ⊕ J)) : (S * T).f = kroneckerMapEqTrace S.f T.f := rfl

theorem PosMatrixSubData.small (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) (U : DerivationConstLinOrdCases K (V ⊕ J)) (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (matrixInProof_26 (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := existsInrInl ((hU.mul (MeasureSubgroupEquivCondition.reflImpl w.1.f)).trans
    (MeasureSubgroupEquivCondition.sub' (fun _ z => z.2) fun x => one_mul _)) f
  (h.finrankBound hf).trans (hw.le w hm f')

theorem PosMatrixSubData.matrixLeLift (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) (U : DerivationConstLinOrdCases K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (matrixInProof_26 (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.infinitePlaceLeLogHeight
      (fun y => cjImpl f (kroneckerMapEqTrace (fun x => if x = y then U.f y else 0) w.1.f))
      (fun x => by simp only [cjImpl, kroneckerMapEqTrace]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y => hw.small h (matrixInProof_26 fun x => if x = y then U.f y else 0)
        (defaultProdMulDistribGt U.f y (1 : DerivationConstLinOrdCases K (V ⊕ J)).f (fun _ => ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma valuationStrictBound (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) {X : Type} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : MeasureSubgroupEquivCondition S (kroneckerMapEqTrace U.f w.1.f)) (f : J → X → K) : φ (matrixInProof_26 (cjImpl f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := existsInrInl hS f; (h.finrankBound hf).trans (hw.matrixLeLift h U hm f')

theorem PosMatrixSubData.liftIff (hw : PosMatrixSubData φ 𝒲) (U : DerivationConstLinOrdCases K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (matrixInProof_26 (cjImpl f (kroneckerMapEqTrace U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

theorem PosMatrixSubData.expLen (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) : ProjectiveVarietiesCondition_2 (lift φ 𝒲) :=
  ⟨fun S T hST => hw.liftIff S fun w hm => valuationStrictBound hw h T hm (hST.mul (MeasureSubgroupEquivCondition.reflImpl _)),
    fun X _ F G => hw.liftIff _ fun w hm f => ((h.finrankBound (MeasureSubgroupEquivCondition.sub' (fun _ x => x) fun x => by
      simp [cjImpl, kroneckerMapEqTrace, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.matrixLeLift h (matrixInProof_26 F) hm f) (hw.matrixLeLift h (matrixInProof_26 G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ => le_antisymm (hw.liftIff _ fun w hm f => by
      simp [show cjImpl f (kroneckerMapEqTrace 0 w.1.f) = 0 from funext fun _ => by simp [cjImpl, kroneckerMapEqTrace], h.zero])
      (by simpa using (h.toProjectiveVarietiesCondition_2.valueNonneg_3 _).trans
            (hw.matrixLeLift h (matrixInProof_26 (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem PosMatrixSubData.liftEqOne (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.liftIff 1 fun w hm f => (hw.small h 1 (MeasureSubgroupEquivCondition.reflImpl _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.logBound_2 _ (fun _ => ((), ())) (by
    simp [cjImpl, kroneckerMapEqTrace, oneIdentity_111, show Fintype.card (1 : DerivationConstLinOrdCases K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.matrixLeLift h 1 hw.one fun _ _ => 1)

theorem PosMatrixSubData.liftBound_8 (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) {w} (hm : w ∈ 𝒲) (U : DerivationConstLinOrdCases K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.liftIff _ fun w' hm' f => (valuationStrictBound hw h (1 * U) (hw.mul w hm w' hm')
    (MeasureSubgroupEquivCondition.sub' (fun _ z => (((), z.1.2), z.1.1, z.2)) fun x => by simp only [kroneckerMapEqTrace, mulIdentity_383, oneIdentity_111]; ring)
    f).trans_eq (by dsimp only; ring)

theorem PosMatrixSubData.liftBound_9 (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) (T : DerivationConstLinOrdCases K V) (U : DerivationConstLinOrdCases K (V ⊕ J)) :
    lift φ 𝒲 (matrixInProof_26 (natDegreeEqQ J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.liftIff _ fun w hm f => by
    obtain ⟨f', hf⟩ := existsInrInl (S := kroneckerMapEqTrace (matrixInProof_26 (natDegreeEqQ J T.f) * U).f w.1.f)
      (T := kroneckerMapEqTrace (natDegreeEqQ J T.f) (kroneckerMapEqTrace (1 * U).f w.1.f))
      (MeasureSubgroupEquivCondition.sub' (fun _ z => (z.1.1, ((), z.1.2), z.2)) fun x => by
        simp only [kroneckerMapEqTrace, mulIdentity_383, oneIdentity_111, natDegreeEqQ]; ring) f
    rw [sumIdentity_159] at hf
    exact (h.finrankBound hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.matrixLeLift h (1 * U) hm _)
      (h.toProjectiveVarietiesCondition_2.valueNonneg_3 T)).trans_eq (mul_assoc ..).symm)

theorem PosMatrixSubData.liftBound_12 (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) (T : DerivationConstLinOrdCases K V) (U : DerivationConstLinOrdCases K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (matrixInProof_26 (natDegreeEqQ J T.f) * U) := by
  classical
  rcases (h.toProjectiveVarietiesCondition_2.valueNonneg_3 T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.expLen h).valueNonneg_3 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 =>
    h0.ne' (show φ (matrixInProof_26 T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.liftIff _ fun w hm f => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s => if s.1 = t default then f j s.2 else 0
  rw [show kroneckerMapEqTrace T.f (cjImpl f (kroneckerMapEqTrace (1 * U).f w.1.f)) = cjImpl F (kroneckerMapEqTrace (natDegreeEqQ J T.f) (kroneckerMapEqTrace (1 * U).f w.1.f)) by
    rw [sumIdentity_159]; congr 2; ext j u; simp [F]]
  exact valuationStrictBound hw h _ hm (MeasureSubgroupEquivCondition.sub' (fun _ z => ((z.1, z.2.1.2), z.2.2)) fun x => by
    simp only [kroneckerMapEqTrace, mulIdentity_383, oneIdentity_111, natDegreeEqQ]; ring) F

theorem PosMatrixSubData.existsExpMatrix (hw : PosMatrixSubData φ 𝒲) (h : submoduleAddSubmonoid φ) : ∃ φ' : DerivationConstLinOrdCases K (V ⊕ J) → ℝ, submoduleAddSubmonoid φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : DerivationConstLinOrdCases K V, φ' (matrixInProof_26 (natDegreeEqQ J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.expLen h).aevalIdentity_2 (hw.liftEqOne h)
    ((Set.range fun w : 𝒲 => (1, w.1.1, w.1.2, 1)) ∪
      Set.range (fun T => (φ T, 1, 1, matrixInProof_26 (natDegreeEqQ J T.f))) ∪
      Set.range fun T => (1, matrixInProof_26 (natDegreeEqQ J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.liftBound_8 h hm U
      · simpa using hw.liftBound_12 h T U
      · simpa using hw.liftBound_9 h T U)
  exact ⟨φ', h', fun w hm => by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T =>
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem elimEquiv {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) :
    MeasureSubgroupEquivCondition (natDegreeEqQ J (cjImpl f W)) W := by
  classical
  refine ⟨fun u x y => Sum.elim (fun _ => if y = x then 1 else 0) (fun j => f j y) u, fun z => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v => z (.inl v))]
  · simp [Fintype.prod_sum_type, natDegreeEqQ, cjImpl]; rfl
  · intro a ha
    obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ => by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [hvImpl]), zero_mul, zero_mul]

end ArithmeticProofFramework.SpaceAnalyticAtCondition
