import P.CurvesOverFunctionFields.FieldOfModuli.ArithmeticSubringCondition
import P.CurvesOverFunctionFields.ChernInequality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

theorem frameCondition_3 (ad : NormValuationMeanVData) : FrameCondition_6 := by
  intro L Ω F _ _ _ _ _ _ t ht X
  obtain ⟨S, hx, hS⟩ := FieldOfModuli.RingEquivOfRingEquivRingEquivOfTheory.intermediateFieldEqTop_11 Ω F X.x
  obtain ⟨s, hs⟩ := FieldOfModuli.RingEquivOfRingEquivRingEquivOfTheory.algebraMapEqZ_2 Ω F S hS
  have lv := (ad.mean L Ω t ht).level ⟨⊥, inferInstance⟩
  obtain ⟨N, -, hN, -⟩ := lv s
  choose j j1Impl j2Impl using fun γ : Ω ≃ₐ[N.1] Ω => hs γ.toRingEquiv fun c hc => γ.commutes ⟨c, hN c hc⟩
  have fin : ∀ f : F, ∃ u : Finset Ω, ∀ a a' : F ≃+* F, (∀ z ∈ S, a z = a' z) →
      (∀ c ∈ u, a (algebraMap Ω F c) = a' (algebraMap Ω F c)) → a f = a' f := fun f => by
    induction (hS ▸ IntermediateField.mem_top : f ∈ _) using IntermediateField.adjoin_induction with
    | mem z hz => exact ⟨∅, fun _ _ h _ => h z hz⟩
    | algebraMap c => exact ⟨{c}, fun _ _ _ h => h c (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hvImpl⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_add, map_add, hu a a' h fun c hc => h' c (by simp [hc]), hvImpl a a' h fun c hc => h' c (by simp [hc])]⟩
    | inv x _ hx => exact hx.imp fun u hu a a' h h' => by rw [map_inv₀, map_inv₀, hu a a' h h']
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hvImpl⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_mul, map_mul, hu a a' h fun c hc => h' c (by simp [hc]), hvImpl a a' h fun c hc => h' c (by simp [hc])]⟩
  choose u hu using fin
  refine ⟨⟨N, X, MonoidHom.mk' j fun γ γ' => RingEquiv.ext fun f => hu f _ _ (fun z hz => ?_) fun c _ => ?_, j1Impl,
    fun γ => j2Impl γ _ hx, fun f => ?_⟩, rfl⟩
  · rw [RingAut.mul_apply, j2Impl _ z hz, j2Impl _ z hz, j2Impl _ z hz]
  · rw [RingAut.mul_apply, j1Impl, j1Impl, j1Impl]
    rfl
  · obtain ⟨N', -, h, -⟩ := lv (u f)
    exact ⟨N', fun γ hγ => hu f (j γ) 1 (j2Impl γ) fun c hc => (j1Impl γ c).trans (congrArg _ (hγ c (h c hc)))⟩

theorem arithmeticInProof_236 (h : FrameCondition_6) (s : GenusConditionEtaleCoordinates) (c : MvPolynomialIsPreconnectedCondition) : GenusFrameCondition_3 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b
  obtain ⟨C, rfl⟩ := h L Ω F t ht X
  obtain ⟨S, M, hM, hB, -⟩ := s L Ω F t ht hg C b
  exact ⟨S, M, hM, hB, c L Ω F t ht hg C.X b S M hM⟩

end Arithmetic.FunctionFieldCurves
