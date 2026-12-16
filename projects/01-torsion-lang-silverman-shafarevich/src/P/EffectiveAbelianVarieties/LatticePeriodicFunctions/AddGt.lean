import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Subring
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.TotalDegreeEqAeval
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.DifferentiablePiDiff
set_option autoImplicit false

namespace CanonicalHeights.P
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K
theorem addGt_7 (hk : CanonicalHeights.YPairCondition) (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) (cmp : CanonicalHeights.IntermediateFieldGeneralType) (canonicalHeights_18 : CanonicalHeights.SubringMonomialCondition) : CanonicalHeights.SubringMonomialTypConditionCondition := by
  intro g G _ e Λ u B I₁ I₂ I _ _ _ H₁ H₂ H y₁ y₂ y j k s₁ s₂ s h a
  obtain ⟨q₁, C₁, b₁⟩ := canonicalHeights_18 g G e Λ u B I₁ H₁ y₁ s₁
  obtain ⟨q, C₀, b⟩ := canonicalHeights_18 g G e Λ u B I H y s
  obtain ⟨hDiff, t₁, n₁, v₁⟩ := s₁.ex
  obtain ⟨hValFderivInjectiveIdentity, t₂, n₂, v₂⟩ := s₂.ex
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  have f₁ := (ProdFnDifferentiableIdTheory.sym (ProdFnDifferentiableIdTheory.coeffEqSign H₁) t₁.diff n₁ t₁.mapsToIdentity v₁).optionEquivLeftEqZero j
  have f₂ := ProdFnDifferentiableIdTheory.sym (ProdFnDifferentiableIdTheory.coeffEqSign H₂) t₂.diff n₂ t₂.mapsToIdentity v₂
  have α := f₁.evalEqSum f₂
  have β := (ProdFnDifferentiableIdTheory.sym (ProdFnDifferentiableIdTheory.coeffEqSign H) t.diff n t.mapsToIdentity v).optionEquivLeftEqZero k
  rw [ProdFnDifferentiableIdTheory.natDegreeNeEval h] at α
  obtain ⟨m, Λ', F, le, T⟩ := B.continuousLinearMapProj
  obtain ⟨⟨C, cp, hC⟩, -⟩ := AlgImpl.weierstrassPIdentity B.weierstrassPIdentity.2
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  obtain ⟨K, hK⟩ := cmp _ _ _ _ e _ _ F C α.diff β.diff (fun z => ⟨α.ne z, β.ne z⟩) ⟨isOpen_univ, isPreconnected_univ, analyticOnNhdInProof isOpen_univ T.diff.differentiableOn,
    fun z _ => T.ne z, ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, pr z w h.2⟩⟩, fun z _ => T.imm z⟩ cp fun z => (hC z).imp fun w h => ⟨h.1, (pr z w h.2).elim fun c r => by
      have p := α.mapsToIdentity _ h.2 w
      have p' := β.mapsToIdentity _ h.2 w
      rw [add_sub_cancel] at p p'
      exact ⟨_, c, p, p', r⟩⟩
  have key : ∀ a, j * subringMonomial (ht ∘ y₁) a ≤ k * subringMonomial (ht ∘ y) a + (K + j * C₁ + k * C₀) / 2 := fun a => by
    obtain ⟨z, m⟩ := B.gEqInl a
    obtain ⟨c, p⟩ := α.val z a m
    obtain ⟨c', p'⟩ := β.val z a m
    have w : |ht (evalEqSum (optionEquivLeftEqZero j (evalEqSum (y₁ a) (y₁ (-a)))) (evalEqSum (y₂ a) (y₂ (-a)))) - ht (optionEquivLeftEqZero k (evalEqSum (y a) (y (-a))))| ≤ K := hK z _ _ c c' p p'
    have m' : (-z, -a) ∈ u := neg_mem m
    rw [(hk _ _ (optionEquivLeftEqZero j (evalEqSum (y₁ a) (y₁ (-a)))) (evalEqSum (y₂ a) (y₂ (-a)))).2.2.2.1 ((f₁.val z a m).elim fun _ r => ProdFnDifferentiableIdTheory.wNeZero (f₁.ne z) r) ((f₂.val z a m).elim fun _ r => ProdFnDifferentiableIdTheory.wNeZero (f₂.ne z) r),
      (hk _ I (evalEqSum (y₁ a) (y₁ (-a))) 0).2.2.2.2.1, (hk _ I (evalEqSum (y a) (y (-a))) 0).2.2.2.2.1,
      (hk _ _ (y₁ a) (y₁ (-a))).2.2.2.1 ((v₁ z a m).elim fun _ r => ProdFnDifferentiableIdTheory.wNeZero (n₁ z) r) ((v₁ _ _ m').elim fun _ r => ProdFnDifferentiableIdTheory.wNeZero (n₁ _) r),
      (hk _ _ (y a) (y (-a))).2.2.2.1 ((v z a m).elim fun _ r => ProdFnDifferentiableIdTheory.wNeZero (n z) r) ((v _ _ m').elim fun _ r => ProdFnDifferentiableIdTheory.wNeZero (n _) r)] at w
    linarith [(abs_le.1 w).2, (hk _ I (evalEqSum (y₂ a) (y₂ (-a))) 0).1, mul_le_mul_of_nonneg_left (abs_le.1 (b₁ a)).1 j.cast_nonneg, mul_le_mul_of_nonneg_left (abs_le.1 (b a)).2 k.cast_nonneg]
  refine ProdFnDifferentiableIdTheory.fin (K := (K + j * C₁ + k * C₀) / 2) fun n => ?_
  have w := key (n • a)
  rwa [(ql G _ q₁.2).1, (ql G _ q.2).1, mul_left_comm, mul_left_comm (k : ℝ)] at w
end CanonicalHeights.P
