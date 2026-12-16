import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.DifferentiableElim
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Subring
import P.EffectiveAbelianVarieties.ComplexUniformization.AnalyticOnNhdGtSum
set_option autoImplicit false

noncomputable section
open MvPolynomial

theorem CanonicalHeights.P.aevalIdentity_5 (mvPolynomialEqAeval_2 : CanonicalHeights.SubringCharZeroCondition_3) : CanonicalHeights.IntermediateFieldGeneralType := by
  intro E I I' J _ _ _ _ _ _ e α β f C ha hb hNeInProof hf hC hcov
  let γ : E → I ⊕ I' → ℂ := fun z => Sum.elim (α z) (β z)
  have hγ : ∀ z, γ z ≠ 0 := fun z h => (hNeInProof z).1 (funext fun i => congrFun h (Sum.inl i))
  have hcs : ThetaCharacteristics.K.IsOpenIsOpenConnConnData (J := Unit) (ι := fun _ => J) Set.univ (fun _ => f) :=
    { isOpen := hf.isOpen
      conn := hf.conn
      analyticAtGtPolynomial := fun _ => hf.analyticAtGtPolynomial
      ne := fun u hu _ => hf.ne u hu
      existsValuationSubringAlgebraMap := by
        obtain ⟨K, h1, h2, h3⟩ := hf.existsValuationSubringAlgebraMap
        refine ⟨K, h1, h2, fun u hu => ?_⟩
        obtain ⟨k, hk, c, hc⟩ := h3 u hu
        exact ⟨k, hk, fun _ => ⟨c, hc⟩⟩
      imm := fun u hu t ht => by
        obtain ⟨c, hc⟩ := ht ()
        exact hf.imm u hu t c hc }
  obtain ⟨S₀, hCardIdentity_4⟩ := ThetaCharacteristics.K.IsOpenIsOpenConnConnData.ringHomIff_2 (J := Unit) (ι := fun _ => I ⊕ I') (f := fun _ => γ) hcs
    (fun _ => ThetaCharacteristics.K.analyticOnNhdInProof isOpen_univ (CanonicalHeights.P.SubringMapsCondition.differentiableElim ha hb).differentiableOn)
    (fun u _ _ => hγ u) ⟨C, hC, Set.subset_univ _, fun u _ => by
      obtain ⟨w, hw, c, c', h1, h2, h3⟩ := hcov u
      refine ⟨w, hw, fun _ => ⟨c, funext fun i => ?_⟩, fun _ => ⟨c', h3⟩⟩
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i⟩
  obtain ⟨B, hB⟩ := mvPolynomialEqAeval_2 I I' e {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z, eval (γ z) P = 0} (fun P hP => hP.1) (by
    intro y hy h0
    by_contra hy0
    have hm : ThetaCharacteristics.K.EvalCondition_2 (J := Unit) (ι := fun _ => I ⊕ I') (RingHom.id ℂ) S₀ (fun _ => y) := by
      intro c m hm
      refine (CanonicalHeights.P.SubringMapsCondition.evalIdentity_237 m c y).trans ?_
      refine CanonicalHeights.P.SubringMapsCondition.evalEqZero_40 γ y (fun P h1 h2 => hy P ⟨h1, h2⟩) _ (fun z c' => ?_) _
      have h1 := (hCardIdentity_4 (fun _ => γ z) (fun _ => hγ z)).2
        ⟨z, Set.mem_univ _, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun _ => c') m hm
      exact (CanonicalHeights.P.SubringMapsCondition.evalIdentity_237 m (fun _ => c') (γ z)).symm.trans h1
    obtain ⟨u, -, hu⟩ := (hCardIdentity_4 (fun _ => y) (fun _ => hy0)).1 hm
    obtain ⟨c, hc⟩ := hu ()
    have hc' : y = c • γ u := hc
    have hc0 : c ≠ 0 := fun h => hy0 (by rw [hc', h, zero_smul])
    rcases h0 with h0 | h0
    · refine (hNeInProof u).1 (funext fun i => ?_)
      have h1 : y (Sum.inl i) = 0 := congrFun h0 i
      have h2 : y (Sum.inl i) = c * α u i := congrFun hc' (Sum.inl i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0
    · refine (hNeInProof u).2 (funext fun i => ?_)
      have h1 : y (Sum.inr i) = 0 := congrFun h0 i
      have h2 : y (Sum.inr i) = c * β u i := congrFun hc' (Sum.inr i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0)
  refine ⟨B, fun z a b s t h1 h2 => hB a b s t ?_ fun P hP => ?_⟩
  · rw [← h1]
    exact (hNeInProof z).1
  · rw [← h1, ← h2]
    exact hP.2 z
