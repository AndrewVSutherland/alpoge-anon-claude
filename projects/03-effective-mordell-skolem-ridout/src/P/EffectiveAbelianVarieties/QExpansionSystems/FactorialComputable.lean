import P.EffectiveAbelianVarieties.QExpansionSystems.VEqZero
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.Shift
import P.EffectiveAbelianVarieties.QExpansionSystems.ComputableGtFactorial
import P.EffectiveAbelianVarieties.QExpansionSystems.FactorialGtFinsuppMembership
import P.EffectiveAbelianVarieties.QExpansionSystems.CardElim
import P.EffectiveAbelianVarieties.ThetaNullHeights.NeIffEvenTwo
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.MvPolynomialValuation
import P.EffectiveAbelianVarieties.QExpansionSystems.TermIsOfFinOrder

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

open QExpansionSystems Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem MatrixReduceRelationPhaseData.factorialInProof_78 (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (hC : MatrixIntermediateFieldCondition_8) (hB : MatrixCondition_16)
    (hE : MatrixElimCondition) (h : MatrixReduceRelationPhaseData N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    NumberFieldTangentCondition g N M (systemInProof_2 (factorialInProof_20 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine intermediateFieldInProof_52 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β mvPowerSeriesPderiv hχ hα hu hw => ?_
  have ha : ArithmeticActionToGrpCondition M (nNeValuation M l) 0 := iffSubZero.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := finrankBound_13 hP hM h₂ hN ha χ
  have red : ∀ Ω, subringMvPolynomial Ω → ∃ s ξ, matrixInProof_94 M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      finsuppMembership N M (nNeValuation M l) χ (supportMemIdeal Ω) = c • finsuppMembership N M (nNeValuation M l) χ ((δ s).phaseInProof (matrixInProof_94 M ξ)) := fun Ω mvPowerSeriesPderiv => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω mvPowerSeriesPderiv
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' mvPowerSeriesPderiv st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := matrixIdentity_89 hM (h.pNeEval _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.pNeEval _ hF) ▸ h₃.cNeFinsuppMembership hP mvPowerSeriesPderiv (h.pNeEval _ hF)⟩
  have back : ∀ s Ω', subringMvPolynomial Ω' → ∃ Ω, subringMvPolynomial Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      finsuppMembership N M (nNeValuation M l) χ ((δ s).phaseInProof Ω') = c • finsuppMembership N M (nNeValuation M l) χ (supportMemIdeal Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.cNeFinsuppMembership (N := N) (a := nNeValuation M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (PhaseCarrier g N M) S (factorialInProof_20 g M R) :=
    { domain := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}
      reduced := {ξ | matrixInProof_94 M ξ ∈ F}
      value := fun s ξ => finsuppMembership N M (nNeValuation M l) χ ((δ s).phaseInProof (matrixInProof_94 M ξ))
      pos := by unfold factorialInProof_20; positivity
      cardLePow_3 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      cardBound_10 := card.trans (by unfold factorialInProof_20; omega)
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => h.pNeEval _ hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      domainGtNull := fun s i => (factorialGtFinsuppMembership hP hE hM h₂ hN ha i).mono (by unfold factorialInProof_20; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.cNeFinsuppMembership (N := N) (a := nNeValuation M l) (χ := χ) hP h₁ h₃
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM h₃.1
        exact ⟨finiteIndexInProof, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', finiteIndexInProof, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', finiteIndexInProof, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.phaseInProof_3 _ hξ).shift hR (B := factorialInProof_20 g M R) (by unfold factorialInProof_20; omega) ht
        refine ⟨k.mvPolynomialPolynomial_3 (by positivity), fun s => (finsuppMembershipLeFactorial hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.oneLeFinsuppMembership (a := nNeValuation M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (factorialInProof_13 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ phaseInProof_5 g * factorialInProof_13 g M R ≤ factorialInProof_20 g M R by unfold factorialInProof_20; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ factorialInProof_20 g M R := by unfold factorialInProof_20; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω mvPowerSeriesPderiv
  refine cardElim _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.pNeEval _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have isOpenMemTarget : ∀ᶠ t : ℂ in 𝓝 0, subringMvPolynomial (matrixInProof_94 M (ξ + t • v)) :=
      line.continuousAt.eventually (isOpenMatrix.mem_nhds (by simpa using h.pNeEval _ hξ))
    refine valueEqZero_80 hM (h.vEqZero_2 (a := nNeValuation M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (matrixIsSymm_2 v)
      (by simpa only [matrixIdentity_105] using isOpenMemTarget) (fun b => ?_)
      (h.finsuppMembershipNeZero hP hA hC hM h₂ hN (h.pNeEval _ hξ)) fun j => by simp only [← matrixIdentity_105]; exact hd j)
    have analyticAtGtPolynomial := (hE g M b none).choose_spec.1.analyticOnNhdValue isOpenMatrix _ isOpenMemTarget.self_of_nhds
    refine (analyticAtGtPolynomial.differentiableAt.comp 0 line).congr_of_eventuallyEq (isOpenMemTarget.mono fun t ht => ?_)
    simp only [← matrixIdentity_105, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.traceLeR_2 (a := nNeValuation M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, matrixMembership_5 hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.finsuppMembershipNeZero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem factorialComputable : ComputableCondition_22 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := mvPolynomialValuation
  refine ⟨N, fun g M => systemInProof_2 (factorialInProof_20 g M (R g)), h₁, computableInProof.comp
    (computableGtFactorial_5 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.mulNeZeroProdNeZeroIff addCommInProof reflTail h₃, fun M hM hN =>
    hF.factorialInProof_78 addCommInProof reflTail neIffEvenTwo matrixCondition_15 keyElim h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end ExplicitAbelianVarieties
