import P.FaltingsHeightBounds.SmoothPlaceValuations.CoordBlowupChartRing
import P.FaltingsHeightBounds.SemiabelianReduction.GroupScheme

noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open NumberField Neron Module Arithmetic.AbelianHeights.Dual SmoothPlaces Arithmetic.AckermannBounds Arithmetic.AckermannBounds.AckDualTheory Arithmetic.AckermannBounds.FreeRingAckTheory

theorem degreeBelowIff {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField L] {A : AbelianVariety L} {g : ℕ}
    (hg : A.dim = g) (m : TopFormModel L A.functionField g) (hm : m.Regular) {𝒢 𝒩 : SmoothModel A (𝓞 L)}
    (h : SurjectiveLocallyQuasiFinite 𝒢) (hN : 𝒩.IsNeronInProof ∨ 𝒩 = 𝒢) (H : ℝ) :
    DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff L A.functionField)) H ↔ EventuallyDegreeBelowCondition m H := by
  subst hg
  obtain hN | rfl := hN
  swap
  · exact hgenCoeff_2 L A m 𝒩 hm (.inl h) H
  obtain ⟨F, _, _, ψ, hψ, evalEqFderiv, bound⟩ := generalTypeHgenCoeff L A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 L)) (𝓞 L) := IsLocalization.self bot_le
  obtain ⟨B, -⟩ := MatrixPrimesCondition.kaehlerDifferentialIdentity _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have rank : finrank A.functionField Ω[A.functionField⁄L] = A.dim := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  rw [AckWithReducibleTheory_2.ackGt L (𝓞 L) ⊥ A 𝒩 (.inl hN) _ rank]
  have ne := hgenCoeff L _ F _ ψ hψ _ m evalEqFderiv
  refine ⟨submoduleCarrier_6 _ L _ m _ H (dualInProof_18 L _ F _ ψ hψ _ m evalEqFderiv) ne subset_rfl, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L A.functionField)
      zero_mem' := fun _ _ _ => by rw [map_zero, zero_smul]; exact NumberFieldTopFormModelCondition_2.regularOn_3 _
      add_mem' := fun ha hb O s r => by
        rw [map_add, add_smul]; exact NumberFieldTopFormModelCondition_2.regularOn_2 (ha O s r) (hb O s r)
      smul_mem' := fun r c hc O s hR => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact NumberFieldTopFormModelCondition_2.regularOn (fun _ hx _ hy => O.mul_mem hx hy) (hR r) (hc O s hR) }
  refine submoduleCarrier L _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ne)
    (fun c hc => bound 𝒢 (.inl h) c fun z => ?_) st
  obtain ⟨O, hO, e, hR⟩ := neronSmoothSmooth L (𝓞 L) ⊥ A 𝒢 z
  rw [e]
  exact placeSubalgebraHaveIFree L _ _ O _ rank hO fun O' hO' le => hc O' hO' fun r => le (hR r)

theorem toAlgebraOfAlgebraMapEq_3 (q : NumberFieldAbelianVarietyCondition_6) : DegreeIsStable := by
  intro K L _ _ A m b A' _ hm hC 𝒢 𝒩 hG hN
  let _ : Algebra K L := b.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨-, m₀, hm₀, -⟩ := allVarietiesOccurInFamilies L A'
  obtain ⟨F, _, _, ψ, hψ, -⟩ := generalTypeHgenCoeff L A' m₀ hm₀
  set φ := algebraMap A.functionField A'.functionField with hφ
  have low := dualInProof_15 K _ F _ _ (NumberFieldTopFormModelCondition.isCompositumC hC hψ) _ m.coeff fun j => m.coord j
  have high := dualInProof_15 L _ F _ ψ hψ _ (φ m.coeff) fun j => φ (m.coord j)
  obtain ⟨wittVector_5, hSubmoduleBound⟩ := (dualInProof_8 K _ _).1 m
  have bL := high.1.2 (low.1.1 wittVector_5)
  have c₀ : (m.coeff : A.functionField) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have c₁ := (map_ne_zero φ).2 c₀
  obtain ⟨m', hf, hx⟩ := ((dualInProof_8 L _ _).2 _ _ bL c₁).1
  have hs (s : L →+* ℂ) : m'.eNNReal s = m.eNNReal (s.comp b) := by
    let _ := s.toAlgebra
    obtain ⟨σ, e⟩ : ∃ σ : AlgebraicClosure ℚ →+* ℂ, σ.comp (algebraMap L _) = s :=
      ⟨_, (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[L] ℂ).comp_algebraMap⟩
    rw [← hSubmoduleBound, ← ((dualInProof_8 L _ _).1 m').2, hf, funext hx, ← e]
    exact (high.2 bL c₁ σ).symm.trans (low.2 wittVector_5 c₀ σ)
  have form (L' E : Type) [Field L'] [Field E] [Algebra L' E] [Algebra A.functionField E] [Algebra A'.functionField E]
      (h : ∀ x, algebraMap _ E (φ x) = algebraMap _ E x) : m'.algebraMapCoeff L' E = m.algebraMapCoeff L' E := by
    simp only [TopFormModel.algebraMapCoeff, hf, hx, h]
  have deg (L' : Type) [Field L'] [NumberField L'] (s : Set L') (H : ℝ) : DegreeBelowInProof m' s H ↔ DegreeBelowInProof m s H := by
    unfold DegreeBelowInProof
    simp only [hs]
    rw [← NumberFieldTopFormModelCondition.algebraMapEqFinrank_3 (L := L) fun t => Real.log (m.eNNReal t).toReal / 2]
    rfl
  have dim : A'.dim = A.dim := by simpa using m₀.isTranscendenceBasis.cardinalMk_eq m'.isTranscendenceBasis
  have key (H : ℝ) : DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff L A'.functionField)) H ↔ EventuallyDegreeBelowCondition m H := by
    rw [← deg, ← form L _ fun _ => rfl, degreeBelowIff dim m' (fun s => hs s ▸ hm _) (q L A' 𝒢 hG) hN]
    refine ⟨(haveIOfAlgebraMapEq _ K L _ _ φ m m' hC hx hf hs).2 H, fun ⟨L₁, _, _, a, h⟩ => ?_⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := NumberFieldTopFormModelCondition.polynomialNeNum (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, fun L' E _ _ _ _ _ c hc => ?_⟩
    let _ : Algebra A.functionField E := ((algebraMap A'.functionField E).comp φ).toAlgebra
    have := NumberFieldTopFormModelCondition.isCompositumC hC hc
    rw [RingHom.comp_assoc, show i.comp b = _ from hi, ← RingHom.comp_assoc] at this
    exact (deg _ _ _).2 (form L' E (fun _ => rfl) ▸ h L' E (c.comp i₁) this)
  obtain ⟨S, hS⟩ := (allVarietiesOccurInFamilies K A).1
  obtain ⟨I, I₀, hI, -⟩ := (key _).2 (ackGt_6 0 K A S hS m hm)
  have ici : ∃ d, ∀ H, DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff L A'.functionField)) H ↔ d ≤ H :=
    ⟨_, fun H => ⟨fun ⟨_, _, e, h⟩ => SetLike.coe_injective (e.trans hI.symm) ▸ h, fun h => ⟨I, I₀, hI, h⟩⟩⟩
  obtain ⟨d, hd⟩ := ici
  have : sInfInProof_2 m = d := (congrArg sInf (Set.ext fun H => (key H).symm.trans (hd H))).trans csInf_Ici
  exact this ▸ hd

theorem stableHeightWith_ack : StableHeightWith fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm =>
  have h := ackGt_6 n K A S hS m hm
  have ballContinuousAt : IsGLB (normLeEval m) _ := isGLB_csInf ⟨_, h⟩ ((dualSmall_2 K A m hm).imp fun _ h => h.2)
  ⟨ballContinuousAt, ballContinuousAt.1 h⟩

end Arithmetic.AbelianHeights.Semiabelian
