import P.SiegelModularVarieties.AnalyticDiscs.Matrix
import P.SiegelModularVarieties.AnalyticDiscs.SubMemSubmodule
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem arithmeticActionIdentity_174 (l2Impl : TendstoFilterCondition) (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  obtain ⟨a1, a2, -, a4Impl⟩ := l2Impl g
  rw [a1, a1, a1, ← ((a4Impl _ (a2 γ).1).2 τ h).2.2 _ (a2 δ).1]
  exact congrArg (castToBlocks · τ) (castMatrixIdentity (R := ℚ) δ γ)

theorem arithmeticActionIdentity_188 (l2Impl : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨a1, -, a3, -⟩ := l2Impl g
  rw [a1]
  exact (congrArg (castToBlocks · τ) (castMatrixEqOne (R := ℚ))).trans (a3 τ).1

theorem iffCastMatrixIffOfEq {γ : submoduleAddSubmonoid g} {𝔩 lieInProof_138 : Lie g} (h : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) (A : matrixSymplecticGroup g ℚ) : castMatrixMatrix ℚ γ⁻¹ A ∈ 𝔩 ↔ A ∈ lieInProof_138 := by
  have := h (castMatrixMatrix ℚ γ⁻¹ A)
  rw [show derivationInProof γ.1 = castMatrix ℚ γ from rfl, castMatrixIdentity_2] at this
  rw [this]
  exact iff_of_eq (congrArg (· ∈ lieInProof_138) (xIdentity_20 γ A))

theorem existsArithmeticAction_2 (l2Impl : TendstoFilterCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (α : submoduleAddSubmonoid g) {τ : Pt g} {𝔥 : Lie g} (h : LieValuationPrimesCondition_3 𝔥 τ) :
    ∃ lieInProof_140, numberFieldHeight (derivationInProof α.1) 𝔥 lieInProof_140 ∧ LieValuationPrimesCondition_3 lieInProof_140 (arithmeticActionImpl α.1 τ) ∧ ∀ N, MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → MatrixSubmoduleCondition (lieInProof_140 : Set (matrixSymplecticGroup g ℚ)) N := by
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := mulVecLinArithmeticAction g _ ((l2Impl g).2.1 α).1
  obtain ⟨lieInProof_140, hc⟩ := b1Impl 𝔥
  obtain ⟨-, b4Impl, pointSubmoduleLePow⟩ := b3Impl _ _ hc
  rw [(l2Impl g).1]
  refine ⟨lieInProof_140, hc, ⟨(pointSubmoduleLePow τ h.1.1).2.2.1 h.1, fun A hA B hB => ?_⟩, b4Impl α rfl⟩
  rw [← iffCastMatrixIffOfEq (b2Impl τ h.1.1).1, subIdentity_25, mulIdentity_98, mulIdentity_98]
  exact h.2 _ ((iffCastMatrixIffOfEq hc A).2 hA) _ ((iffCastMatrixIffOfEq hc B).2 hB)

theorem arithmeticActionInProof_21 (l2Impl : TendstoFilterCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (α : submoduleAddSubmonoid g) {τ : Pt g} {Y : ℝ} (h : MatrixDerivationCondition τ Y) : MatrixDerivationCondition (arithmeticActionImpl α.1 τ) Y := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := mulVecLinArithmeticAction g _ ((l2Impl g).2.1 α).1
  obtain ⟨hAckBound_7, hc⟩ := b1Impl 𝔫
  obtain ⟨-, b4Impl, pointSubmoduleLePow⟩ := b3Impl _ _ hc
  rw [(l2Impl g).1]
  refine ⟨hAckBound_7, N, fun h => h1 (eq_bot_iff.2 fun A hA => ?_), (pointSubmoduleLePow τ h2.1.1).2.1 h2,
    fun A hA => (iffCastMatrixIffOfEq (b2Impl τ h2.1.1).1 A).1 (h3 ((iffCastMatrixIffOfEq hc A).2 hA)), b4Impl α rfl N h4, h5⟩
  have h6Impl := (iffCastMatrixIffOfEq hc (castMatrixMatrix ℚ α A)).1 (by rwa [xIdentity_18])
  rw [h, LieSubalgebra.mem_bot] at h6Impl
  rw [LieSubalgebra.mem_bot, ← xIdentity_18 α A, h6Impl]
  simp [castMatrixMatrix]

theorem spanInsertMemSubmodule_3 (P Q : DerivationConstLinOrdCases g ℤ) {Λ Λ' : Set (DerivationConstLinOrdCases g ℤ)} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ submoduleInProof_67 Λ, spanInsert P * y * spanInsert Q ∈ submoduleInProof_67 Λ' := fun y hy => by
  refine Submodule.span_le (p := (submoduleInProof_67 Λ').comap ((LinearMap.mulRight ℝ (spanInsert Q)).comp (LinearMap.mulLeft ℝ (spanInsert P))))
    |>.2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨_, h z hz, by rw [spanInsertIdentity, spanInsertIdentity]; rfl⟩

theorem mulIdentity_386 {G : Type} [Group G] (α : submoduleAddSubmonoid g) (ρ : G →* submoduleAddSubmonoid g) (γ : G) : mulAutConj α ρ γ = α * ρ γ * α⁻¹ := rfl

theorem arithmeticActionIdentity_184 (l2Impl : TendstoFilterCondition) (α δ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) :
    arithmeticActionImpl (α * δ * α⁻¹).1 (arithmeticActionImpl α.1 τ) = arithmeticActionImpl α.1 (arithmeticActionImpl δ.1 τ) := by
  rw [← arithmeticActionIdentity_174 l2Impl _ _ h, ← arithmeticActionIdentity_174 l2Impl _ _ h, inv_mul_cancel_right]

theorem famGt_5 (l2Impl : TendstoFilterCondition) {G : Type} [Group G] {ρ : Bool → G →* submoduleAddSubmonoid g} {𝒯 : Set (Bool → Pt g)} (h : FamImpl ρ 𝒯)
    (α : Bool → submoduleAddSubmonoid g) : FamImpl (fun j => mulAutConj (α j) (ρ j)) (valuationStrictBound α '' 𝒯) where
  mem := by
    rintro _ ⟨τ, hτ, rfl⟩ j
    exact (toRIdentity l2Impl _ (h.mem τ hτ j)).1
  adjoinLeSubmodule := by
    rintro γ _ ⟨τ, hτ, rfl⟩
    exact ⟨_, h.adjoinLeSubmodule γ τ hτ, funext fun j => (arithmeticActionIdentity_184 l2Impl _ _ (h.mem τ hτ j)).symm⟩
  conn := h.conn.image _ (continuousOn_pi.2 fun j => by
    simp only [valuationStrictBound, (l2Impl g).1]
    exact ContinuousOn.comp (f := fun τ : Bool → Pt g => τ j) ((l2Impl g).2.2.2 _ ((l2Impl g).2.1 (α j)).1).1
      (continuous_apply j).continuousOn fun τ hτ => h.mem τ hτ j)
  four := fun j γ => by
    have e : (α j * ρ j γ * (α j)⁻¹).1 - 1 = (α j).1 * ((ρ j γ).1 - 1) * ((α j)⁻¹).1 := by
      rw [mul_sub, sub_mul, mul_one, mulEqOne_28]
      rfl
    have : Dv 4 ((α j * ρ j γ * (α j)⁻¹).1 - 1) := e ▸ matrixMulApply (matrixMulApply_2 _ (h.four j γ)) _
    exact this
  key := by
    rintro i j Λ hΛ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ y hy
    have h1 := h.key i j {z | kroneckerMapCast_2 (α j) * z * kroneckerMapCast_2 (α i)⁻¹ ∈ Λ} (fun γ z hz => by
      have := hΛ γ _ hz
      simp only [mulIdentity_386, _root_.mul_inv_rev, inv_inv, mulIdentity_89, mul_assoc] at this
      rw [← mul_assoc (kroneckerMapCast_2 (α j)⁻¹), mulEqOne_30, one_mul, ← mul_assoc (kroneckerMapCast_2 (α i)⁻¹), mulEqOne_30, one_mul] at this
      simpa only [Set.mem_setOf_eq, mul_assoc] using this) τ hτ τ' hτ' _
      (spanInsertMemSubmodule_3 (kroneckerMapCast_2 (α j)⁻¹) (kroneckerMapCast_2 (α i)) (fun z hz => by
        simp only [Set.mem_setOf_eq, mul_assoc]
        rwa [mulEqOne_61, mul_one, ← mul_assoc, mulEqOne_61, one_mul]) y hy)
    have h2 := spanInsertMemSubmodule_3 (kroneckerMapCast_2 (α j)) (kroneckerMapCast_2 (α i)⁻¹) (Λ' := Λ) (fun z hz => hz) _ h1
    rw [← spanInsertIdentity_2] at h2
    simp only [mul_assoc] at h2
    rw [spanInsertEqOne_2, mul_one, ← mul_assoc, spanInsertEqOne_2, one_mul] at h2
    simpa only [valuationStrictBound, (toRIdentity l2Impl _ (h.mem τ hτ _)).2, (toRIdentity l2Impl _ (h.mem τ' hτ' _)).2, subIdentity_25] using h2
  split := fun j => by
    obtain ⟨Z, h1, h2⟩ := h.split j
    refine ⟨castMatrixMatrix ℝ (α j) Z, fun γ => by rw [mulIdentity_386, mulIdentity_111, mulIdentity_111, xIdentity_18, h1], ?_⟩
    rintro U hU _ ⟨τ, hτ, rfl⟩ a ha
    have h3 : castMatrixMatrix ℝ (α j) _ ∈ U := h2 (U.comap ((LinearMap.mulRight ℝ (castMatrix ℝ (α j)⁻¹)).comp
      (LinearMap.mulLeft ℝ (castMatrix ℝ (α j))))) (fun γ x hx => by
        have := hU γ (castMatrixMatrix ℝ (α j) x) hx
        rw [mulIdentity_386, mulIdentity_111, mulIdentity_111, xIdentity_18] at this
        exact this) τ hτ (castMatrixMatrix ℝ (α j)⁻¹ a) (by
        show castMatrixMatrix ℝ (α j) _ ∈ U
        rwa [xIdentity_20])
    simpa only [valuationStrictBound, (toRIdentity l2Impl _ (h.mem τ hτ _)).2, subIdentity_25, mulIdentity_98, xIdentity_20] using h3

theorem arithmeticActionEq (f : submoduleInProof_9 g → submoduleInProof_9 g) (a : AnalyticOnNhdBallMapsToKroneckerData g) (t : ℂ) : (a.map f).β t = f (a.β t) := rfl
theorem arithmeticActionIdentity_166 (α : Bool → submoduleAddSubmonoid g) (τ : Bool → Pt g) (j : Bool) : valuationStrictBound α τ j = arithmeticActionImpl (α j).1 (τ j) := rfl

theorem fourInProof {a : AnalyticOnNhdBallMapsToKroneckerData g} {f₁ f₂ f₃ f₄ : submoduleInProof_9 g → submoduleInProof_9 g} (h : ((a.map f₁).map f₂).subalgebraSubring)
    (he : ∀ t ∈ ball a.c a.R, f₂ (f₁ (a.β t)) = f₄ (f₃ (a.β t))) : InrInlCondition_2 ((a.map f₁).map f₂) ((a.map f₃).map f₄) :=
  monoInterSubsetLeft_2 h rfl rfl he

theorem matrixEqArithmeticAction_2 : ExpArithmeticActionCondition_2 := by
  intro j2Impl hValuationSubringGtPowerSeries l2Impl mulVecLinArithmeticAction specialisesElim valuationEqOne_5 _ _ g
  refine ⟨fun c₀ G _ ρ 𝒯 A a τ₀ Y α h => ?_, fun α τ hτ => ⟨fun Y h => ?_, fun 𝔥 h =>
    (existsArithmeticAction_2 l2Impl mulVecLinArithmeticAction α h).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  swap
  · have := arithmeticActionInProof_21 l2Impl mulVecLinArithmeticAction α⁻¹ h
    rwa [← arithmeticActionIdentity_174 l2Impl _ _ hτ, inv_mul_cancel, arithmeticActionIdentity_188 l2Impl] at this
  obtain ⟨C, -, hE⟩ := valuationEqOne_5 g
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := h.base
  have h2 := h.two
  have han : ∀ δ : submoduleAddSubmonoid g, AnalyticOnNhd ℂ (submoduleInProof_13 δ) (submoduleInProof_11 g) := fun δ => ((hValuationSubringGtPowerSeries g).2.2 δ).1
  have hmp : ∀ δ : submoduleAddSubmonoid g, Set.MapsTo (submoduleInProof_13 δ) (submoduleInProof_11 g) (submoduleInProof_11 g) := fun δ v hvImpl => ((j2Impl g).2.2.2 δ v hvImpl).2.1
  have hsy : ∀ τ ∈ 𝒯, ∀ t, τ false = sym (a.β t) → valuationStrictBound α τ false = sym ((a.map (submoduleInProof_13 (α false))).β t) :=
    fun τ hτ v hvImpl => by rw [arithmeticActionEq, submoduleInProof_13, ← hvImpl, (j2Impl g).1 _ (toRIdentity l2Impl _ (h.evalEqZero_3.mem τ hτ _)).1, arithmeticActionIdentity_166]
  refine ⟨by linarith, famGt_5 l2Impl h.evalEqZero_3 α, h.gen, ⟨subalgebraSubring_2 b1Impl (han _) (hmp _), b2Impl,
    (Real.exp_le_exp.2 (by linarith)).trans b3Impl, ⟨_, b4Impl, rfl⟩, hsy _ b4Impl _ pointSubmoduleLePow⟩, ?_, fun γ hγ j => ?_,
    fun m Q hQ hm hR => ?_⟩
  · obtain ⟨k, hk, hs⟩ := h.ch
    refine ⟨k + 1, by push_cast; linarith, fun γ hγ => ?_⟩
    refine (specialisesElim _ _ InrInlCondition_2 (InrInlCondition_2 (g := g)) k 1 _ _ _).2.1 (boundCondition_5 (hs γ hγ) (han _) (hmp _))
      ((specialisesElim _ _ InrInlCondition_2 (InrInlCondition_2 (g := g)) 0 0 _ _ a).2.2.2.1.1
        (fourInProof (subalgebraSubring_2 (subalgebraSubring_2 b1Impl (han _) (hmp _)) (han _) (hmp _)) fun t ht => ?_))
    rw [← ((j2Impl g).2.2.2 _ _ (b1Impl.2.2 ht)).2.2.2, ← ((j2Impl g).2.2.2 _ _ (b1Impl.2.2 ht)).2.2.2, mulIdentity_386,
      inv_mul_cancel_right]
  · have m1 := h.evalEqZero_3.mem _ b4Impl j
    have prodEqMul := (toRIdentity l2Impl (ρ j γ) m1).1
    have e1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
    have e2 : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
    have h3 := (((hE _ m1).2.2.2 _ prodEqMul).2 _ e1 (h.eq γ hγ j)).2.1 _ e2
    have h4 := (((hE _ m1).2.2.2 _ prodEqMul).2 _ (e1.trans e2) h3).2.2.2.1 (α j)
    rwa [arithmeticActionIdentity_166, mulIdentity_386, arithmeticActionIdentity_184 l2Impl _ _ m1]
  · obtain ⟨τ, hτ, h3, 𝔥, N, h4, h5, h6Impl⟩ := h.evalMemMul m Q hQ hm hR
    obtain ⟨lieInProof_140, -, h7, h8Impl⟩ := existsArithmeticAction_2 l2Impl mulVecLinArithmeticAction (α false) h4
    have := Real.log_natCast_nonneg Q
    exact ⟨_, ⟨τ, hτ, rfl⟩, hsy τ hτ _ h3, lieInProof_140, N, by rwa [arithmeticActionIdentity_166], h8Impl N h5,
      h6Impl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end SiegelModularVarieties.GaloisOrbitLemmas
