import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

theorem ofNatCond (h2 : TendstoFilterCondition) (h12 : SymplecticGroupSubDepCondition) (fkImpl : IsCompactRelBoundCondition) (a2 : submoduleMatrix_4) (h4 : CoreConditionRingEquivCondition) (t0 : InlInrCondition_2) (alg : LieSubmoduleSubmoduleCondition_6) (c1 : MvPolynomialAlgebraicNumbers)
    (tr : F.FlipClosedCondition) : logHeightDistinct := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, mapDomainEqDegree⟩ mk hn hx' vanishingIdealEqIdeal hB
  have hX := submoduleSubmoduleInclusion_5 𝔩 τ₀
  have hBs : B ⊆ pNeEval g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := mapDomainEqDegree M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have intermediateFieldFrame := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have SubalgebraAddBoundMatrixIdentityData := (intermediateFieldFrame.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have matrixMembership_3 : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ adjoinLeSubmodule g M, Y = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, CoreConditionGeneralPosition ρ u n τ' τ := by
    intro n hn0Impl
    have hM' : 0 < M * n := Nat.mul_pos hM hn0Impl
    obtain ⟨finiteSet, l'⟩ := mapDomainEqDegree (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have R1Impl := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : submoduleAddSubmonoid g, ClosedImpl (univSubgroup (M * n)) (fixedFieldMemIcc (adjoinLeSubmodule g (M * n)) (arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀)) := fun γ => by
      obtain ⟨lieInProof_138, -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ finiteSet l').1 lieInProof_138 _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ adjoinLeSubmodule g M, Z = fixedFieldMemIcc (adjoinLeSubmodule g (M * n)) (arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀)}.Finite :=
      (arithmeticActionIdentity_81 h2 _ (a2 g _ finiteSet l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := bSubsetY hBs ⟨x', hx'⟩ (vanishingIdealEqIdeal _ hM' (Dvd.intro n rfl))
      (fin.image (F.evalDistinct (flip (CoreConditionGeneralPosition ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (R1Impl.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : CoreConditionGeneralPosition ρ u (2 * M ^ 2) τ' τ₂ := coreCondition_24 mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (SubalgebraAddBoundMatrixIdentityData τ₂ τ' r₃).2 ((SubalgebraAddBoundMatrixIdentityData τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, xInclusion h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((R1Impl.2 _ (cl γ)).2.1 x x' (coreCondition_32 mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [evalDistinctIdentity h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, lamSubmodule, m₂, c₂⟩ := hsub hτ'
      rw [← arithmeticActionIdentity_20 h2 hδ (arithmeticActionInclusion h2 γ hX), ← evalDistinctIdentity h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := coreConditionEqArithmeticAction_2 h2 δ₂⁻¹ (coreCondition_27 l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := arithmeticActionGtMul_3 h4 m₂ ε (Or.inl (coreCondition (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, inlEqOne_2 h2 _ (arithmeticActionInclusion h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = lamSubmodule ∧ CoreCondition n (lamSubmodule n) (u n) :=
        ⟨_, rfl, coreCondition_3 (m₂.zModIdentity n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (coreCondition_3 (coreCondition ⟨2 * M ^ 2 * n, by ring⟩ c₂) (coreCondition_4 (mk.zModIdentity n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := matrixIffMulAssoc (coreCondition (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ adjoinLeSubmodule g M, Y = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((fkImpl g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := existsCountable fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, CoreConditionGeneralPosition ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, coreCondition_24 mk a b e⟩) matrixMembership_3
  exact ⟨γ, hγ, hx, h⟩

theorem dvdRflAlg (h2 : TendstoFilterCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (arrGt : IsOpenSubmoduleSubmoduleCondition) (a2 : submoduleMatrix_4) (h4 : CoreConditionRingEquivCondition) (alg : LieSubmoduleSubmoduleCondition_6) (c1 : MvPolynomialAlgebraicNumbers)
    (ofNatCond : logHeightDistinct) (ofNatCond_2 : matrixLeSubmodule) (tr : F.FlipClosedCondition) : evalNeEvalEval := by
  intro g M ρ y' y u₀ 𝔩 τ₀ mapDomainEqDegree fpImpl mk ht
  have hX := submoduleSubmoduleInclusion_5 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := mapDomainEqDegree.2 M mapDomainEqDegree.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := mapDomainEqDegree.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have hZImpl := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨TwoNegCondition, addCasesSym, -, submoduleInProof_90, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ hZImpl.1
  obtain ⟨B, h, lieInProof_138, hBMemW, hh, ⟨w, hw, hw0⟩, evalEqFderiv, vanishingIdealEqIdeal, valuationPrimesMulVecLin, mono⟩ := fpImpl _ (submoduleInProof_90 hZImpl)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have subringInProof_8 : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : arithmeticActionImpl γ.1 z ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) {τ ∈ pNeEval g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (closedIdentity_6 hf)] at this
    exact this.2))
  have traceEqZero : ContinuousOn f (pNeEval g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).differentiableAtGtTop.continuousOn
  obtain ⟨O, hO, oMembership⟩ := continuousOn_iff'.1 traceEqZero {0}ᶜ isOpen_compl_singleton
  have spanInProof_21 : ∀ τ ∈ pNeEval g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (oMembership.subset ⟨a, hτ⟩).1, fun a => (oMembership.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', hO', -, ⟨x, hx⟩, gen⟩ := arrGt g 𝔩 τ₀ O ht.1 hO ⟨z, (spanInProof_21 z (hX hz)).1 subringInProof_8, hz⟩
  have hg : GeneralPositionImpl (submoduleSubmodule 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := evalEqFderiv x'' ((addCasesSym x x'' r'').1 (xInclusion h2 _ _ hx.2))
    fun h0 => (spanInProof_21 x (hX hx.2)).2 (hO' hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ pNeEval g := hBMemW.trans (wInclusion_4 TwoNegCondition)
  have m := mulGt_71 h4 (hBs hx') ε (coreCondition_31 l hε) m₁
  obtain ⟨δ, -, hδ, finrankBound_4⟩ := ofNatCond g M ρ x' x _ 𝔩 τ₀ B mapDomainEqDegree m ht.1 hx' (fun M' _ _ => vanishingIdealEqIdeal M') fun τ' hτ' => by
    have : arithmeticActionImpl ε.1 τ' ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) _ := ⟨ε, hε, τ', hBMemW hτ', rfl⟩
    rw [st _ TwoNegCondition] at this
    obtain ⟨τ, hτ, lamSubmodule, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, mulGt_71 h4 (hBs hτ') ε (coreCondition_31 l hε) m₂,
      matrixIffMulAssoc (coreCondition_3 c₂ (coreCondition_4 c₁)) (coreCondition_2 _ _)⟩
  have hPowEqDivDiv : arithmeticActionImpl δ.1 '' submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule 𝔩 τ₀ := by
    obtain ⟨t, ht', etaleLam⟩ := hδ
    have := arithmeticActionEqX_2 h2 hX (hg.2 δ⁻¹ (by rw [← etaleLam, inlEqOne_2 h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : submoduleSubmodule 𝔩 x = submoduleSubmodule 𝔩 τ₀ := ((h9Impl g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨lieInProof_138, x', x, _, (valuationPrimesMulVecLin x' hx').1, hg, m, ?_, ?_⟩
  · exact ofNatCond_2 g M 𝒯 ρ x' x _ 𝔩 lieInProof_138 B l m (((h10Impl g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← hPowEqDivDiv]; exact finrankBound_4)
      (valuationPrimesMulVecLin x' hx').1 mono
  · refine ((submoduleInProof_90 hZImpl).2.2 _ _ ((alg g M 𝒯 l).1 lieInProof_138 x' (valuationPrimesMulVecLin x' hx').1.1).1.1 (closedIdentity_6 hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨wInclusion_4 TwoNegCondition hτ, h0⟩
    · exact Or.inl (lieSubset _ (valuationPrimesMulVecLin x' hx').2 (evalEqFderiv τ hτ h0))

end colIdentityMemValuationSubring
end SiegelModularVarieties
