import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

theorem lieSubalgebraToSubmoduleInjectiveEq {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem finrankBound_124 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem submoduleSubmoduleInclusion {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : Pt g) : submoduleSubmodule 𝔩 τ ⊆ submoduleSubmodule 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem coreCondition_23 (c0 : addSubgroupToAffine) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData ρ a b u) :
    ∀ N, 0 < N → ∃ v, CoreCondition N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem finrankBound_75 (c0 : addSubgroupToAffine) (c3Impl : fEqFinrank) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData ρ a b u)
    {𝔩 lieInProof_138 : Lie g} (c : SupportMonomialCondition u lieInProof_138 𝔩) : Module.finrank ℚ lieInProof_138 ≤ Module.finrank ℚ 𝔩 :=
  (c3Impl g u m.zModIdentity (coreCondition_23 c0 m) lieInProof_138.toSubmodule 𝔩.toSubmodule c).1
theorem coreCondition_44 {ρ : ℂ ≃+* ℂ} {a b x y : Pt g} {u v : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData ρ a b u) (mv : SrcTgtCoreConditionToRData ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : CoreCondition N' (v N') (u N')) : CoreCondition N (v N) (u N) :=
  coreCondition_3 (mv.zModIdentity N N' h0 d) (coreCondition_3 (coreCondition d c) (coreCondition_4 (m.zModIdentity N N' h0 d)))

theorem statement_eq_proof_type (h2 : TendstoFilterCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (h12 : SymplecticGroupSubDepCondition) (fkImpl : IsCompactRelBoundCondition) {𝔩 𝔪 : Lie g} {τ x : Pt g}
    {Γ : Subgroup (submoduleAddSubmonoid g)} (ht : valuationPrimes 𝔩 τ) (hm : SubSubmoduleCondition 𝔪 x) (s : submoduleSubmodule 𝔩 τ ⊆ fixedFieldMemIcc Γ (submoduleSubmodule 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, numberFieldHeight (derivationInProof γ.1) 𝔪 𝔩 ∧
      arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔪 x = submoduleSubmodule 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((fkImpl g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨submoduleInProof_681, c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = submoduleInProof_681 := lieSubalgebraToSubmoduleInjectiveEq (((h10Impl g 𝔩 τ).2 ht).2.2 submoduleInProof_681 _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((h9Impl g 𝔩 _ (n hm)).2.1 τ (h (h9Impl g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem dvdRflMk (h2 : TendstoFilterCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (h12 : SymplecticGroupSubDepCondition) (fkImpl : IsCompactRelBoundCondition) (alg : LieSubmoduleSubmoduleCondition_6) (c0 : addSubgroupToAffine) (c1 : MvPolynomialAlgebraicNumbers) (c3Impl : fEqFinrank)
    (ofNatCond : logHeightDistinct) (dvdRflAlg : evalNeEvalEval) (tr : F.FlipClosedCondition) : xMemCard := by
  intro g M σ τ τ' u 𝔩 mapDomainEqDegree fpImpl mk ht
  obtain ⟨𝒯, l⟩ := mapDomainEqDegree.2 M mapDomainEqDegree.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := mapDomainEqDegree.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (CoreConditionGeneralPosition σ.symm u' (2 * M ^ 2)) = CoreConditionGeneralPosition σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨hMkInProof, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := dvdRflAlg g M σ.symm τ' τ u' 𝔩 τ mapDomainEqDegree fpImpl mk' ht
  obtain ⟨hLamSubmodule, x₂, y₂, lamSubmodule, t₂, -, m₂, k₂, s₂⟩ := dvdRflAlg g M σ τ τ' u hMkInProof x₁ mapDomainEqDegree fpImpl mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have hZImpl := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have dependsOnInProof_15 := (alg g M 𝒯 l).1 hMkInProof x₁ t₁.1
  have s₀ : fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ) ⊆ F.evalDistinct (flip (CoreConditionGeneralPosition σ u (2 * M ^ 2))) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule hMkInProof x₁)) := by
    intro p hp
    rw [← (co.2 _ hZImpl.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := finrankBound_75 c0 c3Impl m₁ k₁
  have r₂ := finrankBound_75 c0 c3Impl m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := statement_eq_proof_type h2 h9Impl h10Impl h12 fkImpl ht t₂.1 (((xInclusion h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← arithmeticActionIdentity_20 h2 hγ (submoduleSubmoduleInclusion_5 hLamSubmodule x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ dependsOnInProof_15.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : minpolyIdentity hMkInProof x₁ = minpolyIdentity 𝔩 τ := by
    rw [← hZImpl.2, ← dependsOnInProof_15.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, finrankBound_4⟩ := ofNatCond g M σ τ τ' u hMkInProof x₁ (submoduleSubmodule 𝔩 τ) mapDomainEqDegree mk t₁.1 (h9Impl g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨finiteSet, l'⟩ := mapDomainEqDegree.2 M' a b; (alg g M' finiteSet l').2 𝔩 τ ht.1)
    fun p hp => s₀ (xInclusion h2 _ _ hp)
  obtain ⟨lieInProof_138, -, r', h'⟩ := move h2 h12 δ hMkInProof
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ finrankBound_4
  obtain ⟨-, e₂, d₂⟩ := (h9Impl g lieInProof_138 _ (t t₁).1).2.1 τ' hδ
  exact ⟨lieInProof_138, ((h10Impl g lieInProof_138 _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ finrankBound_4⟩

theorem htFinrankBound (h2 : TendstoFilterCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (h12 : SymplecticGroupSubDepCondition) (fkImpl : IsCompactRelBoundCondition) (c0 : addSubgroupToAffine) (c2 : C2Impl) (c3Impl : fEqFinrank) (dvdRflAlg : evalNeEvalEval) :
    derivativeEqSubmodule := by
  intro g M σ τ τ' u 𝔩 lieInProof_138 mapDomainEqDegree fpImpl mk ht ht' rk finrankBound_4
  have p0 : 0 < 2 * M ^ 2 := by have := mapDomainEqDegree.1; positivity
  have hX' := submoduleSubmoduleInclusion_5 lieInProof_138 τ'
  constructor
  · obtain ⟨𝔪, x'', x, lamSubmodule, t₂, gen, m₂, k₂, s₂⟩ := dvdRflAlg g M σ τ τ' u lieInProof_138 τ' mapDomainEqDegree fpImpl mk ht'
    obtain ⟨γ, -, cjImpl, e, -⟩ := statement_eq_proof_type h2 h9Impl h10Impl h12 fkImpl ht t₂.1 (Γ := adjoinLeSubmodule g M)
      (fun p hp => let ⟨q, hq, r⟩ := finrankBound_4 _ p0 p hp; s₂ ⟨q, xInclusion h2 _ _ hq, r⟩)
      ((finrankBound_75 c0 c3Impl m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := finrankBound_4 N hN (arithmeticActionImpl γ.1 x'') (e ▸ ⟨x'', (h9Impl g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x lamSubmodule m₂).2 γ q u₁ m₁
    have cbImpl := (c2 g lieInProof_138 τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, mulEqOne_16, one_mul, mul_assoc, mulEqOne_16, mul_one]
    obtain ⟨B, hB, cBImpl⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((cjImpl _).2 (by
      rw [mulEqOne_9, ← mulIdentity_12, ← mulIdentity_12, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (cbImpl _).1 hB
      rwa [mulEqOne_9, ← mulIdentity_12, ← mulIdentity_12] at this
    · have e1 := matrixIff.1 c₁
      have e2 := matrixIff.1 (cβ N hN)
      have e3Impl := matrixIff.1 cBImpl
      have e4 := congrArg (fractionRingAlgebraMap N) (mulEqOne_16 γ)
      have e5 := congrArg (fractionRingAlgebraMap N) (mulEqOne_26 β)
      have e6 := congrArg (fractionRingAlgebraMap N) eA
      rw [matrixIff]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize fractionRingAlgebraMap N (γ⁻¹).1 * fractionRingAlgebraMap N A * fractionRingAlgebraMap N γ.1 = A' at *
      calc fractionRingAlgebraMap N (u N) * fractionRingAlgebraMap N A = fractionRingAlgebraMap N (u N) * fractionRingAlgebraMap N γ.1 * A' * fractionRingAlgebraMap N (γ⁻¹).1 := by
            rw [← e6]; simp only [mul_assoc]
        _ = fractionRingAlgebraMap N β.1 * (fractionRingAlgebraMap N (lamSubmodule N) * A') * fractionRingAlgebraMap N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = fractionRingAlgebraMap N β.1 * fractionRingAlgebraMap N B * (fractionRingAlgebraMap N (β⁻¹).1 * fractionRingAlgebraMap N β.1) * fractionRingAlgebraMap N (lamSubmodule N) * fractionRingAlgebraMap N (γ⁻¹).1 := by
            rw [e3Impl, e5]; simp only [mul_assoc, one_mul, mul_one]
        _ = fractionRingAlgebraMap N β.1 * fractionRingAlgebraMap N B * fractionRingAlgebraMap N (β⁻¹).1 * (fractionRingAlgebraMap N β.1 * fractionRingAlgebraMap N (lamSubmodule N)) * fractionRingAlgebraMap N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, e4, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := finrankBound_4 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := existsCountable ((fkImpl g lieInProof_138 τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : submoduleAddSubmonoid g, arithmeticActionImpl (β⁻¹).1 '' submoduleSubmodule lieInProof_138 τ' = Y ∧ ∃ q ∈ submoduleSubmodule lieInProof_138 τ', ∃ v, SrcTgtCoreConditionToRData σ τ₁ q v ∧
        (∀ K, 0 < K → CoreCondition K (v K) (β.1 * u₀ K)) ∧ CoreCondition n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, coreCondition_44 mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := finrankBound_4 n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [arithmeticActionEqEval h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, inlEqOne_2 h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : submoduleAddSubmonoid g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have primrecGtPair : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', hCardEqBy_5, c', d'⟩ := h (4 * N) primrecGtPair
    have key : ∀ K, 0 < K → K ∣ 4 * N → CoreCondition K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine coreCondition_3 (c K hK) ?_
      have := matrixIffMulAssoc (coreCondition_2 K (β * β'⁻¹).1) (coreCondition_3 (coreCondition_4 (c' K hK)) (coreCondition_44 mk hCardEqBy_5 primrecGtPair hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := coreCondition_23 c0 mk 4 (by norm_num)
      have a := matrixIffMulAssoc (coreCondition_3 (coreCondition_4 d) (key 4 (by norm_num) (Dvd.intro N rfl))) (coreCondition_2 4 w)
      have b := matrixIffMulAssoc (coreCondition_2 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact coreCondition_3 (coreCondition_4 b) (coreCondition_3 (coreCondition_4 a) hw)
    · have := arithmeticActionEqX_2 h2 hX' e
      rw [inv_inv] at this
      rw [evalDistinctIdentity h2 _ _ hX', e', this]

theorem conj : CountableConditionCondition := by
  intro lv fpImpl h4 h9Impl h10Impl h11Impl depInProof_131 expInProof_148 c0 c3Impl dvdRflMk htFinrankBound mkHu g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := fpImpl g
  have mapDomainEqDegree : SubalgebraCarrier g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have hMulEqDvd : ClosedConditionLieCondition_2 g (M₀ * M₁) := l₁ _ mapDomainEqDegree.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ pNeEval g, IntegralIdentityLogCondition (subDep τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have mulMemOfReal : ∀ σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u → ∃ hPowBoundOneBound hLieSubmoduleSubmodule 𝔥 : Lie g, SubSubmoduleCondition hPowBoundOneBound τ ∧ submoduleSubmodule hPowBoundOneBound τ = submoduleSubmodule (subDep τ) τ ∧
      valuationPrimes hLieSubmoduleSubmodule τ' ∧ SupportMonomialCondition u hPowBoundOneBound hLieSubmoduleSubmodule ∧ IntegralIdentityLogCondition 𝔥 τ' ∧ submoduleSubmodule hLieSubmoduleSubmodule τ' ⊆ submoduleSubmodule 𝔥 τ' ∧ minpolyIdentity 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, zilberPinkConjectureEqToL, -⟩ := (h11Impl g τ).2.1 _ (adm τ mk.src)
    obtain ⟨hPowBoundOneBound, -, t, e, -⟩ := (h10Impl g _ τ).1 n
    obtain ⟨hLieSubmoduleSubmodule, t', r, d, finrankBound_4⟩ := dvdRflMk g _ σ τ τ' u hPowBoundOneBound mapDomainEqDegree hMulEqDvd mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, depInProof_131 g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := finrankBound_4 1 one_pos x (by rw [e, ← zilberPinkConjectureEqToL]; exact hx)
    obtain ⟨n', e', d'⟩ := (h9Impl g hLieSubmoduleSubmodule τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (h11Impl g x').2.2.1 hLieSubmoduleSubmodule n'
    obtain ⟨closedBallMembership, detIsHomogeneous, -, decreasingByInProof, -⟩ := (h11Impl g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (h9Impl g hLieSubmoduleSubmodule τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (h9Impl g 𝔥 x' closedBallMembership).2.1 τ' (detIsHomogeneous ▸ mem)
    have z := (expInProof_148 g).2 x' (mkHu g σ x x' v mv cm)
    have le : minpolyIdentity hPowBoundOneBound τ ≤ sd τ := (((h9Impl g hPowBoundOneBound τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨hPowBoundOneBound, hLieSubmoduleSubmodule, 𝔥, t.1, e, t', (htFinrankBound g _ σ τ τ' u hPowBoundOneBound hLieSubmoduleSubmodule mapDomainEqDegree hMulEqDvd mk t t' r finrankBound_4).1, (decreasingByInProof τ').1 mem,
      by rw [e₂, ← detIsHomogeneous]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := mulMemOfReal σ τ τ' u mk
    ((h11Impl g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have mvPolynomialSubring : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨mvPolynomialSubring, fun 𝔩 t => ?_⟩
  obtain ⟨lieInProof_138, t', r, d, finrankBound_4⟩ := dvdRflMk g _ σ τ τ' u 𝔩 mapDomainEqDegree hMulEqDvd mk t
  obtain ⟨k, last⟩ := htFinrankBound g _ σ τ τ' u 𝔩 lieInProof_138 mapDomainEqDegree hMulEqDvd mk t t' r finrankBound_4
  refine ⟨lieInProof_138, t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨hPowBoundOneBound, hLieSubmoduleSubmodule, 𝔥, n₀, e₀, t₀, k₀, a, s, detIsHomogeneous⟩ := mulMemOfReal σ τ τ' u mk
  have n' := ((h11Impl g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : submoduleSubmodule (subDep τ') τ' = submoduleSubmodule 𝔥 τ' :=
    (((h9Impl g _ τ' n').2.2.2.1 𝔥 ((h11Impl g τ').2.1 𝔥 a).1).2
      (submoduleSubmoduleInclusion (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (detIsHomogeneous.trans mvPolynomialSubring.ge)
  have l1 : hLieSubmoduleSubmodule ≤ subDep τ' := ((h10Impl g hLieSubmoduleSubmodule τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have l2Impl : 𝔩 ≤ hPowBoundOneBound := ((h10Impl g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ submoduleSubmoduleInclusion hl τ)
  have k₁ : SupportMonomialCondition u 𝔩 (lieInProof_138 ⊓ hLieSubmoduleSubmodule : Lie g) :=
    (c3Impl g u mk.zModIdentity (coreCondition_23 c0 mk) 𝔩.toSubmodule lieInProof_138.toSubmodule k).2.1 hLieSubmoduleSubmodule.toSubmodule
      fun N hN A hA => k₀ N hN A (l2Impl hA)
  have := lieSubalgebraToSubmoduleInjectiveEq (inf_le_left : lieInProof_138 ⊓ hLieSubmoduleSubmodule ≤ lieInProof_138) (r.le.trans (finrankBound_75 c0 c3Impl mk k₁))
  exact this ▸ inf_le_right.trans l1

end colIdentityMemValuationSubring
end SiegelModularVarieties
