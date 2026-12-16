module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition3
public import P.SerreUniformityBounds.WeilRepresentationForms.ResidualByPow

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane Matrix CongruenceSubgroup
open CorollariesCondition_18 CorollariesCondition_18.TorsionImpl
open scoped MatrixGroups ModularForm Classical

theorem evenZMod_2 : CorollariesCondition_457 := by
  intro naturalInProof_50 stdAddCharInProof_10 argumentInProof_28 stdAddCharInProof_12 hx'UInProof F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
  have hμ : μ ≠ 0 := hM.1
  have hp3 : 3 ≤ p := by omega
  have hEvenEqBy : Even k := by
    rcases hT.2.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have memComplSingletonIff : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left memComplSingletonIff
  obtain ⟨continuousLinearMapInProof, hg3, hc3⟩ := stdAddCharInProof_10 p 3 le_rfl
  obtain ⟨decayLog, stdAddCharInProof_11, complexInProof_9⟩ := stdAddCharInProof_10 p 5 (by norm_num)
  choose zMod_280 stdAddCharInProof_13 qExpansionInProof_2 using fun x => ArithmeticAbelianHeightsCondition_27.dualEqC argumentInProof_28 p n s k κ ρ hp hT hκ hρ x
  have integerInProof_36 : ∀ x (γ : SL(2, ℤ)), (zMod_280 x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (zMod_280 y : ℍ → ℂ)) := by
    intro x γ
    rw [specialLinearGroupCastRingHom argumentInProof_28 n s k κ ρ hp hT hκ hρ zMod_280 stdAddCharInProof_13 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set ofNatCond := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set dvdRflAlg := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * zMod_280 x τ ∈ Set.range ι := by
    intro x
    refine SpaceAnalyticAtCondition.xMemAlgebraMap ι _ (Set.range fun g : SL(2, ZMod p) =>
      zMod_13 ρ g (fun y => μ ^ k * zMod_280 y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := tNeZMod (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := existsResidualByPowSpecialLinear naturalInProof_50 k continuousLinearMapInProof hg3 hc3 decayLog stdAddCharInProof_11 complexInProof_9 zMod_280 integerInProof_36 qExpansionInProof_2 σ t ht hζ ofNatCond dvdRflAlg τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (zModIdentity_148 argumentInProof_28 n s k κ ρ hp hT hκ hρ zMod_280 stdAddCharInProof_13 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f hLocalizationAwayEqIdeal using hf
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine SpaceAnalyticAtCondition.xMemAlgebraMap ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := tNeZMod (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, hStdAddChar⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let powMembershipPowMemMem : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := ModelSubmoduleCondition.addSubgroupInProof_20 τ μ hμ with hLdef
  have hL : CorollariesCondition_2 (W.baseChange ℂ) L := by
    constructor
    · rw [ModelSubmoduleCondition.addSubgroupEqModularForm_2]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = ofNatCond / 12
      rw [hM.2.1]
    · rw [ModelSubmoduleCondition.addSubgroupEqModularForm]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = dvdRflAlg / 216
      rw [hM.2.2]
  obtain ⟨φ, hasCompactSupportInProof_6, hkerImpl, hx⟩ := stdAddCharInProof_12 (W.baseChange ℂ) L hL
  set ψ := zMod_62 (p := p) τ μ hμ φ hkerImpl
  have injectiveInProof_268 := injectiveZMod_2 (p := p) τ μ hμ φ hkerImpl
  obtain ⟨e', heImpl, -⟩ := hx'UInProof F W p hΔ hp3
  set weierstrassCurveAffine_14 := WeierstrassCurve.Affine.Point.map (W' := W) powMembershipPowMemMem
  have hInjectiveEqWeierstrassCurve : Function.Injective weierstrassCurveAffine_14 := WeierstrassCurve.Affine.Point.map_injective powMembershipPowMemMem
  have hrange : ∀ b, ∃ a, ψ a = weierstrassCurveAffine_14 (e' b) := fun b => AddMonoidHom.mem_range.1
    (tMemZMod τ μ hμ φ hasCompactSupportInProof_6 hkerImpl _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M hMatrixIdentity_25 using hrange
  have hAddEqBy_19 : ∀ b c, M (b + c) = M b + M c := fun b c =>
    injectiveInProof_268 (by rw [map_add, hMatrixIdentity_25, hMatrixIdentity_25, hMatrixIdentity_25, map_add, map_add])
  have hLe_76 : Function.Injective M := fun b c h => heImpl.1 (hInjectiveEqWeierstrassCurve (by rw [← hMatrixIdentity_25, ← hMatrixIdentity_25, h]))
  let naturalInProof_65 : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M hAddEqBy_19
  have hMb : Function.Bijective naturalInProof_65 := ⟨hLe_76, Finite.injective_iff_surjective.1 hLe_76⟩
  let linearEquivOfLinearMap_2 := AddEquiv.ofBijective naturalInProof_65 hMb
  let e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W := e'.comp linearEquivOfLinearMap_2.symm.toAddMonoidHom
  have hAlgebraMapEqMulPow : ∀ a, weierstrassCurveAffine_14 (e a) = ψ a := by
    intro a
    change weierstrassCurveAffine_14 (e' (linearEquivOfLinearMap_2.symm a)) = ψ a
    rw [← hMatrixIdentity_25]
    congr 1
    exact linearEquivOfLinearMap_2.apply_symm_apply a
  have he : InjectiveRangeCondition W p e := by
    refine ⟨heImpl.1.comp linearEquivOfLinearMap_2.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := heImpl.2 T hT
    exact ⟨linearEquivOfLinearMap_2 b, by change e' (linearEquivOfLinearMap_2.symm (linearEquivOfLinearMap_2 b)) = e' b; rw [linearEquivOfLinearMap_2.symm_apply_apply]⟩
  have finsuppSingle_54 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (injectiveInProof_268 (h.trans (map_zero ψ).symm))
  have hIntermediateFieldMembership : ∀ a : Fin 2 → ZMod p, a ≠ 0 → elimCexp τ μ a ∉ L.lattice := fun a ha h =>
    ha ((elimCexpIff τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (elimCexp τ μ a) ≠ 0 := by
    intro a ha h0
    have hMulMemLattice_2 := mulMemLattice _ L hL φ hkerImpl hx _ (hIntermediateFieldMembership a ha) h0
    apply ha (h2 a (injectiveInProof_268 _))
    rw [map_add, map_zero]
    change φ (elimCexp τ μ a) + φ (elimCexp τ μ a) = 0
    rw [← map_add, ← two_mul, hkerImpl]
    exact hMulMemLattice_2
  have hXRepEqHahnSeries : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (elimCexp τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (hIntermediateFieldMembership a ha)
  have hClosedBallEqBy : ∀ L' : PeriodPair, L'.ω₁ = 2 * π / μ * τ → L'.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) =
        L'.weierstrassP (elimCexp_2 L' p a) - ι (algebraMap F (AlgebraicClosure F) W.b₂) / 12 := by
    intro L' h1 h2 a ha
    have hlength : L' = L := by
      obtain ⟨w1Impl, w2Impl, hi⟩ := L'
      simp only at h1 h2
      subst h1 h2
      rw [hLdef, ModelSubmoduleCondition.addSubgroupInProof_20, PeriodPair.mk.injEq]
      constructor <;> ring
    have hSingleIdentityDivisibility : e a ≠ 0 := fun h => ha (he.1 (h.trans (map_zero e).symm))
    have h3 := weierstrassCurveAffine powMembershipPowMemMem (e a) hSingleIdentityDivisibility
    have h4 : elimCexp_2 L p a = elimCexp τ μ a := by
      rw [elimCexp_2, elimCexp, hLdef, ModelSubmoduleCondition.addSubgroupInProof_20]
      ring
    rw [hlength, h4]
    change powMembershipPowMemMem ((e a).xRep 0) = _
    rw [← h3, hAlgebraMapEqMulPow, hXRepEqHahnSeries a ha]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    rfl
  refine ⟨e, f, ζ, he, fun x => by rw [hLocalizationAwayEqIdeal, stdAddCharInProof_13], hStdAddChar, fun σ => ?_, hClosedBallEqBy⟩
  obtain ⟨σ', hσ'⟩ := SpaceAnalyticAtCondition.existsRangeRestrictFieldEquivField ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, hLatticeIdentity⟩ := tNeZMod (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := existsResidualByPowSpecialLinear naturalInProof_50 k continuousLinearMapInProof hg3 hc3 decayLog stdAddCharInProof_11 complexInProof_9 zMod_280 integerInProof_36 qExpansionInProof_2 σ' t ht hLatticeIdentity ofNatCond dvdRflAlg τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => residualByPow t a ᵥ* G.1) fun a b => by rw [residualByPowIdentity, Matrix.add_vecMul]
  have coeffInProof_62 : Function.Injective A := fun a b h =>
    (zMod_109 t ht).injective (injectiveInProof_45 G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, weierstrassCurveAffine_14 (pointsAlgebraicClosure W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (weierstrassCurveAffine_14 P) := by
    intro P
    have hc : powMembershipPowMemMem.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp powMembershipPowMemMem := by
      ext y
      exact (hσ' y).symm
    simp only [pointsAlgebraicClosure, weierstrassCurveAffine_14, WeierstrassCurve.Affine.Point.map_map, hc]
  have hLtInProof_10 : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (coeffInProof_62 (h.trans (map_zero A).symm))
    apply pIdentity_13
    · exact fun h => finsuppSingle_54 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact finsuppSingle_54 _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [weierstrassCurveAffine σA _ (finsuppSingle_54 a ha), hXRepEqHahnSeries a ha, hXRepEqHahnSeries _ hAa]
    obtain ⟨r1, -⟩ := addSubgroupEqDecayLog τ μ hμ continuousLinearMapInProof hg3 decayLog stdAddCharInProof_11 a (hIntermediateFieldMembership a ha) (hd a ha)
    obtain ⟨r2, n2Impl⟩ := addSubgroupEqDecayLog τ μ hμ continuousLinearMapInProof hg3 decayLog stdAddCharInProof_11 (A a) (hIntermediateFieldMembership _ hAa) (hd _ hAa)
    have hnA : residualByPow t (-a) ᵥ* G.1 = -A a := by
      rw [residualByPowEqLinearMap, Matrix.neg_vecMul]
      rfl
    have e3Impl : σ' (μ ^ 3 * continuousLinearMapInProof (-a) τ) = μ ^ 3 * continuousLinearMapInProof (-A a) τ := by rw [h3, hnA]
    have e5 : σ' (μ ^ 5 * decayLog (-a) τ) = μ ^ 5 * decayLog (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (elimCexp τ μ a)) = L.weierstrassP (elimCexp τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, e3Impl, map_mul, map_neg, map_pow, map_natCast, e5] at this
      exact mul_right_cancel₀ n2Impl (this.trans r2.symm)
    change σ' (L.weierstrassP (elimCexp τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (elimCexp τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have hInjectiveIdentity_11 : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', hStdAddChar, hLatticeIdentity, map_pow, hStdAddChar, zModIdentity_95])
  have hfunImpl : (fun y => ι (f y)) = fun y => μ ^ k * zMod_280 y τ := funext hLocalizationAwayEqIdeal
  rcases pushNotEq ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (injectiveInProof_268.comp coeffInProof_62) h2
      hLtInProof_10 with hpos | hneg
  · refine ⟨t, G, hInjectiveIdentity_11, fun a => hInjectiveEqWeierstrassCurve ?_, fun x => ?_⟩
    · rw [hcomm, hAlgebraMapEqMulPow, hAlgebraMapEqMulPow]
      exact hpos a
    · rw [← hσ', hLocalizationAwayEqIdeal, hθ x, hfunImpl, zModIdentity_148 argumentInProof_28 n s k κ ρ hp hT hκ hρ zMod_280 stdAddCharInProof_13 x γ τ μ]
  · have hSpecialLinearGroupIdentity : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, hInjectiveIdentity_11, fun a => hInjectiveEqWeierstrassCurve ?_, fun x => ?_⟩
    · rw [hcomm, hAlgebraMapEqMulPow, hAlgebraMapEqMulPow]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (residualByPow t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(residualByPow t a ᵥ* G.1) = residualByPow t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', hLocalizationAwayEqIdeal, hθ x, ← modularFormSLSlashApplyEq _ k hEvenEqBy γ, hfunImpl,
        zModIdentity_148 argumentInProof_28 n s k κ ρ hp hT hκ hρ zMod_280 stdAddCharInProof_13 x (-γ) τ μ, hSpecialLinearGroupIdentity]

end Corollaries
