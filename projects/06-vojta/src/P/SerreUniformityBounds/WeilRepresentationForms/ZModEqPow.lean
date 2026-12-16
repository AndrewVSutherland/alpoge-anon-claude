module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariants2
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariants
public import P.SerreUniformityBounds.WeilRepresentationForms.ModularGroupExistsSmulMemFd
public import P.SerreUniformityBounds.WeilRepresentationForms.XMemAlgebraMap
public import P.SerreUniformityBounds.WeilRepresentationForms.AddSubgroup
public import P.SerreUniformityBounds.WeilRepresentationForms.ToGLSpecialLinearGroup

@[expose] public section

namespace Corollaries

open Matrix
open scoped MatrixGroups

namespace ValOneEqOneModTwistTheory

open AbcStatement UpperHalfPlane CongruenceSubgroup
open Corollaries.CorollariesCondition_18 Corollaries.CorollariesCondition_18.TorsionImpl
open scoped ModularForm

section Twist

variable {p : ℕ} [Fact p.Prime]

open Classical in
private def residualByPow (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

open Classical in
private lemma residualByPowIdentity (t : ZMod p) (a b : Fin 2 → ZMod p) :
    residualByPow t (a + b) = residualByPow t a + residualByPow t b := by
  funext i
  fin_cases i <;> simp [residualByPow, mul_add]

open Classical in
private lemma residualByPowEqLinearMap (t : ZMod p) (a : Fin 2 → ZMod p) : residualByPow t (-a) = -residualByPow t a := by
  funext i
  fin_cases i <;> simp [residualByPow]

open Classical in
private def zMod_109 (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := residualByPow t
  invFun := residualByPow t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [residualByPow, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [residualByPow, mul_inv_cancel_left₀ ht]

open Classical in
private lemma isPrimitiveRootZMod :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp,
    Nat.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (by omega)

open Classical in
private lemma tNeZMod (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p :=
    isPrimitiveRootZMod
  have hpowImpl : σ (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one hpowImpl
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · intro h0
    have hi0Impl : i = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 hi
    subst hi0Impl
    have : σ (ZMod.stdAddChar (1 : ZMod p)) = σ 1 := by rw [← hi', pow_zero, map_one]
    have h1 := σ.injective this
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hp1 : p ∣ 1 := this.1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  · rw [← hi', ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

open Classical in
private lemma zModIdentity_95 (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

open Classical in
private lemma residualByPowEqDecayLog (naturalInProof_50 : ModularFormGammaCondition) (continuousLinearMapInProof : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * continuousLinearMapInProof a τ = imageSubsetLhs 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (continuousLinearMapInProof a)).coeff m) = (qExpansion p (continuousLinearMapInProof ![a 0, t * a 1])).coeff m)
    (decayLog : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (stdAddCharInProof_11 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * decayLog a τ = imageSubsetLhs 5 a τ)
    (complexInProof_9 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (decayLog a)).coeff m) = (qExpansion p (decayLog ![a 0, t * a 1])).coeff m)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0)
    (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : ModularFormCondition c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (h6Impl : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * continuousLinearMapInProof b τ) =
        μ ^ 3 * continuousLinearMapInProof (residualByPow t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ b, σ (μ ^ 5 * decayLog b τ) =
        μ ^ 5 * decayLog (residualByPow t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) → ℕ := Sum.elim (fun _ => 3) fun _ => 5
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => continuousLinearMapInProof a
    | .inr a => decayLog a
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p)) :=
    Equiv.sumCongr (zMod_109 t ht) (zMod_109 t ht)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := naturalInProof_50 p _ wt G σ u hp1 (by rintro (a | a) <;> rfl) (by
    rintro (a | a) γ
    · refine Submodule.subset_span
        ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact specialLinearGroupIdentity_3 3 continuousLinearMapInProof hg3 a γ
    · refine Submodule.subset_span
        ⟨.inr (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact specialLinearGroupIdentity_3 5 decayLog stdAddCharInProof_11 a γ) (by
    rintro (a | a) m
    · exact hc3 σ t hζ a m
    · exact complexInProof_9 σ t hζ a m) c₄ c₆ τ τ μ μ hM (by rw [h4, h6Impl]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (specialLinearGroupIdentity_3 3 continuousLinearMapInProof hg3 (residualByPow t b) γ))
  · exact (hγ (.inr b)).trans
      (congrArg (fun f => μ ^ 5 * f τ) (specialLinearGroupIdentity_3 5 decayLog stdAddCharInProof_11 (residualByPow t b) γ))

open Classical in
private lemma addSubgroupEqDecayLog (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (continuousLinearMapInProof : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * continuousLinearMapInProof a τ = imageSubsetLhs 3 a τ)
    (decayLog : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (stdAddCharInProof_11 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * decayLog a τ = imageSubsetLhs 5 a τ) (a : Fin 2 → ZMod p)
    (hz : elimCexp τ μ a ∉ (ModelSubmoduleCondition.addSubgroupInProof_20 τ μ hμ).lattice)
    (hd : (ModelSubmoduleCondition.addSubgroupInProof_20 τ μ hμ).derivWeierstrassP (elimCexp τ μ a) ≠ 0) :
    (ModelSubmoduleCondition.addSubgroupInProof_20 τ μ hμ).weierstrassP (elimCexp τ μ a) * (μ ^ 3 * continuousLinearMapInProof (-a) τ) =
      -(p : ℂ) ^ 2 * (μ ^ 5 * decayLog (-a) τ) ∧ μ ^ 3 * continuousLinearMapInProof (-a) τ ≠ 0 := by
  set L := ModelSubmoduleCondition.addSubgroupInProof_20 τ μ hμ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : ∀ (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k),
      (∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = imageSubsetLhs k a τ) →
      L.sumInvPow (elimCexp τ μ a) k = (μ * p * Complex.I) ^ k * g (-a) τ := by
    intro k g hg
    rw [elimCexp, ModelSubmoduleCondition.zModEqEisensteinSeries]
    change (μ * p / (2 * Real.pi)) ^ k * imageSubsetLhs k (-a) τ = _
    rw [← hg, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hrel := ModelSubmoduleCondition.sumInvPowIdentity L _ hz hd
  have frameInProof_2 : L.sumInvPow (elimCexp τ μ a) 3 ≠ 0 := by
    intro h0
    apply hd
    rw [ModelSubmoduleCondition.sumInvPowIdentity_2, h0, mul_zero]
  have powIdentity_9 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have hCircleIntegrableIdentity_3 : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, Complex.I_sq]
    ring
  rw [hS 3 continuousLinearMapInProof hg3, hS 5 decayLog stdAddCharInProof_11] at hrel
  rw [hS 3 continuousLinearMapInProof hg3] at frameInProof_2
  simp only [mul_pow, powIdentity_9, hCircleIntegrableIdentity_3] at hrel frameInProof_2
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 3 hp))
    linear_combination hrel
  · intro h0
    apply frameInProof_2
    linear_combination (-(p : ℂ) ^ 3 * Complex.I) * h0

end Twist

open Classical in
private lemma weierstrassCurveAffine {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
private lemma pIdentity_13 {K : Type*} [Field K] {W : WeierstrassCurve K}
    (P Q : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hxy =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' hxy' =>
      have hx : x = x' := h
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        subst hy
        rfl

open Classical in
private theorem zModIdentity_250 (naturalInProof_50 : ModularFormGammaCondition) (stdAddCharInProof_10 : PrimeZModCondition_11)
    (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (hx'UInProof : FInProof_2) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ)
    (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (hM : ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ) :
    ∃ (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (ζ : AlgebraicClosure F),
      InjectiveRangeCondition W p e ∧ ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p)
        (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
          ∀ a, pointsAlgebraicClosure W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  have hμ : μ ≠ 0 := hM.1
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
  set ofNatCond := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set dvdRflAlg := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine SpaceAnalyticAtCondition.xMemAlgebraMap ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := tNeZMod (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, hStdAddChar⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let powMembershipPowMemMem : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := ModelSubmoduleCondition.addSubgroupInProof_20 τ μ hμ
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
  have finsuppSingle_54 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h =>
    ha (injectiveInProof_268 (h.trans (map_zero ψ).symm))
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
  refine ⟨e, ζ, he, hStdAddChar, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := SpaceAnalyticAtCondition.existsRangeRestrictFieldEquivField ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, hLatticeIdentity⟩ := tNeZMod (p := p) σ'
  obtain ⟨γ, h3, h5⟩ := residualByPowEqDecayLog naturalInProof_50 continuousLinearMapInProof hg3 hc3 decayLog stdAddCharInProof_11 complexInProof_9 σ' t ht hLatticeIdentity ofNatCond dvdRflAlg τ μ hM
    (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => residualByPow t a ᵥ* G.1) fun a b => by rw [residualByPowIdentity, Matrix.add_vecMul]
  have coeffInProof_62 : Function.Injective A := fun a b h =>
    (zMod_109 t ht).injective (injectiveInProof_45 G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, weierstrassCurveAffine_14 (pointsAlgebraicClosure W σ P) =
      WeierstrassCurve.Affine.Point.map (W' := W) σA (weierstrassCurveAffine_14 P) := by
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
    · exact fun h =>
        finsuppSingle_54 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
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
    have key : σ' (L.weierstrassP (elimCexp τ μ a)) =
        L.weierstrassP (elimCexp τ μ (A a)) := by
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
  rcases pushNotEq ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A)
      (injectiveInProof_268.comp coeffInProof_62) h2 hLtInProof_10 with hpos | hneg
  · refine ⟨t, G, hInjectiveIdentity_11, fun a => hInjectiveEqWeierstrassCurve ?_⟩
    rw [hcomm, hAlgebraMapEqMulPow, hAlgebraMapEqMulPow]
    exact hpos a
  · refine ⟨t, -G, hInjectiveIdentity_11, fun a => hInjectiveEqWeierstrassCurve ?_⟩
    rw [hcomm, hAlgebraMapEqMulPow, hAlgebraMapEqMulPow]
    refine (hneg a).trans ?_
    change -ψ (A a) = ψ (residualByPow t a ᵥ* (-G).1)
    rw [← map_neg]
    congr 1
    change -(residualByPow t a ᵥ* G.1) = residualByPow t a ᵥ* (-G).1
    rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]

end ValOneEqOneModTwistTheory

open Classical in
theorem zModEqPow_2 (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (hx'UInProof : FInProof_2)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p) :
    ∃ (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (ζ : AlgebraicClosure F),
      InjectiveRangeCondition W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
        σ ζ = ζ ^ t.val ∧ ∀ a, pointsAlgebraicClosure W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let := φ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have h0 : ι (algebraMap F _ (1728 * W.Δ)) = 0 := by
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    have h1 : (1728 : F) * W.Δ = 0 := (map_eq_zero _).1 ((map_eq_zero ι).1 h0)
    exact hΔ ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, hMulEqBy_85, -⟩ := modularGroupExistsSmulMemFd _ _ hc
  obtain ⟨e, ζ, he, hζ, hσ⟩ := ValOneEqOneModTwistTheory.zModIdentity_250 arithmeticVariants_7 arithmeticVariants_8
    stdAddCharInProof_12 hx'UInProof F W p ι τ μ hΔ hp hMulEqBy_85
  refine ⟨e, ζ, he, IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective, hσ⟩
  rw [hζ]
  exact ValOneEqOneModTwistTheory.isPrimitiveRootZMod

end Corollaries
