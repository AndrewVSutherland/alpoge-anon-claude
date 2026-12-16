module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition
public import P.SerreUniformityBounds.WeilRepresentationForms.XMemAlgebraMap
public import P.SerreUniformityBounds.WeilRepresentationForms.AddSubgroup
public import P.SerreUniformityBounds.WeilRepresentationForms.DualEqC
public import P.SerreUniformityBounds.WeilRepresentationForms.ToGLSpecialLinearGroup

@[expose] public section

namespace Corollaries.CorollariesCondition_18

open AbcStatement UpperHalfPlane Matrix CongruenceSubgroup
open _root_.Corollaries.CorollariesCondition_18.TorsionImpl
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def residualByPow (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

lemma residualByPowIdentity (t : ZMod p) (a b : Fin 2 → ZMod p) : residualByPow t (a + b) = residualByPow t a + residualByPow t b := by
  funext i
  fin_cases i <;> simp [residualByPow, mul_add]

lemma residualByPowEqLinearMap (t : ZMod p) (a : Fin 2 → ZMod p) : residualByPow t (-a) = -residualByPow t a := by
  funext i
  fin_cases i <;> simp [residualByPow]

def zMod_109 (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := residualByPow t
  invFun := residualByPow t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [residualByPow, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [residualByPow, mul_inv_cancel_left₀ ht]

lemma tNeZMod (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hζ : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    have := ZMod.stdAddChar_coe (N := p) 1
    simpa using this
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
    rw [hζ]
    exact Complex.isPrimitiveRoot_exp p hp0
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

lemma zModIdentity_95 (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma specialLinearGroupCastRingHom (hMod : PrimeZModCondition_6) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : CorollariesCondition_3 p n s k)
    (hκ : ZMODIsCoprimeCondition n κ) (hρ : SubringZModCondition ρ) (zMod_280 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (stdAddCharInProof_13 : ∀ x, ⇑(zMod_280 x) = fun τ => dualInProof κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) :
    (zMod_280 x : ℍ → ℂ) ∣[(k : ℤ)] γ = ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (x i) (y i)) • (zMod_280 y : ℍ → ℂ) := by
  funext τ
  rw [stdAddCharInProof_13, (hMod p n s k κ ρ hp hT hκ hρ).1 γ τ x, zMod_13, Finset.sum_apply]
  simp [stdAddCharInProof_13]

lemma zModIdentity_148 (hMod : PrimeZModCondition_6) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : CorollariesCondition_3 p n s k)
    (hκ : ZMODIsCoprimeCondition n κ) (hρ : SubringZModCondition ρ) (zMod_280 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (stdAddCharInProof_13 : ∀ x, ⇑(zMod_280 x) = fun τ => dualInProof κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) (τ : ℍ)
    (μ : ℂ) :
    μ ^ k * ((zMod_280 x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ = zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun y => μ ^ k * zMod_280 y τ) x := by
  rw [specialLinearGroupCastRingHom hMod n s k κ ρ hp hT hκ hρ zMod_280 stdAddCharInProof_13 x γ, zMod_13, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma existsResidualByPowSpecialLinear (naturalInProof_50 : ModularFormGammaCondition) (k : ℕ) (continuousLinearMapInProof : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * continuousLinearMapInProof a τ = imageSubsetLhs 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (continuousLinearMapInProof a)).coeff m) = (qExpansion p (continuousLinearMapInProof ![a 0, t * a 1])).coeff m)
    (decayLog : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (stdAddCharInProof_11 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * decayLog a τ = imageSubsetLhs 5 a τ)
    (complexInProof_9 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (decayLog a)).coeff m) = (qExpansion p (decayLog ![a 0, t * a 1])).coeff m)
    (zMod_280 : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (integerInProof_36 : ∀ x (γ : SL(2, ℤ)), (zMod_280 x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (zMod_280 y : ℍ → ℂ)))
    (qExpansionInProof_2 : ∀ x m, ∃ c : ℤ, (qExpansion p (zMod_280 x)).coeff m = c)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0) (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : ModularFormCondition c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (h6Impl : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * continuousLinearMapInProof b τ) =
        μ ^ 3 * continuousLinearMapInProof (residualByPow t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      (∀ b, σ (μ ^ 5 * decayLog b τ) =
        μ ^ 5 * decayLog (residualByPow t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ x, σ (μ ^ k * zMod_280 x τ) = μ ^ k * ((zMod_280 x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p) → ℕ :=
    Sum.elim (fun _ => 3) (Sum.elim (fun _ => 5) fun _ => k)
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => continuousLinearMapInProof a
    | .inr (.inl a) => decayLog a
    | .inr (.inr x) => zMod_280 x
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p)) :=
    Equiv.sumCongr (zMod_109 t ht) (Equiv.sumCongr (zMod_109 t ht) (Equiv.refl _))
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := naturalInProof_50 p _ wt G σ u hp1 (by rintro (a | a | x) <;> rfl) (by
    rintro (a | a | x) γ
    · refine Submodule.subset_span ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1),
        rfl, ?_⟩
      exact specialLinearGroupIdentity_3 3 continuousLinearMapInProof hg3 a γ
    · refine Submodule.subset_span ⟨.inr (.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)),
        rfl, ?_⟩
      exact specialLinearGroupIdentity_3 5 decayLog stdAddCharInProof_11 a γ
    · refine Submodule.span_mono ?_ (integerInProof_36 x γ)
      rintro _ ⟨y, rfl⟩
      exact ⟨.inr (.inr y), rfl, rfl⟩) (by
    rintro (a | a | x) m
    · exact hc3 σ t hζ a m
    · exact complexInProof_9 σ t hζ a m
    · obtain ⟨c, hc⟩ := qExpansionInProof_2 x m
      change σ ((qExpansion p (zMod_280 x)).coeff m) = (qExpansion p (zMod_280 x)).coeff m
      rw [hc, map_intCast]) c₄ c₆ τ τ μ μ hM (by rw [h4, h6Impl]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_, fun x => hγ (.inr (.inr x))⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (specialLinearGroupIdentity_3 3 continuousLinearMapInProof hg3 (residualByPow t b) γ))
  · exact (hγ (.inr (.inl b))).trans
      (congrArg (fun f => μ ^ 5 * f τ) (specialLinearGroupIdentity_3 5 decayLog stdAddCharInProof_11 (residualByPow t b) γ))

lemma addSubgroupEqDecayLog (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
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

lemma weierstrassCurveAffine {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

lemma pIdentity_13 {K : Type*} [Field K] {W : WeierstrassCurve K} (P Q : W.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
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

end Corollaries.CorollariesCondition_18

namespace Corollaries

open CorollariesCondition_18 CorollariesCondition_18.TorsionImpl UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

theorem evenZMod : CorollariesCondition_18 := by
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
  refine ⟨e, f, ζ, he, fun x => by rw [hLocalizationAwayEqIdeal, stdAddCharInProof_13], hStdAddChar, fun σ => ?_⟩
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
