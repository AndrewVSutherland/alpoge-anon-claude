import P.ExplicitAbelianVarieties.ThetaHeightBounds.RangeGtIcc
import P.ExplicitAbelianVarieties.Polarizations.Cover

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : UniformlyEncardCondition g q C ⊥} {ψ : Fin m →
    FinInProof (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def isThetaInProof (F G : FinInProof (Fin g) → ℂ) (x : FinInProof (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem expNatMulSmulAddEq (F G : FinInProof (Fin g) → ℂ) (w : FinInProof (Fin g)) :
    expDifferentiable 1 ((2 : ℝ) • w) (isThetaInProof F G) = isThetaInProof (expDifferentiable 1 w F)
      (expDifferentiable 1 w G) := by
  funext x
  have e : expInProof_3 ((1 : ℝ) * explicitBounds ((2 : ℝ) • w) x) = expInProof_3 ((1 : ℝ) * explicitBounds w
    ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [expInProof_3, expInProof_3, ← Complex.exp_nat_mul, explicitBoundsIdentity, explicitBoundsIdentity_2]
    congr 1
    push_cast
    ring
  simp only [expDifferentiable, isThetaInProof, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem powIdentity_280 (a b : ℂ) (F G : FinInProof (Fin g) → ℂ) :
    isThetaInProof (a • F) (b • G) = (a * b ^ 3) • isThetaInProof F G := by
  funext x
  simp only [isThetaInProof, Pi.smul_apply, smul_eq_mul]
  ring

private theorem funPropSmulFstGt {F : FinInProof (Fin g) → ℂ} (hF : DifferentiableExpCondition Ω 1 F) :
    DifferentiableExpCondition Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, explicitBoundsIdentity_4, smulFstSmulSndEq_2, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem hfMulApply {k k' : ℝ} {F G : FinInProof (Fin g) → ℂ} (hF : DifferentiableExpCondition Ω k F)
    (hG : DifferentiableExpCondition Ω k' G) :
    DifferentiableExpCondition Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, expIdentity_4]
  ring

private theorem intermediateFieldNeZero_9 (h : IsSymmPosDefCondition Ω) (p u : FinInProof (Fin g)) :
    DifferentiableExpCondition Ω 1 (isThetaInProof (expDifferentiable 1 p (expInProof_6 Ω))
    (expDifferentiable 1 u (expInProof_6 Ω))) ∧
    isThetaInProof (expDifferentiable 1 p (expInProof_6 Ω)) (expDifferentiable 1 u (expInProof_6 Ω)) ≠ 0 := by
  have differentiableAtGtTop (t) := funPropSmulFstGt (h.isOpenUnivDifferentiableOnConst.expDifferentiable h t)
  have ne (t) : (fun x => expDifferentiable 1 t (expInProof_6 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 :=
    fun z => h.valueNeZero_35 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, expDifferentiable, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (expNeZero _))
  have h₂ := hfMulApply (differentiableAtGtTop u) (differentiableAtGtTop u)
  have h₃ := hfMulApply h₂ (differentiableAtGtTop u)
  have e : isThetaInProof (expDifferentiable 1 p (expInProof_6 Ω)) (expDifferentiable 1 u (expInProof_6 Ω)) = _ *
    (_ * _ * _) := funext fun x =>
    congrArg (expDifferentiable 1 p (expInProof_6 Ω) ((2 : ℝ)⁻¹ • x) * ·)
      (pow_three' (expDifferentiable 1 u (expInProof_6 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by
    simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num]
      using hfMulApply (differentiableAtGtTop p) h₃,
    (differentiableAtGtTop p).valueNeZero_20 h h₃ (ne p) (h₂.valueNeZero_20 h (differentiableAtGtTop u) ((differentiableAtGtTop u).valueNeZero_20 h (differentiableAtGtTop u) (ne u)
      (ne u)) (ne u))⟩

private theorem mulIdentity_1495 (h : IsSymmPosDefCondition Ω) (l)
    (p : FinInProof (Fin g)) :
    expDifferentiable 1 (explicitBounds_2 l) (expDifferentiable 1 p (expInProof_6 Ω)) =
    (expInProof_3 (2 * explicitBounds p (explicitBounds_2 l)) * expInProof_3 (l.1 ⬝ᵥ l.2 : ℤ)) • expDifferentiable 1 p
      (expInProof_6 Ω) := by
  have e := expIdentity_14 1 p (explicitBounds_2 l) (expInProof_6 Ω)
  rw [h.expDifferentiableEqPow, expDifferentiableIdentity,
    ← expEqPow] at e
  rw [mul_smul, e, expIdentity_14, add_comm p, smul_smul, ← expIdentity_4,
    dotProductCommEq (explicitBounds_2 l)]
  congr 2
  push_cast
  ring

private theorem submoduleMembership_181 (h : IsSymmPosDefCondition Ω) (t : FinInProof (Fin g)) :
    expDifferentiable 1 t (expInProof_6 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    isThetaInProof (expDifferentiable 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • explicitBounds_2 l) (expInProof_6 Ω))
      (expDifferentiable 1 ((4 : ℝ)⁻¹ • explicitBounds_2 l) (expInProof_6 Ω))) := by
  obtain ⟨differentiableAtGtTop, ne⟩ := intermediateFieldNeZero_9 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using submoduleEqExpDifferentiable (m := 2) h even_two differentiableAtGtTop fun l => by
    rw [Nat.cast_ofNat, expNatMulSmulAddEq, mulIdentity_1495 h,
      mulIdentity_1495 h, powIdentity_280, pow_three',
      explicitBoundsIdentity,
      explicitBoundsIdentity]
    simp only [← expIdentity_4]
    rw [expIdentity_9 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), expEqOne, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((submoduleEqCard (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (expDifferentiable 1 (t - explicitBounds_4 b)) (hc b)
  rw [expDifferentiableIdentity, expIdentity_14, sub_add_cancel, smul_smul,
    ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (expNeZero _)), submoduleInProof_135, expDifferentiableIdentity_2] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - explicitBounds_4 b + explicitBounds_2 (valuationInteger d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t +
    (4 : ℝ)⁻¹ • explicitBounds_2 ((2 : ℤ) • valuationInteger d + (-1 : ℤ) • valuationInteger b)) := by
    rw [addIdentity_14, explicitBoundsEq, explicitBoundsEq,
      valuationIntegerIdentity]
    push_cast
    module
  rw [expExpDifferentiable, expDifferentiableIdentity, expDifferentiableIdentity,
    expIdentity_14, w, expNatMulSmulAddEq, expIdentity_14,
    expIdentity_14, powIdentity_280]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • valuationInteger d + (-1 : ℤ) • valuationInteger b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem aevalModularForm (Q : MvPolynomial (Fin m) ℂ) (x : FinInProof (Fin g)) :
    aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.powMemHomogeneousSubmodule (s : X.IsThetaGenEvalIdentityActionData ψ) (j : ℕ)
    {t : FinInProof (Fin g)}
    (ht : DetIdentityCondition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) :
      (fun x => expDifferentiable 1 t (expInProof_6 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.isOfFinOrderEqIntermediateField_3 ht
    have : (fun x => expDifferentiable 1 t (expInProof_6 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i,
      isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x =>
      (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_
        (submoduleMembership_181 X.pNeEval t)
    rintro _ ⟨l, rfl⟩
    have dual : DetIdentityCondition X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • explicitBounds_2 l) :=
      fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [explicitBoundsIdentity, explicitBoundsIdentity, explicitBoundsIdentity,
        subIdentity_5]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • explicitBounds_2 l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [isThetaInProof, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.isHomogeneousEqEval_7 (s : X.IsThetaGenEvalIdentityActionData ψ) (j : ℕ) {F : FinInProof (Fin g) →
    ℂ} (differentiableAtGtTop : DifferentiableExpCondition X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → expDifferentiable 1 ((16 * 2 ^ j) • l) F = F) :
      ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : FinInProof (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, mvPowerSeriesPderiv, -, hY⟩ := X.algebraMapDistinct_5 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := keyIntermediateField _ _ _ _ Y F ⟨mvPowerSeriesPderiv ▸ differentiableAtGtTop, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ :=
    (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold UniformlyEncardCondition.evalIdentity_10
      split_ifs with d
      · rw [mvPowerSeriesPderiv]
        refine s.powMemHomogeneousSubmodule j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, explicitBoundsIdentity, explicitBoundsIdentity_2]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← aevalModularForm]; exact (congrFun e x).symm⟩

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.mvPolynomialIdentity_59 (s : X.IsThetaGenEvalIdentityActionData ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.isHomogeneousEqEval_7 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : SubgroupRingAutCoverCoverData g q m C Γ} {Y' : SubgroupRingAutCoverCoverData g q m' C' Γ}

private theorem castSmulEqNsmulMulAssocEq {Ω : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    (β : FactorialCarrier (Fin g) 2) (l) :
    expDifferentiable 1 (16 • explicitBounds_2 l) (expDifferentiable 1 (explicitBounds_4 β)
      (expInProof_6 Ω)) = expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := existsValuationIntegerSmulInvSmul β
  have e : 16 • explicitBounds_2 l = explicitBounds_2 ((16 : ℤ) • l) := by
    rw [explicitBoundsEq, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [expDifferentiable, e, expDifferentiableEqExp mvPowerSeriesPderiv, ← expEqPow,
    ← expIdentity_4, ← expIdentity_4, ← mul_assoc, ← expIdentity_4, ← explicitBoundsIdentity,
    show (2 : ℝ) • explicitBounds_4 β = explicitBounds_2 w from hw,
      subIdentity_5]
  refine (congrArg (· * _)
    ((expIdentity_9 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans
    expEqOne)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem SubgroupRingAutCoverCoverData.LinearMatrixCoverCoverData.existsNeIffEvenTwo {U W : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)}
    (h : Y.LinearMatrixCoverCoverData Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (linear : ∀ a,
      explicitBounds_3 Ω (W a) = T *ᵥ explicitBounds_3 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = explicitBounds_2 l) {j : ℕ}
    (form : ∀ a b, explicitBounds (U a) (U b) + explicitBounds (W a) (W b) = 4 ^ j * explicitBounds
      a b) :
    ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' (4 ^ j) (Y.evalDistinctEqComapSubmodule Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (valuationIdentityNeZero mvPowerSeriesPderiv even_two two_ne_zero 0)
  rw [valuationIdentityIdentity_8 mvPowerSeriesPderiv] at hβ
  replace hβ : expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have sumIdentity_21 (a b) :
    explicitBounds (r • U a) (r • U b) + explicitBounds (r • W a)
    (r • W b) = explicitBounds a b := by
    simp only [explicitBoundsIdentity, explicitBoundsIdentity_2, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : FinInProof (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 Ω)
        (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.evalIffGtMul.isHomogeneousEqEval_7 j (F := fun x =>
      Y'.ψ i (r • U x) * expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 Ω)
        (r • W x)) ?_ fun l hl => ?_
    · have differentiableAtGtTop := DifferentiableExpCondition.inlMemInr (k := 1) Y.cover.pNeEval (W := ![Y'.cover.Ω,
        Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 Ω)])
          (Fin.forall_fin_two.2 ⟨Y'.cover.pNeEval, mvPowerSeriesPderiv⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.evalIffGtMul.isTheta i).1,
          mvPowerSeriesPderiv.isOpenUnivDifferentiableOnConst.expDifferentiable mvPowerSeriesPderiv _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [smulFstSmulSndEq_2, linear', smul_mulVec],
          fun a => by simp [smulFstSmulSndEq_2, linear, smul_mulVec]⟩)
        fun a b => by simpa using sumIdentity_21 a b
      simpa using differentiableAtGtTop
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.evalIffGtMul.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (castSmulEqNsmulMulAssocEq mvPowerSeriesPderiv β l') (r • W x)
      rw [← p, ← p', expDifferentiable, ThetaFunctions.expDifferentiable.eq_1 1 (16 • U l),
        ThetaFunctions.expDifferentiable.eq_1 1 (16 • explicitBounds_2 l'), ← sumIdentity_21, map_add, map_add,
        smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, expIdentity_4]
      ring
  choose Q hQ value using key
  have value' (a i) :
    eval (Y.valueIdentity a) (Q i) = expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 Ω)
    (W (16 • a)) * Y'.valueIdentity (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U,
      mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.valueIdentityNeZero (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := coverIffValueIdentity.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := coverIffValueIdentity.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (expDifferentiable 1 (explicitBounds_4 β) (expInProof_6 Ω) (W (16 • b)) * c'),
      fun i => ?_⟩
    rw [show Y.valueIdentity a = fun i => c * Y.valueIdentity b i from funext hc,
      mvPolynomialIdentity_21 (hQ i),
      value', hc']
    ring

end ExplicitAbelianVarieties

end
