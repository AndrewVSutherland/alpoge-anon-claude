import P.ExplicitAbelianVarieties.Polarizations.IffLinearIndependentSubmodule
import P.ExplicitAbelianVarieties.ThetaHeightBounds.MatrixEqLinearMap
import P.ExplicitAbelianVarieties.ThetaHeightBounds.AddSubgroupDistinct

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)} {T : FinInProof (Fin c) →ₗ[ℝ] FinInProof
    (Fin g)} {Λ : AddSubgroup (FinInProof (Fin g))}

private theorem differentiableInProof_6 (h : IsSymmPosDefCondition Ω) (N : ℕ) :
    Differentiable ℂ (expInProof_24 N Ω) :=
  differentiableOn_univ.1 (analyticOnNhdGt_3 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem powIdentity_1172 (t x y : ℂ) (m : ℕ) :
    expInProof_3 t * x * (expInProof_3 t * y) ^ m = expInProof_3 ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, expIdentity_4, one_mul, expInProof_3, expInProof_3, ← Complex.exp_nat_mul,
    mul_left_comm (m : ℂ)]
  ring

private theorem powEqSum_10 (h : IsSymmPosDefCondition Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ∃ m : ℕ, ∀ b b', ∃ u : FactorialCarrier (Fin g) N → ℂ,
    ∀ z, expInProof_24 2 Ω z b * expInProof_24 2 Ω z b' ^ m = ∑ i,
      u i * expInProof_24 N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : subalgebraOpens_2 2 Ω a b * subalgebraOpens_2 2 Ω a b' ^ m =
      expInProof_3 (N ^ 2 * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)) * (expInProof_24 2 Ω
        (explicitBounds_3 Ω a) b * expInProof_24 2 Ω (explicitBounds_3 Ω a) b' ^ m) := by
    simp only [h.subalgebraOpensEqExp, Pi.smul_apply, smul_eq_mul,
      powIdentity_1172]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => expInProof_24 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((differentiableInProof_6 h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ :=
    h.expDifferentiableIdentity_3 (F := fun x =>
    subalgebraOpens_2 2 Ω ((N : ℝ)⁻¹ • x) b * subalgebraOpens_2 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, smulFstSmulSndEq_2, Prod.smul_fst, explicitBoundsIdentity_4, smul_dotProduct,
        dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [expDifferentiable, smul_add, inv_smul_smul₀ N₁,
        h.subalgebraOpensEqExp_2 even_two, Pi.smul_apply, smul_eq_mul, powIdentity_1172]
      rw [← mul_assoc, ← expIdentity_4, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm,
        explicitBoundsIdentity, explicitBoundsIdentity,
        dotProductCommEq]
      convert one_mul _
      convert expEqOne
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (expNeZero _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (congrFun (h.subalgebraOpensEqExp N a) i)).trans
      (mul_left_comm _ _ _)

theorem addSubgroupInProof_61 (h : IsSymmPosDefCondition Ω) (hN : Even N) (N₀ : N ≠ 0) :
    AddSubgroupDifferentiableData (expInProof_24 N Ω) (addSubgroupInProof_3 Ω) := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  have e : ∀ a,
    expInProof_24 N Ω (P a) = expInProof_3
    (-((N : ℂ) ^ 2 * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a))) • subalgebraOpens_2 N Ω a := fun a => by
    rw [h.subalgebraOpensEqExp, smul_smul, ← expIdentity_4, neg_add_cancel,
      expEqOne, one_smul, hP]
  have ne : ∀ z, expInProof_24 N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (expNeZero _) (h.subalgebraOpensNeZero hN N₀ a)
  obtain ⟨m, hm⟩ := powEqSum_10 h hN N₀
  refine ⟨differentiableInProof_6 h N, ne, fun z t κ k => ?_, fun z w =>
    ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (addSubgroupInProof_35 h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((addSubgroupInProof_35 h).ne_zero z)
    have b₁ : expInProof_24 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.tEqZero_2 (z := z)
      (c := κ - m * expInProof_24 2 Ω z b' ^ (m - 1) * fderiv ℂ
      (expInProof_24 2 Ω) z t b' / expInProof_24 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (hasDerivAtGtFderiv (differentiableInProof_6 h 2) z 0
      t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (hasDerivAtGtFderiv (differentiableInProof_6 h N) z 0 t)
        i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ,
      ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((addSubgroupInProof_35 h).ne_zero w)
    have key (b) :
      expInProof_24 2 Ω z b * expInProof_24 2 Ω z b' ^ m = κ *
      (expInProof_24 2 Ω w b * expInProof_24 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : expInProof_24 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((addSubgroupInProof_35 h).fibre z w).1
      ⟨κ * expInProof_24 2 Ω w b' ^ m / expInProof_24 2 Ω z b' ^ m, funext fun b =>
      ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := addSubgroupIff_7.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.subalgebraOpensEqExp_2 hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (expNeZero _)]⟩

theorem MatrixLinearFormSymData.valuationIdentityNeForm (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (h : MatrixLinearFormSymData Ω Ω' T) (hN : Even N)
    (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • explicitBounds_2 l) = explicitBounds_2 l') : ∃ f L, AddSubgroupDifferentiableData f L ∧
      (∀ a, explicitBounds_3 Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • explicitBounds_2 l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧
        f (explicitBounds_3 Ω' a) = κ • valuationIdentity_4 N Ω (T a) := by
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.existsToFunMapAdd
  obtain ⟨Q, hQ⟩ := h.pNeEval.existsToFunMapAdd
  obtain ⟨A, hA⟩ := h.linear
  have E := addSubgroupInProof_61 mvPowerSeriesPderiv hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (explicitBounds_3 Ω' a) = explicitBounds_3 Ω ((N : ℝ)⁻¹ • T a) := by
    rw [smulFstSmulSndEq_2, hA]
    simp [B]
  have mem (a) : B (explicitBounds_3 Ω' a) ∈ addSubgroupInProof_3 Ω ↔ ∃ l, T a = (N : ℝ) • explicitBounds_2 l := by
    rw [hB, addSubgroupIff_7, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨expInProof_24 N Ω ∘ B, (addSubgroupInProof_3 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩,
        mem,
    fun a => ⟨(expInProof_3 ((N : ℂ) ^ 2 * (explicitBounds_5 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ explicitBounds_3 Ω
      ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (expNeZero _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.matrixIsSymm _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [explicitBounds, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [explicitBounds_2]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (expNeZero _),
      ← mvPowerSeriesPderiv.subalgebraOpensEqExp]
    funext b
    rw [valuationIdentityIdentity_8 mvPowerSeriesPderiv, subalgebraOpens_2, smul_inv_smul₀ N₁]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)} {T : FinInProof (Fin c) →ₗ[ℝ] FinInProof
    (Fin g)}

noncomputable def addSubgroupInProof_33 (T : FinInProof (Fin c) →ₗ[ℝ] FinInProof (Fin g)) :
    AddSubgroup (FinInProof (Fin c)) :=
  (addSubgroupInProof_7 g).comap T.toAddMonoidHom

theorem addSubgroupIff_11 {a : FinInProof (Fin c)} :
    a ∈ addSubgroupInProof_33 T ↔ ∃ l, T a = explicitBounds_2 l :=
  exists_congr fun _ => eq_comm

namespace MatrixLinearFormSymData

theorem addSubgroupBound_5 (h : MatrixLinearFormSymData Ω Ω' T) : addSubgroupInProof_33 T ≤ addSubgroupInProof_7 c :=
  fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem addSubgroupIdentity_2 (h : MatrixLinearFormSymData Ω Ω' T) (he : MatrixLinearAdjointSymData Ω e) (δ₀ : δ ≠ 0)
    (mvPolynomialDistinct : ∀ l, ∃ l', δ • e (explicitBounds_2 l) = explicitBounds_2 l')
      (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • explicitBounds_2 l ∈ addSubgroupInProof_33 T) ∧ ∀ b ∈ addSubgroupInProof_15 (addSubgroupInProof_33 T), ∃ l,
      T b = e (explicitBounds_2 l) := by
  let D := ((addSubgroupInProof_7 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = explicitBounds_2 l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (mvPolynomialDistinct l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : DetIdentityCondition D x) : δ • x ∈ addSubgroupInProof_33 T := by
    refine addSubgroupIff_11.2 (xIdentity_33 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • explicitBounds_2 l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ,
      explicitBoundsIdentity_2] at hn
    rw [dotProductCommEq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity,
      hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k =>
    ⟨_, k ▸ subIdentity_5 l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
    xMembership_14 le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity_2] at hn ⊢
    rw [dotProductCommEq, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem isHomogeneousIffClosure (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (h : MatrixLinearFormSymData Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • explicitBounds_2 l ∈ addSubgroupInProof_33 T) (L : (FactorialCarrier (Fin g) N →
      ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (denseInProof c N * (addSubgroupInProof_7 c).relIndex
        (addSubgroupInProof_15 (addSubgroupInProof_33 T))) ∧
      ∀ a, eval (L (valuationIdentity_4 N Ω (T a))) Q = 0 := by
  have J₀ := (addSubgroupDistinct δ₀ h.addSubgroupBound_5 exponent).1
  obtain ⟨R, hR, hi⟩ := ModelTranscendentalCondition.existsMvPolynomialIsHomogeneous (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (addSubgroupInProof_7 c).relIndex (addSubgroupInProof_15 (addSubgroupInProof_33 T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [denseInProof, mul_assoc]
  refine ModelTranscendentalCondition.qNeIsHomogeneous (fun a => L (valuationIdentity_4 N Ω (T a))) hR hi fun hi => ?_
  have form (u) :=
    WittVectorMvPolynomialCondition.eval (N := N) (Ω := Ω) (x := fun a => L (valuationIdentity_4 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (valuationIdentity_4 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => valuationIdentity_4 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => WittVectorMvPolynomialCondition.add) WittVectorMvPolynomialCondition.aevalIff fun b _ =>
      (WittVectorMvPolynomialCondition.const _).mul (valuationIdentityGt mvPowerSeriesPderiv hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := cardLeAddSubgroup h.pNeEval hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.addSubgroupBound_5 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using DifferentiableExpCondition.inlMemInr h.pNeEval (α := Unit)
        (fun _ => mvPowerSeriesPderiv) (fun _ => (form u).differentiableAtGtTop)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := addSubgroupIff_11.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [expDifferentiable, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem addSubgroupLeRelIndex (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (h : MatrixLinearFormSymData Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • explicitBounds_2 l ∈ addSubgroupInProof_33 T) {S : Set (FinInProof (Fin g) →
      ℂ)} (hS : ∀ F ∈ S, WittVectorMvPolynomialCondition N Ω 1 F)
    {H : AddSubgroup (FinInProof (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S,
      F (T ((N : ℝ) • a)) = 0) (le : addSubgroupInProof_33 T ≤ H)
    (finite : (addSubgroupInProof_33 T).relIndex H ≠ 0) : (addSubgroupInProof_33 T).relIndex H ≤
      denseInProof c N * (addSubgroupInProof_7 c).relIndex (addSubgroupInProof_15 (addSubgroupInProof_33 T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ :=
    h.valuationIdentityNeForm mvPowerSeriesPderiv hN N₀ δ₀ fun l => addSubgroupIff_11.1 (exponent l)
  obtain ⟨P, hP⟩ := h.pNeEval.existsToFunMapAdd
  let φ : FinInProof (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (explicitBounds_3 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = addSubgroupInProof_33 T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul,
      addSubgroupIff_11,
      smul_right_inj N₁]
  have gEqInl (z) : ∃ a, z = explicitBounds_3 Ω' ((N : ℝ) • a) :=
    ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (addSubgroupInProof_33 T).relIndex H = Nat.card (H.map φ) :=
    ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.finrankLeNcard (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ valuationIdentity_4 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.isHomogeneousIffClosure mvPowerSeriesPderiv hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := gEqInl z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, mvPolynomialIdentity_5 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := gEqInl z
    obtain ⟨κ, infinitePlaceInProof, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap,
      AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right infinitePlaceInProof]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := mvPowerSeriesPderiv.expDifferentiableIdentity_3 hN N₀ (F := F) (by
      simpa using (hS F hF).differentiableAtGtTop) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ valuationIdentity_4 N Ω a :=
      hs.trans (funext fun a => by simp [dotProduct, valuationIdentityIdentity_8 mvPowerSeriesPderiv])
    exact k s hF

end MatrixLinearFormSymData

theorem castNeZeroClosed : MatrixAddSubgroupCondition_3 := by
  intro g N Ω H S mvPowerSeriesPderiv hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (FinInProof (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).differentiableAtGtTop.continuousInProof continuous_const
  have period (l) : (N : ℝ) • explicitBounds_2 l ∈ H := (hH _).2 fun F hF => by
    simpa [expDifferentiable, expNeZero, (hH _).1 H.zero_mem F hF] using congrFun
      ((hS F hF).period l) 0
  let W : Submodule ℝ (FinInProof (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v hvImpl t => (smul_smul t s v).symm ▸ hvImpl _ }
  obtain ⟨e, he, hW⟩ := existsApplySymmApplyRefl mvPowerSeriesPderiv W fun v hvImpl w hw t => (hH _).2 fun F hF =>
    OpensDifferentiableAtToMulData.valueEqZero_218 (hS F hF).differentiableAtGtTop hw (fun s => (hH _).1 (hvImpl s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (explicitBounds_2 l - e (explicitBounds_2 l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.mvPolynomialDistinct_2 fun K hK => by
    refine ((infiniteAcc (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v hvImpl =>
        ((hW v).2 fun t => (hvImpl t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset
        ?_
    · simpa using (hvImpl 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have mvPolynomialDistinct (l) :
    ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (explicitBounds_2 l) = explicitBounds_2 l' :=
    (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [addIdentity_14, explicitBoundsEq, explicitBoundsEq, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.fromBlocksIdentity_5.matrixEqLinearMap mvPowerSeriesPderiv δ₀ mvPolynomialDistinct
  obtain ⟨exponent, dual⟩ := hT.addSubgroupIdentity_2 he.fromBlocksIdentity_5 δ₀ mvPolynomialDistinct range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : addSubgroupInProof_33 T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := relIndexNeZero_2 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v hvImpl => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 :=
        ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using hvImpl (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : explicitBounds v b = 0 := by
        rw [← hT.form, zero, dotProductCommEq, valueEqZero_102, neg_zero]
      ext i
      · simpa [explicitBounds] using form (0, Pi.single i 1)
      · simpa [explicitBounds] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.addSubgroupLeRelIndex mvPowerSeriesPderiv hN N₀ δ₀ exponent hS (H := H') (fun a => by
    rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := addSubgroupDistinct δ₀ hT.addSubgroupBound_5 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (addSubgroupInProof_33 T).relIndex H' ≤ denseInProof g N ^ 2 := by
    refine upper.trans
      ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold denseInProof
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ :=
    addSubgroupIff_11.1 (nsmul_mem ((addSubgroupInProof_33 T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ),
    smul_comm (N : ℝ)]⟩

end ExplicitAbelianVarieties

end
