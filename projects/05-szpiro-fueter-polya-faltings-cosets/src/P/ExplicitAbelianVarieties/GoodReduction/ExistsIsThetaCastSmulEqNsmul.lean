import P.ExplicitAbelianVarieties.GoodReduction.Isomorphic
import P.ExplicitAbelianVarieties.ThetaConstants.TwoDvdEven
import P.ExplicitAbelianVarieties.GoodReduction.ExistsMatrixCard

section

open ExplicitBounds.TorusAlgebraization ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : UniformlyEncardCondition g k C Γ}
  {F F' F'' G G' : FinInProof (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → FinInProof (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem AddSubgroupDifferentiableData.qEqZero [Fintype ι] (h : AddSubgroupDifferentiableData f Λ) (hp : ModelTranscendentalCondition.MvPolynomialIsHomogeneousCondition_12 f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine ModelTranscendentalCondition.qEqZero (fun z => Matrix.of fun b j => j.elim (f z b) fun i =>
    fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => submatrixNeZero fun v hvImpl => ?_
  · obtain _ | i := j
    · have e := hasDerivAtGtMvPolynomial (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f
          z b)) Q
      simp only [mvPolynomialIdentity_5 hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := hasDerivAtGtFderiv h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := hasDerivAtGtMvPolynomial (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← hvImpl, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim,
        Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.matrixIsSymm z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.evalIff_25 [Fintype ι] (h : X.IdealMvPolynomialCutMoveData ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, mvPolynomialIdentity_5 hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.formInProof [Fintype ι] (s : X.IsThetaGenEvalIdentityActionData ψ) {κ : Type} (L : (ι →
    ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    WittVectorMvPolynomialCondition (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine WittVectorMvPolynomialCondition.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i,
    (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => WittVectorMvPolynomialCondition.add) WittVectorMvPolynomialCondition.aevalIff fun i _ =>
    (WittVectorMvPolynomialCondition.const _).mul (s.isTheta i).formInProof

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.isHomogeneousIffClosure [Fintype ι] (h : X.IdealMvPolynomialCutMoveData ψ f Λ) (s : X.IsThetaGenEvalIdentityActionData ψ) {y : ι →
    ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) :
      ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (denseInProof g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : NormedAddCommGroupNormedSpaceAddData_2 (RingHom.id ℂ) Λ f :=
    ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.matrixIsSymm, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧
    (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.yIdentity_16 y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.qEqZero fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have hHImpl : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (WittVectorMvPolynomialCondition.prodNeZero X.pNeEval Finset.univ
      (fun t _ => s.formInProof LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.evalIff_25 LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ :=
      not_forall.1 fun H₀ => hx (by simpa using (h.evalIff_25 LinearMap.id hHImpl).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ :=
    isHomogeneousNeZero (p := f) (r := denseInProof g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.nNeEval H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ :=
      ModelTranscendentalCondition.existsMvPolynomialIsHomogeneous (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ :=
      ModelTranscendentalCondition.qNeIsHomogeneous (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := WittVectorMvPolynomialCondition.finrankLeNcard X.pNeEval hN N₀ (by positivity) (fun u => s.formInProof L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.evalIff_25 L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.evalIff_25 LinearMap.id hQ).1 Q₀, Q₁⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : UniformlyEncardCondition g k C Γ}
  {F F' F'' G G' : FinInProof (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → FinInProof (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.isOfFinOrderEqIntermediateField_3 [Fintype ι] (h : X.IsThetaGenEvalIdentityActionData ψ)
    {t : FinInProof (Fin g)}
    (ht : DetIdentityCondition X.map.ker ((16 : ℝ) • t)) :
      ∃ c : ι → ℂ, ∀ y, expDifferentiable 1 t (expInProof_6 X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := xIdentity_33 (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity, explicitBoundsIdentity_2] at hn
    exact ⟨-n, by rw [explicitBoundsIdentity_2, dotProductCommEq]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ :=
    (iffSubZero.2 ⟨l,
    (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).existsAddIdentitySubSub k₀
  obtain rfl : t = explicitBounds_4 b + explicitBounds_2 l' := by
    simpa [nNeValuation, sub_eq_iff_eq_add'] using e
  have hb : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [explicitBoundsIdentity, explicitBoundsIdentity_3,
      subIdentity_5] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [explicitBoundsIdentity]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.genInProof b)
  have e' := expIdentity_14 1 (explicitBounds_4 b) (explicitBounds_2 l')
    (expInProof_6 X.Ω)
  rw [X.pNeEval.expDifferentiableEqPow, expDifferentiableIdentity,
    ← inv_smul_eq_iff₀ (expNeZero _), smul_smul] at e'
  rw [UniformlyEncardCondition.evalIdentity_10, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by
    rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.existsIsThetaCastSmulEqNsmul [Fintype ι] (h : X.IsThetaGenEvalIdentityActionData ψ) : ∃ f Λ, X.IdealMvPolynomialCutMoveData ψ f Λ := by
  obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : FinInProof (Fin g)) : (16 : ℝ) • a = 16 • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : FinInProof (Fin g)) :=
    expInProof_3 ((1 : ℝ) * (explicitBounds_5 (16 • a).1 ⬝ᵥ explicitBounds_3 X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by
    rw [value, inv_smul_smul₀ (expNeZero _)]
  have diff : Differentiable ℂ f :=
    differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : FactorialCarrier (Fin g) 2 =>
    h.isOfFinOrderEqIntermediateField_3 (smulSmulValuationInteger (Λ := X.map.ker) X.integral b)
  have two (z) :
    expInProof_24 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.pNeEval.subalgebraOpensEqExp 2 ((8 : ℝ) • a)
    have h₂ : expInProof_3 ((2 : ℕ) ^ 2 * (explicitBounds_5 ((8 : ℝ) • a).1 ⬝ᵥ explicitBounds_3 X.Ω
      ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, explicitBoundsIdentity_4, smulFstSmulSndEq_2, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, smulFstSmulSndEq_2, ← inv_smul_eq_iff₀ (expNeZero _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [subalgebraOpens_2, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 :=
    AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩,
      hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (expNeZero _), hP ▸ value' a⟩⟩
  · exact (addSubgroupInProof_35 X.pNeEval).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((addSubgroupInProof_35 X.pNeEval).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z
          (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (addSubgroupInProof_35 X.pNeEval).matrixIsSymm _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ =>
      subMembership_18 (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.pNeEval X.integral
      fun t ht => ?_, fun o =>
        ⟨(E a)⁻¹ * (expInProof_3 ((1 : ℝ) * explicitBounds (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.isOfFinOrderEqIntermediateField_3 ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (expNeZero _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), expDifferentiable, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • explicitBounds_2 (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩,
      ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by
        simpa [explicitBounds_2] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [explicitBounds_2] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end ExplicitAbelianVarieties

end
