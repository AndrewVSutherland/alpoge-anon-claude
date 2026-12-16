import P.SiegelThetaBounds.ThetaCharacteristics.LinearMapMulRight
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN
import P.SiegelModularVarieties.TangentSpaceHeights.NatAddGerm
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open MvPolynomial (aeval eval X)
variable {g r M : ℕ}

theorem aevalIdentity_3 : PolynomialInjOnCondition := by
  classical
  intro r 𝔲 s hs
  let q : PrimrecConstCondition r → 𝔲 →ₗ[ℚ] ℚ := fun μ =>
    ⟨⟨fun S => idealSpan_2 S.1 μ, fun _ _ => by simp [idealSpan_2, add_mulVec]⟩, fun _ _ => by simp [idealSpan_2, smul_mulVec]⟩
  let L := LinearEquiv.ofBijective (LinearMap.pi fun m : s => q m.1) hs
  refine (Classical.skolem (p := fun μ (e : Ox r → ℤ) =>
    PpImpl 𝔲 e ∧ (μ ∉ s → e (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e (some μ') = 0)).1 fun μ => ?_
  obtain ⟨c, hc⟩ : ∃ c : s → ℚ, ∀ S : 𝔲, idealSpan_2 S.1 μ = ∑ m, c m * idealSpan_2 S.1 m.1 := by
    refine ⟨fun m => q μ (L.symm fun j => if m = j then 1 else 0), fun S => ?_⟩
    have := LinearMap.pi_apply_eq_sum_univ ((q μ).comp L.symm.toLinearMap) (L S)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply] at this
    exact this.trans (Finset.sum_congr rfl fun m _ => mul_comm _ _)
  obtain ⟨F, hF, z, hz⟩ := colIdentityMemValuationSubring.cardIdentityEqSingle (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : PrimrecConstCondition r → ℚ)
  have off : ∀ μ' ∉ s, (z μ' : ℚ) = F * (Pi.single μ 1 : PrimrecConstCondition r → ℚ) μ' := fun μ' h => by
    rw [← hz, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_eq_zero fun (m : s) _ => Pi.single_eq_of_ne (fun e : μ' = m.1 => h (e ▸ m.2)) _, sub_zero]
  refine ⟨fun o => o.elim (-∑ m, z m) z, ⟨by simp, fun S hS => ?_⟩, fun h e => ?_, fun μ' h e => ?_⟩
  · have a1 : (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : PrimrecConstCondition r → ℚ) ⬝ᵥ idealSpan_2 S = 0 := by
      simp only [sub_dotProduct, sum_dotProduct, single_dotProduct, one_mul]
      exact sub_eq_zero.2 (hc ⟨S, hS⟩)
    generalize (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : PrimrecConstCondition r → ℚ) = a at hz a1
    rw [dotProduct] at a1
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add, ← hz, mul_assoc,
      ← Finset.mul_sum, a1]
  · have := off μ h
    rw [show z μ = 0 from e, Pi.single_eq_same, mul_one, Int.cast_zero] at this
    exact hF.ne' (Nat.cast_eq_zero.1 this.symm)
  · have := off μ' h
    rw [Pi.single_eq_of_ne e, mul_zero] at this
    exact Int.cast_eq_zero.1 this

theorem inlIdentityEqElim (S : Matrix (Fin r) (Fin r) ℚ) (o : Ox r) : inlIdentity o ⬝ᵥ S *ᵥ inlIdentity o = o.elim 0 (idealSpan_2 S) := by
  cases o
  · exact zero_dotProduct _
  · rfl
theorem pNeEval_2 (p : Fin 2 → Polynomial ℂ) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ ∀ t, eval (fun i => (p i).eval t) P = 0 := by
  have : ¬ AlgebraicIndependent ℂ p := fun h => by
    have := h.cardinalMk_le_trdeg
    rw [Polynomial.trdeg_of_isDomain] at this
    simp at this
  rw [algebraicIndependent_iff] at this
  push Not at this
  obtain ⟨P, h1, h2⟩ := this
  refine ⟨P, h2, fun t => ?_⟩
  have := MvPolynomial.comp_aeval_apply p (Polynomial.aeval t) P
  rw [h1, map_zero] at this
  simpa [MvPolynomial.coe_aeval_eq_eval] using this.symm
theorem genIdentityIdentity_3 {𝔲 : Sub r} (hs : ∀ S ∈ 𝔲, S.IsSymm) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S ∈ submoduleMatrix_6 ℂ 𝔲)
    (c₀ : Ox r → toLexInProof g M) {Y : Type} {e : Y → Ox r → ℤ} (he : ∀ χ, PpImpl 𝔲 (e χ)) : genIdentity c₀ e (T + distBound_6 g S) = genIdentity c₀ e T := by
  have a0 : S.IsSymm ∧ ∀ χ, ∑ o, (e χ o : ℂ) * atTopElim S o = 0 := by
    induction hS using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      refine ⟨(hs S hS).map _, fun χ => ?_⟩
      have : ∀ o, atTopElim (S.map (Rat.cast : ℚ → ℂ)) o = ((o.elim 0 (idealSpan_2 S) : ℚ) : ℂ) / 2 := fun o => by
        rw [← inlIdentityEqElim]; simp [atTopElim, comapIffValuation_3, dotProduct, mulVec]
      simp only [this, ← mul_div_assoc, ← Finset.sum_div]
      rw [div_eq_zero_iff]
      exact .inl (by exact_mod_cast (he χ).2 S hS)
    | zero => exact ⟨isSymm_zero, by simp [atTopElim]⟩
    | add _ _ _ _ h h' =>
      refine ⟨h.1.add h'.1, fun χ => ?_⟩
      have := congrArg₂ (· + ·) (h.2 χ) (h'.2 χ)
      simpa only [atTopElim, add_mulVec, dotProduct_add, add_div, mul_add, Finset.sum_add_distrib, add_zero] using this
    | smul c _ _ h =>
      refine ⟨h.1.smul c, fun χ => ?_⟩
      have := congrArg (c * ·) (h.2 χ)
      simpa only [atTopElim, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_zero, mul_div_assoc,
        mul_left_comm c] using this
  have a1 : ∀ p : elimAddCases g r M, OptimalSubvarieties.co M (T + distBound_6 g S) p = OptimalSubvarieties.co M T p * ex (atTopElim S p.1) := fun ⟨o, c⟩ => by
    rw [← distBoundIdentity_7, (differentiableOnGtBall hT isSymm_zero rfl a0.1 1).2, addIdentity_11 hT.1, mul_assoc, ← ThetaGaloisAction.addEqMul]
    simp [valueNonpos, oneIdentity_25, zzImpl, atTopElim]
  funext j
  rcases j with p | χ
  · simp only [genIdentity, Sum.elim_inl, a1]
    exact mul_div_mul_right _ _ (exp_ne_zero _)
  · simp only [genIdentity, Sum.elim_inr, a1, mul_zpow, Finset.prod_mul_distrib, ex, ← exp_int_mul, ← exp_sum,
      mul_left_comm (e χ _ : ℂ), ← Finset.mul_sum, a0.2, mul_zero, exp_zero, mul_one]

theorem evalIffAeval (sizeInProof : LieIntegralBoundCondition) : SubringContainsSpecialLinear_3 := by
  classical
  rintro g r M 𝔲 D E _ c₀ ⟨𝒯, degreeEqSum_2, rfl⟩
  rcases isEmpty_or_nonempty (Fin D.n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨0, ∅, fun i => h0.elim i, fun T hT => absurd (Subsingleton.elim _ _) (D.model.ne T hT.1)⟩
  let b : Fin D.n → Ox r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, {f | ∀ T, (T ∈ detEqUniv g r ∧ ∀ f ∈ 𝒯, f T = 0) → (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) →
    aeval (genIdentity c₀ (fun i o => (b i o : ℤ) - b i₀ o) T) f = 0}, fun i => ?_,
    fun T hT hNeInProof => ⟨fun f hf => hf T hT hNeInProof, fun Δ S h1 h2 h3 hN h𝒢 Y e' heImpl j => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [inlIdentityEqElim, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have ac := differentiableOnGtBall (M := M) hT.1 h1 h2 h3
  have differentiableOnGtEval : ∀ p : elimAddCases g r M, Differentiable ℂ fun s => OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) p := fun ⟨o, c⟩ => by
    simp only [fun s => (ac s).2 o c]
    exact (differentiableGtAdd hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  have hFactorialIdentity_3 : ∀ (T : Pt (g + r)) i, D.θ T i = ∏ k, OptimalSubvarieties.co M T k ^ D.α i k := fun T i =>
    Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have xMembership_16 : ∀ f ∈ 𝒯, ∀ s, f (constantCoeffEqAlgebraMap T Δ S s) = 0 := by
    intro f hf
    obtain ⟨k, P, p1, p2, rfl⟩ := degreeEqSum_2 hf
    obtain ⟨Q, rfl⟩ := (specIff (K := E.toSubfield)).1 p2
    have key : ∀ T : Pt (g + r), (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) →
        (aeval (genIdentity c₀ (fun i o => (b i o : ℤ) - b i₀ o) T) (MvPolynomial.bind₁
          (fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i)) Q) = 0 ↔ eval (D.θ T) (Q.map E.toSubfield.subtype) = 0) := by
      intro T hNeInProof
      have a1 : D.θ T = (∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ b i₀ o) • fun i => aeval (genIdentity c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)
          ((∏ k, X (.inl k) ^ D.α i k) * X (.inr i) : MvPolynomial (elimAddCases g r M ⊕ Fin D.n) E.toSubfield) := funext fun i => by
        have n1 : ∀ i, ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i =>
          Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (hNeInProof o)
        have n2Impl : ∏ k : elimAddCases g r M, OptimalSubvarieties.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ b i o := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (OptimalSubvarieties.co M T (o, c₀ o))
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, genIdentity, Sum.elim_inl,
          Sum.elim_inr, div_pow, zpow_sub₀ (hNeInProof _), zpow_natCast, Finset.prod_div_distrib, hFactorialIdentity_3, n2Impl]
        rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
      rw [a1, mvPolynomialIdentity_2 p1, MvPolynomial.aeval_bind₁, MvPolynomial.eval_map, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (hNeInProof o)))]
      rfl
    have a2 : AnalyticOnNhd ℂ (fun s => eval (D.θ (constantCoeffEqAlgebraMap T Δ S s)) (Q.map E.toSubfield.subtype)) Set.univ := fun s _ =>
      AnalyticAt.aeval_mvPolynomial (fun i => by
        simp only [hFactorialIdentity_3]
        exact Finset.analyticAt_fun_prod _ fun k _ => ((differentiableOnGtEval k).analyticAt s).fun_pow _) _
    refine congrFun (a2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0) ?_)
    filter_upwards [h𝒢 _ fun T' hT' hne' => (key T' hne').2 (hT'.2 _ hf), eventually_all.2 fun o =>
      (differentiableOnGtEval (o, c₀ o)).continuous.continuousAt.eventually_ne (by rw [tIdentity]; exact hNeInProof o)] with s s1 s2
    exact (key _ s2).1 s1
  have differentiableAtGtTop : OpensDifferentiableAtToMulData (existsNeZeroInjective (constantCoeffEqAlgebraMap T Δ S)) := fun p => Differentiable.differentiableOn (by
    simp only [existsNeZeroInjective, constantCoeffEqAlgebraMap, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop)
  have := hN (constantCoeffEqAlgebraMap T Δ S) ⟨differentiableAtGtTop, fun t _ => (ac t).1⟩ (tIdentity _ _ _) (fun t _ => ⟨(ac t).1, fun f hf => xMembership_16 f hf t⟩)
    fun j => (pNeEval_2 fun i => .C (T (j i).1 (j i).2) + .X * .C (Δ (j i).1 (j i).2) +
      .X ^ 2 * .C (distBound_6 g S (j i).1 (j i).2)).imp fun P hP => ⟨hP.1, fun t _ => by
        rw [← hP.2 t]
        simp only [existsNeZeroInjective, constantCoeffEqAlgebraMap, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]⟩
  rw [(((sizeInProof g r).2.2 T hT.1).2.2.2.2.2 𝔲 D.symm).2.2.2] at this
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
  obtain ⟨S', a1, a2⟩ := this s hs
  rw [a2, genIdentityIdentity_3 D.symm hT.1 a1 c₀ heImpl]

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
