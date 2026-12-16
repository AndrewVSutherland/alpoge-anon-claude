import P.ExplicitAbelianVarieties.ThetaHeightBounds.MvPolynomial
import P.ExplicitAbelianVarieties.ThetaHeightBounds.AddSubgroup2
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Preimage
import P.ExplicitAbelianVarieties.ThetaHeightBounds.SizeBound
import P.ExplicitAbelianVarieties.ThetaHeightBounds.AddSubgroup

section

open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open Finset QExpansionSystems

private theorem computableGtRange_11 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g =>
    ((List.range (t + 1)).map (f g)).sum).sum from
    IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14 (by
      fun_prop) (IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14 (by
        fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computableRangeFactorial (he : Computable e) (hC : Computable₂ C) :
    Computable (rangeFactorial_6 e) ∧ Computable (rangeFactorial_2 e C) := by
  obtain ⟨N, hN, matrixInProof_52⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * factorialInProof x.1 :=
    ⟨_, by unfold factorialInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, mvPolynomialInProof_20⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = factorialInProof_15 x.1 x.2 (N x) :=
    ⟨_, by unfold factorialInProof_15; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = denseInProof_7 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold denseInProof_7 denseInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, mvPolynomialSubring⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = formInProof_2 (n x) :=
    ⟨_, by unfold formInProof_2; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, evalIdentity⟩ :
    ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = boundInProof e (n x) (s x * d x + 1) :=
    ⟨_, (IsLeftHeightTheory.computableGtBound he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, euImpl⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14
        (IntEquivNatListReverseTheory.computableGtRange_4 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, vAddRingChar⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = systemInProof_4 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := systemInProof_4) (computableInProof.comp computableGtBound) .fst hN,
      fun _ => rfl⟩
  refine ⟨IntEquivNatListReverseTheory.computableGtMul (.const 2) (IntEquivNatListReverseTheory.computableGtFactorial_3
    (computableGtRange_11 ?_)), computableGtRange_11 ?_⟩
  · simp only [← matrixInProof_52, ← mvPolynomialInProof_20, ← en, boundInProof_3, ← mvPolynomialSubring, ← evalIdentity]
    fun_prop
  · simp only [← matrixInProof_52, ← mvPolynomialInProof_20, ← en, factorialInProof_58, factorialInProof_26, ← mvPolynomialSubring, ← evalIdentity, ← euImpl, ← vAddRingChar]
    fun_prop

attribute [local irreducible] Computable rangeFactorial_6 rangeFactorial_2 in
theorem computableTorsionBound (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (torsionBoundImpl e C) := by
  obtain ⟨hr, hB⟩ := computableRangeFactorial he hC
  have hz : Computable factorialInProof_11 := by
    unfold factorialInProof_11 denseInProof
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := IntEquivNatListReverseTheory.computableGt_44 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := IntEquivNatListReverseTheory.computableGtAdd .fst k
  have a := IntEquivNatListReverseTheory.computableGtFactorial_3 (hz.comp (IntEquivNatListReverseTheory.computableGtAdd t
    (hr.comp t)))
  have p := IntEquivNatListReverseTheory.computableGtPow_4 (IntEquivNatListReverseTheory.computableGtMul a k) .fst
  have step : Computable fun G => ((descendedBlowupData e C G)^[G + 1] (1, 1)).2 :=
    IntEquivNatListReverseTheory.computableGt_23 (IntEquivNatListReverseTheory.computableGtPow_8 (h := descendedBlowupData e C)
    ((IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGtMul k k) a).pair
      (IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGt_23 .snd)
      (IntEquivNatListReverseTheory.computableGtAdd (IntEquivNatListReverseTheory.computableGtAdd (hB.comp t)
      (IntEquivNatListReverseTheory.computableGtMul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * factorialInProof_50 (x.1 + x.2)) (by
    unfold factorialInProof_50; fun_prop)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module

theorem indexDistinct_4 {t : ℕ} {K : intermediateFieldInProof_5} [NumberField K] (A : OverSpecGrpData K)
    (ht : topologicalKrullDimUnbotD A + finrank ℚ K ≤ t) :
      ∃ (Γ : _) (X : SubgroupRingAutMatrixActionData (8 * topologicalKrullDimUnbotD A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ factorialInProof_50 t ∧
        {P : AlgebraMapCarrier_2 A | IsOfFinAddOrder P ∧ ∀ s : explicitBoundsDimCondition K,
          s • P = P}.encard ≤ X.isLocalRingIdentity.encard := by
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : algebraicClosureInProof →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨_, _, X, π, k⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_4 (g := topologicalKrullDimUnbotD A) (IsAlgClosedValuationPrimesCondition.grpProper A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := valueEqZero_282 (n := Fin (8 * topologicalKrullDimUnbotD A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, -⟩ :=
    BotLtDvdMulTheory.zIdentity_5 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, expInProof_3, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h8Impl : (8 : ℕ) ≠ 0 := by norm_num
  have fin := nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety
    (IsAlgClosedValuationPrimesCondition.grpProper A) h8Impl
  obtain ⟨L, _, le₂, logSubmatrixDet, fix⟩ := BotLtDvdMulTheory.yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A))).comp
      (restrictImpl le₁)) fin
    ((explicitBoundsAbelianVariety _ (IsAlgClosedValuationPrimesCondition.grpProper A) _ h8Impl).2.le.trans
      (Nat.pow_le_pow_right h8Impl.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((pIdentity_5 fin).imp fun S k γ => k (restrictImpl le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.cardIdentity (le₁.trans le₂) fun γ => lift _ ⟨(fix (restrictImpl le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, weierstrassPIdentity, hZImpl⟩ := latticeEqSubmodule Y
  choose! a ha using k.gEqInl
  refine ⟨_, Z, submoduleMatrixDistinct.1, submoduleMatrixDistinct.2.trans (logSubmatrixDet.trans (Nat.mul_le_mul_left _ (logInProof_16.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => hZImpl _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, weierstrassPIdentity, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

open Finset QExpansionSystems

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def TorsionBoundCondition : Prop :=
  ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ g d, NumberFieldFinrankCondition_37 g d (torsionBoundImpl e C g d)

end ExplicitAbelianVarieties

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

theorem SubgroupRingAutMatrixActionData.factorialIdentity_3 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)}
    (X : SubgroupRingAutMatrixActionData g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.MvPolynomialTotalDegreeCondition_7 r) :
    ∃ p, X.LinearMatrixAdjointActionData p (factorialInProof_11 t).factorial ∧
      ∀ y ∈ X.isLocalRingIdentity, ∃ a, (factorialInProof_11 t).factorial • y = (p a : ExplicitBoundsCarrier (Fin g)) := by
  unfold factorialInProof_11
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.addSubgroupInProof_29 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.addSubgroupInProof_29 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.addSubgroupInProof_29 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := castNeZeroClosed g (2 * (r * k)) X.Ω H
    {G | WittVectorMvPolynomialCondition _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.pNeEval
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.formInProof hF).evalIff r₀).pderivEqAeval X.pNeEval (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show denseInProof g (2 * (r * k)) ^ 2 ≤
      denseInProof t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold denseInProof
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (denseInProof t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (denseInProof t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.addSubgroupInProof_30) : a ∈ X.subalgebraInProof_31 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.subalgebraInProof_31 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.subalgebraInProof_31 (r ^ 2)) :
    ∃ l, (c : ℝ) • (explicitBounds_6 a - e (explicitBounds_6 a)) = (k : ℝ) • explicitBounds_2 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.addSubgroupIffSubalgebra.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, explicitBoundsEq, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := valueEqZero_117 (e := e) fun l => by
    obtain ⟨a, ha⟩ := xIdentity_11 (oneNeZeroInProof l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (submoduleIff_10.2 ⟨l, ha⟩)))
    rw [show explicitBounds_6 (k • a) = k • explicitBounds_6 a from map_nsmul toFunMapAdd k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [addIdentity_14, explicitBoundsEq, explicitBoundsEq,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.subalgebraInProof_31 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := xIdentity_11 (oneNeZeroInProof l)
    convert X.exponent b (submoduleIff_10.2 ⟨l, hb⟩) using 1
    refine injectiveInProof_47 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul toFunMapAdd c _).trans (((congrArg _ (map_sub toFunMapAdd _ _)).trans hl).trans
      (map_nsmul toFunMapAdd k b).symm)
  replace range (a) : p a ∈ X.subalgebraInProof_31 (r ^ 2) := by
    rw [← X.addSubgroupIffSubalgebra, ← mem, hp, ← map_smul]
    exact range _
  have symIdentity_9 (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds (explicitBounds_6 a) (explicitBounds_6 b) = explicitBounds_7 a b := by
      simp [explicitBounds, explicitBounds_7, explicitBounds_6, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => injectiveInProof_47 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← symIdentity_9, ← symIdentity_9, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => fEqZero X.pNeEval hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.subalgebraMembership_7 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end ExplicitAbelianVarieties

end
