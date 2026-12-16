import P.SpecialClosureComplexity.AuxiliaryModularForms.NumberFieldsLemmas
import P.SpecialClosureComplexity.AuxiliaryModularForms.SupportCoeff
import P.SpecialClosureComplexity.AuxiliaryModularForms.Comp
import P.SpecialClosureComplexity.AuxiliaryModularForms.ProveClosedDistanceConstraints2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open MvPolynomial
theorem aevalMvPolynomial_10 (e : ℕ) : PureShimuraBounds.NumberFieldFullCondition.C.cardCondition_48 e (2 * e + 5) := by
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ cardFinset hY
  obtain ⟨-, -, -, hderImpl, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (hderImpl i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (hderImpl i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = aevalInProof_23 x φ P ∧
      (∀ b, SupportDegreeCondition (P b) (κ b) (κ a + d)) ∧ ∀ b, CoeffCondition_19 subringInProof_41 (P b) :=
    fun i a => mvPolynomialEqAeval_24 x φ κ subringInProof_41 (κ a + d) _ ((hφ a).2 i)
  choose Q hQ multinomialInProof_2 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M hM0Impl hM using fun i a b => supportCoeffNonneg_3 (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have hL0Impl : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hM0Impl i a b
  have hL : ∀ τ i a, ∑ b, supportCoeff_25 τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => hM0Impl i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => hM0Impl i' a' b) (Finset.mem_univ i)))
  have hAddIdentity_170 : SupportDegreeCondition 𝔇 0 (d + 1) := mvPolynomialMemSupportIff_2 𝔇 (d + 1) hh
  have hMulEqMulNonneg_8 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, supportCoeff_25 τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold supportCoeff_25
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (cardFinset μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have hasCompactSupportInProof_5 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := supportLeCard_4 𝔇 (d + 1) hAddIdentity_170
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have hSfLeMul : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (cardFinset μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => hSfLeMul z hz
  let artinLSeries : Subring ℂ := K.toSubalgebra.toSubring
  have hCoeffConditionIdentity_5 : CoeffCondition_19 artinLSeries 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem artinLSeries
  have hKQ : ∀ i a b, CoeffCondition_19 artinLSeries (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem artinLSeries
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have hMvPolynomialIdentity_10 : aevalInProof_23 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold aevalInProof_23
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, SupportDegreeCondition (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact mvPolynomialInProof_632 _ _
  have h0S : ∀ b, CoeffCondition_19 artinLSeries (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem artinLSeries
      · exact zero_mem artinLSeries
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem artinLSeries
  have complexInProof_7 := aevalEqRangeFilter x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [hMvPolynomialIdentity_10] at complexInProof_7
  have measurableInProof_44 := mvPolynomialInProof_639 𝔇 Q κ d hAddIdentity_170 multinomialInProof_2 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← complexInProof_7]
    exact subgroupAeval x φ κ artinLSeries K (fun c hc => hc) _ _ measurableInProof_44 (coeffConditionMvPolynomial_5 artinLSeries 𝔇 Q hCoeffConditionIdentity_5 hKQ P₀ h0S l)
  · intro τ χ hχ
    have hr0 : supportCoeff_22 τ P₀ ≤ 1 := by
      unfold supportCoeff_22
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, supportCoeffEqZero_2])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (supportCoeffLeNorm τ μ 1).trans (by simp)
    have hitImpl := supportCoeffBound_33 τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L hAddIdentity_170 multinomialInProof_2 (hA τ) (hL τ) hL0Impl k P₀ h0 l
    have hb := aevalLeExp_2 x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ measurableInProof_44
    have filterInProof_54 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg hMulEqMulNonneg_8 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < maxFactorial l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have hfactImpl : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (maxFactorial l : ℕ) := by
      have := factorialLeCard l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := castLeExp e d Y _ hY hMulEqMulNonneg_8 hasCompactSupportInProof_5
    have hreImpl := powLeExp_25 l.length k (maxFactorial l) e _ L (Y ^ (2 * e + 5)) hF hfactImpl filterInProof_54 hL0Impl hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (maxFactorial l : ℂ))‖ = 1 / (maxFactorial l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold optionEquivLeftEqAeval_3
    rw [Algebra.smul_def, map_mul, hχ, ← complexInProof_7, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (maxFactorial l : ℝ) * ‖χ (aevalInProof_23 x φ (mvPolynomialInProof_532 𝔇 Q P₀ l))‖
        ≤ 1 / (maxFactorial l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hitImpl.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / maxFactorial l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hreImpl (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring
end PureShimura.AuxiliaryModularForms
namespace PureShimura.AuxiliaryModularForms.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxSynthPendingDepth 3
theorem finPowBound (fin : MvPolynomialEvalCondition_4) (isIntegralAdjoin_5 : SubringCondition_22) {e c : ℕ} (constantCoeffEqAlgebraMap : PureShimuraBounds.NumberFieldFullCondition.C.cardCondition_48 e c) : PureShimuraBounds.NumberFieldFullCondition.C.cardConditionAlg_2 e (c + 3) := by
  obtain ⟨⟨_, fin⟩, _, isIntegralAdjoin_5⟩ := And.intro (fin e) (isIntegralAdjoin_5 e)
  intro R _ _ V x δ 𝔇 d h Δ ν Y cl hz le
  obtain ⟨f1, m, φ, κ, f2, f3Impl⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => existsPolynomialEval h (f2 a).1 (powBoundInProof_27 subringBound_9 (f2 a).2)
  have analyticAtInProof := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hAevalGt : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, k1Impl, k2Impl⟩ := constantCoeffEqAlgebraMap R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => f3Impl _ _ ((h.aevalEqPolynomial i).1 _ _ (f2 a).1)
      (f1 i _ (powBoundInProof_27 subringBound_9 (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, n2Impl⟩ := isIntegralAdjoin_5 R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, k1Impl, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (f3Impl k r a i), fun g hg => ⟨⟨exactsMemMem h (fun a => (f2 a).1) hg, fun l =>
      ⟨n2Impl k g hg l, fun τ χ t => ?_⟩⟩, fun l => (k2Impl k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have y1Impl : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have hRLeY : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans y1Impl), sq_nonneg Y]
  rw [show optionEquivLeftEqAeval_3 x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * optionEquivLeftEqAeval_3 x δ 𝔇 1 l g by
    rw [optionEquivLeftEqAeval_3, optionEquivLeftEqAeval_3, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((k2Impl k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left hRLeY l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left hRLeY k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]
end PureShimura.AuxiliaryModularForms.A
namespace PureShimura.AuxiliaryModularForms.A
open MvPolynomial Module
set_option maxSynthPendingDepth 3
theorem existsSubmodule_18 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (autInProof_2 : IsDomainSubmoduleCondition) (singleIdentity_5 : UniformBoundsSubringCondition S) {n : ℕ} (_ : n ≤ submoduleInProof_30) :
    ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.C.cardConditionAlg_4 S n c := by
  obtain ⟨c, toAffinePoint, hc⟩ := PureShimuraBounds.ValInvImpTheory.aevalLePow (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, toAffinePoint.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun D Γ M w Ξ Y s 𝔇 β h x _ totalDegreeIffEval ch dl _ => ?_⟩
  obtain ⟨lv, valueEqZero_22⟩ := ch.subMembership
  have expLeNorm := lv.2.2.1.trans lv.2.2.2
  have finrankIdentity_2 : ∀ Γ, SpecialClosureComplexity.MatrixZModCondition D Γ M → ∃ δ, recInl (submoduleInProof_9 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := singleIdentity_5 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.analyticAtLeTrans, l, valueEqZero_22⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, hLeTransIdentity_32⟩, _, addBound⟩ := And.intro (finrankIdentity_2 _ ⟨lv.1, lv.2.1, le_rfl, expLeNorm⟩) (finrankIdentity_2 _ ⟨lv.1, lv.2.1, expLeNorm, le_rfl⟩)
  have ext : ∀ {a b : subringPadicAlgCl D M w}, (∀ y t, mvPolynomialGerm y t a = mvPolynomialGerm y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨finsuppStrictBound, w1Impl, -⟩ := logHeightLeFinrank_2 ch
  obtain ⟨_, Δ, z, hMultiEqMatrix, em, -⟩ := ch.emb
  have zilberPinkConjectureEqToL : ∀ N, 0 < N → D.subMembership N ≤ D.subMembership 3 → ∀ k n (f : Fin n → subringPadicAlgCl D M w), (∀ i, f i ∈ submoduleInProof_9 M w (D.subMembership N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.existsFderivContDiff D := fun N inlInr_2 l k n f m i =>
    em.dim N _ n (fun i => instMulIdentityCard (f i)) inlInr_2 (fun i => (((autInProof_2 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom autInProof_2 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [difPosCastEq y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, epImpl⟩ := inlEqOne (w := w) cn addBound_2 autInProof_2 ⟨lv.1, lv.2.1, expLeNorm, le_rfl⟩
  have en := (finrankDivLeSelfLe D).trans totalDegreeIffEval
  have y2 := valueEqZero_22.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.existsFderivContDiff D * (W.existsFderivContDiff D + 2) ^ (W.existsFderivContDiff D + 1), le_trans ?_ (hc Y y2), fun f _ => submoduleInProof_140 hLeTransIdentity_32 finsuppStrictBound ?_
    (zilberPinkConjectureEqToL M lv.1 expLeNorm) f fun _ => (autInProof_2 D M w).2.2.1.ge trivial, (⨆ k, submoduleInProof_9 M w (D.subMembership 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 addBound.grImpl.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (addBound.grImpl.2.1 i),
    submoduleInProof_140 addBound finsuppStrictBound le_rfl (zilberPinkConjectureEqToL 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg w1Impl _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.existsFderivContDiff D * (W.existsFderivContDiff D + 2) ^ (W.existsFderivContDiff D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (addBound.grImpl.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ submoduleInProof_9 M w (D.subMembership M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, SpecialClosureComplexity.BallDifferentiableOnCondition.baseSubMembershipSubset lv.2.2.1 a, b⟩) m
  choose v hvImpl using (epImpl k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (hvImpl i₀ y t).trans (e₀ k r m y t)⟩,
    polynomialIdentity_7 _ v fun j => ?_⟩
  obtain ⟨u, u1, primrecGtUnpair⟩ := (epImpl _ _ (powMemMul_8 hLeTransIdentity_32 m j)).1
  exact (ext fun y t => by simp only [primrecGtUnpair, map_sum, map_pow, hvImpl] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1
end PureShimura.AuxiliaryModularForms.A
