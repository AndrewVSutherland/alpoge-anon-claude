import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearCharZero
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearNumberField
import P.SiegelThetaBounds.ThetaNullValues.BinaryPolynomialIsAlgClosedCondition
import P.SiegelModularVarieties.LieNormalizers.ValuationBound
import P.SiegelThetaBounds.IntegralClosureBounds.PderivXOfNePderiv
import P.SiegelThetaBounds.IntegralClosureBounds.MonMultiset
import P.SiegelModularVarieties.ThetaValueFields.AdjoinMembership
import P.SiegelThetaBounds.ThetaMapImages.NatCastMemPowMem
import P.SiegelModularVarieties.ThetaValueFields.MvPolynomial
import P.SiegelThetaBounds.ThetaMapImages.CondMod
import P.SiegelModularVarieties.ThetaValueFields.IsIntegralDistinct
import P.SiegelModularVarieties.ThetaValueFields.SymNatCastMem
import P.SiegelThetaBounds.ThetaCharacteristics.RangeRestrictFieldEquivUnionAssoc
set_option autoImplicit false
noncomputable section
section
namespace SiegelModularVarieties.hPowIdentity_8
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds
theorem existsFactorial : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearNumberField_6 := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => SiegelModularVarieties.hPowIdentity_8.NormedFieldIsUltrametricDistTheory.P.logLeFinrank_2 k⟩
theorem leTransInProof_4 (H : subIff) (withReducibleInProof_9 : H3Impl) : ContainsSpecialLinearCharZero_8 := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ logLeSubmodule hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := withReducibleInProof_9 σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul logLeSubmodule logLeSubmodule)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ logLeSubmodule
  have hP : subringInProof_41 (polynomialMvPolynomial_6 p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (submoduleInProof_10.mprInProof _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have k1Impl := Finset.mem_range.1 hk
      have c : subringInProof_41 (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [polynomialEqRename]
      exact (c.mul (subringInProof_41.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (polynomialMvPolynomial_6 p) = 0 := by rw [aevalEqEval_20, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (polynomialMvPolynomial_6 p)) = aevalDistinct T u := by
    rw [pderivEqPolynomial_5, aevalEqEval_20, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, aevalDistinct]
  have key : ∃ g, subringInProof_41 g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      aevalDistinct T u ^ (2 * Λ.card) * DDImpl δ Λ (aeval x q) = aeval x g := by
    have ssImpl : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, subringInProof_41.mono hq (by simp; omega) (by simp; omega), by simp [DDImpl]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (subringInProof_41.mulEqDiagonal H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← polynomialIdentity_2 δ x (a := none) (b := some i₀) (y := DDImpl δ Λ (aeval x q)) (by simp) h1 (fun i n1 n2Impl => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => n2Impl (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [DDImpl, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [DDImpl]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have powBoundInProof_10 : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left logLeSubmodule 6)
  have b1Impl : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have b2Impl : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (HsImpl.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (HsImpl.existsArithmeticAbelianHeights i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end SiegelModularVarieties.hPowIdentity_8
end

section
namespace SiegelModularVarieties.IntegralClosureBounds
open Polynomial
theorem xMembership_22 (p1 : colIdentityMemValuationSubring) (p3Impl : subIff) (sg : CardCharZeroCondition) (refl : CharZeroAlgebraicIndependent_3) (ext : PtsMatrixCondition) (h4 : CharZeroIsAlgClosedCondition_2) (h6Impl : CharZeroIsAlgClosedCondition_6) (prim : CharZeroIsAlgClosedCondition_41)
    (metricStrictBound : SubsemiringDepCondition) (existsDerivation_5 : CharZeroIsAlgClosedCondition_14) (mulLeMulRightMulLeMul : ContainsSpecialLinearCharZero_8) : ContainsSpecialLinearCharZero_3 := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, mulLeMulRightMulLeMul⟩ := mulLeMulRightMulLeMul R₀ hR
  let xMembership_2 : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (xMembership_2 W + 1) * xMembership_2 W * (2 * xMembership_2 W) + xMembership_2 W ^ c₀
  let f2 : ℕ → ℕ := fun W => xMembership_2 W + (xMembership_2 W + (f1 W + 1) * xMembership_2 W)
  let naturalInProof_76 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let f3Impl : ℕ → ℕ := fun W => naturalInProof_76 W + ((naturalInProof_76 W + f2 W) * naturalInProof_76 W + xMembership_2 W * xMembership_2 W) + (xMembership_2 W + 1) * xMembership_2 W
  have mvPolynomialBound_3 : SiegelOptimalBounds.addSubgroupInProof_6 _ xMembership_2 := (SiegelOptimalBounds.addSubgroupInProof_6.const _).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow 3)
  have b1Impl : SiegelOptimalBounds.addSubgroupInProof_6 _ f1 := (((mvPolynomialBound_3.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul mvPolynomialBound_3).mul ((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul mvPolynomialBound_3)).add (mvPolynomialBound_3.pow c₀)
  have b2Impl : SiegelOptimalBounds.addSubgroupInProof_6 _ f2 := mvPolynomialBound_3.add (mvPolynomialBound_3.add ((b1Impl.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul mvPolynomialBound_3))
  have indepCondition : SiegelOptimalBounds.addSubgroupInProof_6 _ naturalInProof_76 := (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow _).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  have b3Impl : SiegelOptimalBounds.addSubgroupInProof_6 _ f3Impl := (indepCondition.add (((indepCondition.add b2Impl).mul indepCondition).add (mvPolynomialBound_3.mul mvPolynomialBound_3))).add ((mvPolynomialBound_3.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul mvPolynomialBound_3)
  obtain ⟨c, e₁, hc⟩ := b3Impl.ex
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hn₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 0) b₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  clear e₁ b3Impl
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O intermediateFieldInProof_13 B hKInclusion hN hκ hx hJImpl hC hS hO hB logLeFinrank
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (submoduleMatrix_5 T) L κ x
  rw [← hKInclusion] at he hu
  set u := ∑ i, (e i : L) * x i with maxInProof_112
  have hi : IsIntegral (submoduleMatrix_5 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (submoduleMatrix_5 T) intermediateFieldInProof_13 := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : asIdealEqP T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have cardMatrix : u ∈ intermediateFieldInProof_13 := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have toAffinePoint_51 : ∀ i, T i ∈ intermediateFieldInProof_13 := fun i => intermediateFieldInProof_13.algebraMap_mem ⟨T i, intermediateFieldSubsetAdjoinMem T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = xMembership_2 W := ⟨_, rfl⟩
  have w1Impl : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have submoduleExpSym : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have submoduleInProof_20 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans w1Impl
  have hValuationEqMax : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have powBoundInProof : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have injectiveIdentity : HsImpl T u X₂ (2 ^ X) := (HsImpl.mprInProof Finset.univ fun i _ => (((HsImpl.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((Bd.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((Bd.contDiffAtEqFderiv_2 le_rfl).pow le_rfl).mul (Bd.evalEqSuccAbove X₂))).le (by omega))
  obtain ⟨sd, Δ, hAevalGt, -, ⟨b, constantCoeffEqAdd, hb⟩, -⟩ := metricStrictBound _ L T hT u X₂ _ (powBoundInProof X) injectiveIdentity
  rw [hN'] at sd constantCoeffEqAdd
  obtain ⟨a, Δ', rfl, hValueNeZero_15⟩ := (p3Impl _ Δ 0 0 0).2.2 hAevalGt
  obtain ⟨δ, hδ⟩ := existsDerivation_5 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using existsHaveINormal intermediateFieldInProof_13
  have cBImpl : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (submoduleMatrix_5 T) intermediateFieldInProof_13 L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (asIdealEqP T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have toAffinePoint_10 : ∀ m, mon m ∈ intermediateFieldInProof_13 := fun m => mul_mem (prod_mem fun i _ => pow_mem (toAffinePoint_51 i) _) (pow_mem cardMatrix _)
  have sp : ∀ k ≤ N, HsImpl T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (injectiveIdentity.pow k).mono (Nat.mul_le_mul_right _ hk) ((Bd.evalEqSuccAbove X).pow (by omega)).2
  have smImpl : ∀ m, HsImpl T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (HsImpl.inlMemInr Finset.univ fun i _ => ((HsImpl.existsArithmeticAbelianHeights (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => valuationEqMatrix δ ext refl h4 h6Impl hT d0 d1 hN hJImpl hC hS hO hB g hg
    (Δ' ^ (2 * (submoduleRatFunc N t.1).card)) (mul_mem (toAffinePoint_10 m) (pow_mem cardMatrix t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (submoduleRatFunc N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (submoduleRatFunc N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (powBoundInProof _) (powBoundInProof _)) (powBoundInProof (f1 W))
    (((smImpl m).mul (sp t.2 (t.2.2.le.trans cBImpl))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (submoduleRatFunc N t.1).card ≤ X := (cardLeMul_6 N t.1).trans (submoduleExpSym _ _ _ (by omega) (by omega) (by omega))
      have hq : submoduleInProof_10 ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have k1Impl : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have k2Impl : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine xLePow (B := 1) (by positivity) ?_ r1 hValuationEqMax (powBoundInProof X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul k1Impl k2Impl (by positivity) (by positivity)
      have s1 := mulLeMulRightMulLeMul _ L T hT δ 0 d0 d1 u X _ (submoduleRatFunc N t.1) (by omega) (injectiveIdentity.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, q1Impl, q2Impl⟩ := (inlMembership_4 (e := p.1) (m := p.2)).1 hp
          have := submoduleExpSym 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((constantCoeffEqAdd.pow (2 * (submoduleRatFunc N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((Bd.starIdentity X).pow (m := X) (by have := submoduleExpSym 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (Bd.evalEqSuccAbove _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l hG1Impl hG2Impl hF1Impl hMap_2 using main
  have hκ' := subfieldClosureSubfield (algebraicIndependentMatrix hT.1)
  have twoInProof : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have hCardEqBy_16 : Fintype.card μ ≤ naturalInProof_76 W := by
    rw [twoInProof, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, subringInProof_19⟩ := natDegreeNeEval sg (algebraicIndependentMatrix hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.evalIffFilter (mvPolynomialNeZero_15 hJImpl)))
    (fun t => hκ'.evalIffFilter (by rw [map_pow]; exact pow_ne_zero _ (mvPolynomialNeZero_15 hValueNeZero_15))) hG2Impl hMap_2
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (hG1Impl m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (hF1Impl m t)).2 s).trans (((Bd.contDiffAtEqFderiv_2 (Y := X) (by omega)).mul ((Bd.contDiffAtEqFderiv_2 (Y := X) (by omega)).mul
        ((Bd.starIdentity _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [twoInProof]; simpa using logLeFinrank)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have hIntermediateFieldEqSumMem : Ψ ∈ intermediateFieldInProof_13 := sum_mem fun m _ => mul_mem (intCast_mem _ _) (toAffinePoint_10 m)
  have addSubmonoidInProof_2 : aevalDistinct T u ∈ intermediateFieldInProof_13 := by
    rw [aevalDistinct, mvPolynomialEqSupport_3]; exact sum_mem fun i _ => mul_mem (intermediateFieldInProof_13.algebraMap_mem _) (pow_mem cardMatrix i)
  have hValueNonneg_93 : Ψ ≠ 0 := fun e => z0 (oneIdentity_49 hT.1 u D₀ z e)
  have insertSubring := HsImpl.mprInProof Finset.univ fun m _ => ((HsImpl.natAbsMvPolynomial (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast subringInProof_19 m)).mul (smImpl m)
  refine ⟨⟨Ψ * aevalDistinct T u, mul_mem hIntermediateFieldEqSumMem addSubmonoidInProof_2⟩, fun e => mul_ne_zero hValueNonneg_93 (aevalNeZero_11 u) (congrArg Subtype.val e),
    (insertSubring.mul sd).mono (le_of_eq (by ring)) ((((Bd.contDiffAtEqFderiv_2 hCardEqBy_16).mul ((((Bd.contDiffAtEqFderiv_2 hCardEqBy_16).mul (Bd.evalEqSuccAbove _)).pow hCardEqBy_16).mul (Bd.evalEqSuccAbove _))).mul
      ((Bd.starIdentity X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := valuationInProof_10 hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.valuationLtOne_5 δ hT.1 d0 d1
  have elimInr_5 : ∀ (g : L ≃ₐ[submoduleMatrix_5 T] L), ∀ a ∈ subringInProof_15 T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.subringInProof_15 (subringMembership_9 (g : L →+* L) (commutesSubgroupEquivEq g) ha))
  have valuationBound_4 := eraseBound (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => elimInr_5 _ _ injectiveIdentity.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ subringInProof_15 T := mul_mem insertSubring.1 (pow_mem injectiveIdentity.1 i)
      obtain ⟨b, hb⟩ := d.totalDegreeEqAeval hB M ⟨_, mul_mem hIntermediateFieldEqSumMem (pow_mem cardMatrix i)⟩ fun σ => hO.subringInProof_15 (subringMembership_25 σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.evalEqZero_6 δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => elimInr_5 _ _ m1) hb fun k hk => ?_
      have e1 : DDImpl δ (submoduleRatFunc N k) (Ψ * u ^ i) = ∑ m, (z m : L) * DDImpl δ (submoduleRatFunc N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, mulIdentity_324 δ (δ.map_intCast _)]
      have e2 : DDImpl δ (submoduleRatFunc N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (DDImpl δ (submoduleRatFunc N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [inductionOnEmptyEq δ _ (minpolyIdentityMinpolyEq δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.aIdentity k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (oneBound_70 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, mvPolynomialSubring, hs⟩ := aevalIff_37 (K := submoduleMatrix_5 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at mvPolynomialSubring
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), mvPolynomialSubring, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans valuationBound_4
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (elimInr_5 _ _ injectiveIdentity.1)) ((O.valuation_le_one_iff _).1 (elimInr_5 (g' * g ι) _ injectiveIdentity.1))
end SiegelModularVarieties.IntegralClosureBounds
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open NumberField
theorem leTransMulIdentity : ContainsSpecialLinearMulIdentity := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y mulIdentity hMap_6 inlInr_2 hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : mulIdentity.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd inlInr_2 (Nat.prod_primeFactors_dvd mulIdentity)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ mulIdentity.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) inlInr_2.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have c3Impl : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have ofNatCond : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans c3Impl)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have ofNatCond_2 := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul c3Impl ofNatCond)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at ofNatCond_2
  have dvdRflAlg : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMap_6 5)
  nlinarith
end SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.I
open MvPolynomial
open SiegelModularVarieties.IntegralClosureBounds
theorem leTransAeval (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (st : IntegralClosureBounds.CharZeroIsAlgClosedCondition_4) : ContainsSpecialLinearCharZero_2 := fun m R₀ hR _ => ⟨5, SiegelOptimalBounds.cardLeMinpoly 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX hZImpl f hf e => by
  have a1 := mulMemAMembershipMem h
  have v : ∀ φ : subringInProof_12 T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [algebraMapInProof_2 φ (pow_mem (natCast_mem _ N) _) (aevalMemAdjoin _ a1 f), valuationEqUnder φ (natCast_mem _ N),
      mvPolynomialIdentity_3 φ a1]
    simp
  have k1Impl := Nat.mul_le_mul_right Y hX
  have k2Impl : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ hZImpl)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (finrankPos h (mul_mem (pow_mem (natCast_mem _ N) _) (aevalMemAdjoin _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans k2Impl) k2Impl
    (by rw [v, funext h.optionEquivLeftEqAeval, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (normLePow_5 h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem existsCharZeroIsAlgClosed_5 (r : ContainsSpecialLinearCharZero_2) : ContainsSpecialLinearCharZero_10 := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 1 hg₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 1) b₁)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h x2Impl hZImpl => ?_⟩
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ hZImpl⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, submoduleInProof_10 f D B → submoduleInProof_10 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) hRLeY _ (((p.mono d le_rfl).intermediateFieldGt (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := submoduleInProof_10.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (submoduleMemCard T I.u)) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (submoduleMemCard T I.u')) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).intermediateFieldGt (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).intermediateFieldGt (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨q1Impl, q2Impl, q3Impl, h1, h2, h3, h4, q⟩
    refine ⟨q1Impl, q2Impl, q3Impl, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (submoduleInProof_10.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := q3Impl c
      have := q3Impl c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end SiegelModularVarieties.GaloisOrbitLemmas.I
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Filter Topology
theorem polynomialIdentityRepeat (p3Impl : IntegralClosureBounds.subIff) (h3 : IntegralClosureBounds.H3Impl) (metricStrictBound : IntegralClosureBounds.SubsemiringDepCondition) : ContainsSpecialLinearCharZero_5 := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hq₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have maxNonnegative : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, mvPolynomialInProof_8 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have submoduleMatrix_6 : ∀ k, (N k * T 0 ^ e k : L) ∈ submoduleMatrix_5 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (intermediateFieldSubsetAdjoinMem T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, IntegralClosureBounds.asIdealEqP T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold IntegralClosureBounds.asIdealEqP
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := submoduleMatrix_5 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (submoduleMatrix_5 T) {b k}).algebraMap_mem ⟨_, submoduleMatrix_6 k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd valuationLtOne_3 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ hAevalGt withReducibleInProof_11 withReducibleInProof_10 withReducibleInProof_12 using fun k => (metricStrictBound _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, finiteIndexInProof_19, hJImpl⟩ := (p3Impl _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => hAevalGt k)
  have J0Impl : J ≠ 0 := fun h => hJImpl (h ▸ dvd_zero _)
  have hPowEqDvdProdOfMem : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => finiteIndexInProof_19 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have singleIdentity : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, mvPolynomialInProof_117 n (s k) ∣ mvPolynomialInProof_117 n (X 0) ^ e k := fun k => by
    have : IsUnit (mvPolynomialInProof_117 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have factorialBound : ∀ k i, i ≤ Y + 1 → mvPolynomialInProof_117 n (s k) ^ i * mvPolynomialInProof_117 n (Δ k) ∣ mvPolynomialInProof_117 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (hPowEqDvdProdOfMem k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := singleIdentity k
    omega
  have fs : ∀ k, mvPolynomialInProof_117 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (injectiveMvPolynomial_5 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let mvPolynomialInProof_56 : MvPolynomial (Fin (n + 1)) ℤ →+* subringInProof_12 T := (mvPolynomialInProof_8 T).codRestrict _ (aevalMemAdjoin _ (aMembershipSubringMembershipMem T))
  have ev : ∀ k (x : subringInProof_12 T), ((((p k).map mvPolynomialInProof_56).eval x : subringInProof_12 T) : L) = Polynomial.aeval (x : L) (minpoly (submoduleMatrix_5 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map mvPolynomialInProof_56)).eval x : subringInProof_12 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (submoduleMatrix_5 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← valuationLtOne_3,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ mvPolynomialInProof_56 (subringInProof_12 T).subtype x, Polynomial.hom_eval₂ _ mvPolynomialInProof_56 (subringInProof_12 T).subtype x⟩
  have rtImpl : ∀ k, ((p k).map mvPolynomialInProof_56).eval ⟨u k, (h k).2.1.aMembership⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X),
    mvPolynomialInProof_117 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (injectiveMvPolynomial_5 n)).2 (mul_ne_zero (X_ne_zero _) J0Impl)),
    fun k => ?_, fun k => ?_⟩, hJImpl, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (factorialBound k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := withReducibleInProof_12 k (p k) (valuationLtOne_3 k)
    obtain ⟨c, hc⟩ := factorialBound k 1 (by omega)
    have := congrArg (fun r => (r.map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (mvPolynomialInProof_117 n (s k)) * (A.map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (mvPolynomialInProof_117 n)).comp (Polynomial.C (mvPolynomialInProof_117 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have b1Impl : ∀ k, submoduleInProof_10 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : IntegralClosureBounds.asIdealEqP T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (withReducibleInProof_11 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have b2Impl : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (p3Impl _ J _ _ 0).2.1 a₀ (finiteIndexInProof_19 ▸ (submoduleMemCard Finset.univ b1Impl).mono b2Impl ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two b2Impl
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp mvPolynomialInProof_56 = mvPolynomialInProof_8 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [aevalIdentity_32, aeval_X, valInProof φ (aMembershipSubringMembershipMem T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (rtImpl k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← valInProof φ (h k).2.1.aMembership, ← hy, map_zero] at e2
    have e3Impl : eval (padicIntDistinct fun i => val φ (T i)) (mvPolynomialInProof_117 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (evalIdentity_247 _) _).trans (maxNonnegative _ k)
    simp only [SequenceOfBlowupsCondition.subInProof_4, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, evalIdentity_247, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e3Impl]
    rwa [Polynomial.eval_map]
  · have gAImpl : g (u k) ∈ subringInProof_12 T := valuationSubringMemComapMem (g : L →+* L) (commutesSubgroupEquivEq g) (h k).2.1.aMembership
    have isUnitDet_2 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, commutesSubgroupEquivEq]; ring
    have g0Impl : g (u k) - u k ≠ 0 := by
      rw [isUnitDet_2, ← maxNonnegative]; exact mul_ne_zero (sub_ne_zero.2 hg) ((subfieldClosureSubfield hT.1).evalIffFilter (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map mvPolynomialInProof_56).binomExpansion ⟨u k, (h k).2.1.aMembership⟩ (⟨_, gAImpl⟩ - ⟨u k, (h k).2.1.aMembership⟩)
    rw [add_sub_cancel, rtImpl] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have differentiableOnGtEval : IntegralClosureBounds.aevalDistinct T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ g0Impl (by unfold IntegralClosureBounds.aevalDistinct; linear_combination -hc')
    obtain ⟨b', hb', evalIdentity⟩ := withReducibleInProof_10 k
    obtain ⟨r, hr⟩ := hPowEqDvdProdOfMem k
    have e4 := congrArg (mvPolynomialInProof_8 T) hr
    simp only [map_mul, map_pow, aevalIdentity_32, aeval_X] at e4
    refine ⟨-(mvPolynomialInProof_8 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aevalMemAdjoin _ (aMembershipSubringMembershipMem T) _) c.2) hb'.aMembership),
      a₀ + 1, ?_⟩
    rw [differentiableOnGtEval, isUnitDet_2] at evalIdentity
    simp only [map_mul, map_pow, maxNonnegative]
    simp only [aevalIdentity_32, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * evalIdentity - (T 0 * aeval T J ^ a₀) * e4
end SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.I
open Filter Topology Matrix MvPolynomial
open SiegelModularVarieties.SequenceOfBlowupsCondition SiegelModularVarieties.IntegralClosureBounds
variable {g M : ℕ}
theorem matrixSubmodule_6 (l2Impl : TendstoFilterCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (caImpl : SequenceOfBlowupsCondition.SubmoduleCharZeroCondition_2) (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (prodEqMul : SequenceOfBlowupsCondition.AlgebraicNumbersIsCMCondition) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring)
    (matrixInProof_30 : IntegralClosureBounds.PtsMatrixCondition) (d1 : SupIdentityCondition) (d2 : MapsToCondition) (pr : MvPolynomialSubgroupCondition_8) (re : ContainsSpecialLinearCharZero_2) (aevalNeEval : ContainsSpecialLinearCharZero_5) (op : CharZeroIsAlgClosedCondition_5) : SubringContainsSpecialLinear_10 :=
    fun g M m n lv R₀ hR hnGe hm₀ hn₀ => by
  classical
  choose 𝓔 subalgebraInProof_4 E1Impl E2 using hnGe.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨matrixInProof_11, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := aevalNeEval n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, submoduleInProof_10 (MvPolynomial.X (none : Option (toLexInProof g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, submoduleInProof_10 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨SiegelOptimalBounds.submoduleMvPolynomial_10 _ (by omega), fun c₀ f hf =>
        SiegelOptimalBounds.matrixInProof_46 (subalgebraInProof_4 c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * matrixInProof_11), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 1 hn₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 1 hm₀)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 1 hnGe.1.le.1)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 1 (le_refl R₀))
    have b4Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 1) b₁)
    have pointSubmoduleLePow := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 1) b₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible exact b4Impl _
      | with_reducible exact pointSubmoduleLePow _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hZImpl => ?_⟩
  have x2Impl := D.two
  have finsuppAntidiagIffDegree : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * matrixInProof_11) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := mulMemAMembershipMem D.mod
  have MvPolynomialCondition_2 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have polynomialInProof : ∀ j, cond j τ' τ ∈ pNeEval g ∧ spanBound M (cond j τ' τ) c₀ ≠ 0 ∧
      matrixIdentity_3 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have hLocIdentity_2 := D.loc.2.2.2.2.1
  obtain ⟨y1Impl, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self x2Impl).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : toLexInProof g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (x2Impl.trans xl) xl
    (pow_mul X _ matrixInProof_11 ▸ (finsuppAntidiagIffDegree (by omega)).trans hZImpl) _ (submoduleRename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le x2Impl fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finrankPos D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have pointSubmodule : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have hSubmoduleIdentity_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((submoduleInProof_10.X 0).mul q2Impl).mono (pointSubmodule.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := linearIndependentMemSubmodule matrixInProof_30 op D.mod (Q := Q) (fun φ i => q5 φ i _ (by
    simp [algebraMapInProof_2 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) MvPolynomialCondition_2 (sub_eq_zero.1 (by
      simpa using R I.u _ y1Impl (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, hLocIdentity_2, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, hBLeMax, hCLeMax⟩ := nz D.ty a1
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := prodEqMul g M 𝒯 lv c₀ T₀ ((hT _).2 hBLeMax)
  have n0 : ∀ p ∈ MvPolynomialAevalCondition T ξ, eval p.1 (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, evalEqAeval_3, map_mul, aeval_X, e, algebraMapInProof_2 φ (a1 _) (aevalMemAdjoin _ a1 G)] at h
    exact h2 _ ▸ hCLeMax φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have comapIffValuation := fun j => b.valuationIdentity_6 c0 caImpl withReducibleInProof_5 U (Γ := subgroupInProof_6 g M) (u1 ▸ inf_le_left) (by
    rw [primrecGtUnpair, wittVector]; exact fun _ h _ h' => submoduleIdentity_183 l2Impl a2 j2Impl lv h h') q3Impl
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have analyticAtGtPolynomial : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => analyticAtGtPolynomial _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => analyticAtGtPolynomial _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← E1Impl c₀ _ (polynomialInProof j).1 (polynomialInProof j).2.1 f hf, (polynomialInProof j).2.2, ← hLocIdentity_2]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [mvPolynomialIdentity_3 φ a1, ← funext h2, valueEqZero_2, aeval_rename] at this
        rw [← this, ← hLocIdentity_2, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, hBLeMax, n0 p hp.2 h j⟩
      rw [primrecGtUnpair, wittVector]
      exact ⟨_, submoduleEqElim_8 j2Impl hBLeMax.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [primrecGtUnpair, wittVector] at comapIffValuation
  have p0 : (padicIntDistinct fun i => val ev (T i), S) ∈ MvPolynomialAevalCondition T ξ := ⟨ev, rfl, fun i => (D.mod.optionEquivLeftEqAeval i).symm⟩
  have p1' : eval (padicIntDistinct fun i => val ev (T i)) (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 := fun h => q1Impl (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (hSubmoduleIdentity_4 Z ((finsuppAntidiagIffDegree (by omega)).trans hZImpl)) ((evalEqAeval_3 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := linearIndependentIdentity l2Impl a2 j2Impl withReducibleInProof_5 c0 c2 d1 d2 pr lv q1Impl (size p1 (submoduleRename (hSubmoduleIdentity_4 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self x2Impl).le) (finsuppAntidiagIffDegree (Nat.le_add_right _ _))))
    ((p1 _ J _ _ q2Impl).1.trans (finsuppAntidiagIffDegree (by omega))) q3Impl q4Impl (finsuppAntidiagIffDegree (by rw [Fintype.card_fin]; omega)) q6 b
    (fun p hp => ⟨hp.1.trans hLocIdentity_2, hp.2⟩) comapIffValuation (v₀ := fun j => isTranscendenceBasisEqTrdeg (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, submoduleEqElim_8 j2Impl hBLeMax.1 (polynomialInProof j).1 (polynomialInProof j).2.1 (polynomialInProof j).2.2 (n0 _ p0 p1' j)⟩
  have dbImpl := ((d2 g).2.2.2 fun j => isTranscendenceBasisEqTrdeg (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (dbImpl false)).trans ((j2Impl g).1 τ D.loc.1),
    (congrArg sym (dbImpl true)).trans ((j2Impl g).1 τ' D.loc.2.1), rfl⟩
end SiegelModularVarieties.GaloisOrbitLemmas.I
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13 castAddNatAdd)
open SiegelModularVarieties.IntegralClosureBounds (IC subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)
variable {g M m n : ℕ}
theorem dLePow_2 (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have b1Impl : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b2Impl : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b3Impl : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have b4Impl : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (ThetaGaloisAction.univIdentitySupIdentityEq (by positivity) b1Impl m)
  have pointSubmoduleLePow : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := ThetaGaloisAction.singleEqMul hW b1Impl (ThetaGaloisAction.ofIsomorphicEquiv hW (by positivity) b3Impl (ThetaGaloisAction.ofIsomorphicEquiv hW h3 b1Impl b2Impl))
  have phiInProof : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.univIdentitySupIdentityEq (by positivity) (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.singleEqMul hW b4Impl pointSubmoduleLePow) b3Impl) c) (Nat.le_add_right _ _),
    ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.ofIsomorphicEquiv hW (by positivity) (hk.trans (ThetaGaloisAction.bLePow_2 hW k))
      (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.ofIsomorphicEquiv hW (by positivity) (ThetaGaloisAction.singleEqMul hW b4Impl phiInProof) pointSubmoduleLePow) phiInProof)) (Nat.le_add_left _ _)⟩
theorem aIdentityDecayLog (l2Impl : TendstoFilterCondition) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (h3 : IntegralClosureBounds.H3Impl) (subgroupInProof_2 : MumfordTateBounds.subgroupInProof_6) (decayLog : SiegelOptimalBounds.ValuationConditionPolynomial) : SubringConditionMvPolynomial := by
  rintro g M m n - R₀ hR ⟨valuationLtOne, evalMemMul, -⟩ hm₀ -
  have hM := valuationLtOne.aIdentity
  have hC := decayLog g M R₀ valuationLtOne
  obtain ⟨e, e₁, he⟩ := dLePow_2 m R₀ (SiegelOptimalBounds.E 4 R₀)
  refine ⟨e, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 4 hm₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 4 (le_refl R₀))
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) (le_refl (SiegelOptimalBounds.E 4 R₀)))
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ subringInProof_17 hX hY submonoidEnd_2 W hW p hp ⟨q, a, q0, q1Impl, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := submonoidEnd_2.pts p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, finSuccEquivIdentity]
  have hvImpl : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ N) (aMembership_5 subringInProof_17.pos (subringInProof_17.hs i).1), IntegralClosureBounds.padicValNatIdentity, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a4Impl⟩ := h3 _ L T subringInProof_17.basis _ (subringInProof_17.hs i).1
      have ackBound_2 := evalEqZero_18 φ (subringInProof_17.hs i).aMembership (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hvImpl] at ackBound_2
      have := ThetaGaloisAction.isIntegralLeNatDegree a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a4Impl _ _ (one_le_pow₀ one_le_two) (subringInProof_17.hs i) k)).1) _ ackBound_2
      exact ⟨this.1, this.2.trans (a2 ▸ finrankPos subringInProof_17 i)⟩
  obtain ⟨k, k1Impl, k2Impl, k3⟩ := ThetaGaloisAction.finrankEqLog_2 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast subringInProof_17.pos.ne')
  have k4 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (k3 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hinImpl : MumfordTateBounds.subalgebraInProof M k (linearIndependentIff p.2) := ⟨hτ, k1Impl, hz ▸ k4 _, fun c₁ c => by
    have := div_mem (k4 (I.u c)) (k4 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, matrixIdentity_3, matrixIdentity_3, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : MumfordTateBounds.DerivationMvPolynomialCondition M k (linearIndependentIff p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / spanBound M (linearIndependentIff p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← matrixIdentity_3, ← (hr c).1, mul_assoc]
    refine ⟨k3 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have mvPolynomialInProof_9 : ∀ x ∈ subringInProof_12 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [IntegralClosureBounds.valInProof _ hx, IntegralClosureBounds.valInProof _ hx]; rfl
    have b1Impl := (subringInProof_17.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [mvPolynomialInProof_9 _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [mvPolynomialInProof_9 _ (subringInProof_17.hs _).aMembership, hvImpl] at b1Impl
    have b2Impl : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1Impl.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, n2Impl⟩ := he X Y _ W hX hY hW (by simpa using k2Impl)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := evalMemMul _ k _ hinImpl ho
  obtain ⟨γ, hγ⟩ := valuationLtOne.red.1 _ hτ
  obtain ⟨i1Impl, i2Impl⟩ := (subgroupInProof_2 g γ _).2 M _ _ k valuationLtOne.base hM hinImpl
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [castAddNatAdd, show sym (submoduleInProof_13 γ (symSubmatrix false p.2.1)) = _ from symIdentity_2 (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ hτ).1.1]
  exact ((hC _ k _ (valuationLtOne.red.2.1 _ hγ) i1Impl (i2Impl _ ho) i j).trans n2Impl).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end SiegelModularVarieties.GaloisOrbitLemmas.R
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13 castAddNatAdd)
open SiegelModularVarieties.IntegralClosureBounds (IC subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)
variable {g M m n : ℕ}
theorem powBoundInProof_1903 (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := ThetaGaloisAction.univIdentitySupIdentityEq (by positivity) (ThetaGaloisAction.ofIsomorphicEquiv hW (Nat.cast_nonneg l) (ThetaGaloisAction.bLePow_2 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.bLePow_2 hW (m + 1)) (ThetaGaloisAction.singleEqMul hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.bLePow_2 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem powBoundPolynomialIdentity (H : MatrixSubmoduleCondition_2) : ContainsSpecialLinearCharZero_11 := by
  intro g M m n expInProof_148 hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := powBoundInProof_1903 g m
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hm₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G subringInProof_17 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ expInProof_148
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := injectiveMatrixSubgroupEq H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := injectiveMatrixSubgroupEq H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := aMembership_35 hM h4 hl (hPowIdentity_8.mulGt_6 s1 N) fun b c hc => by rw [s2 b c hc]; exact subringInProof_17.hs _
  obtain ⟨-, p'⟩ := aMembership_35 hM h4 hl (hPowIdentity_8.mulGt_6 t1 N) fun b c hc => by rw [t2 b c hc]; exact subringInProof_17.hs _
  obtain ⟨n1, n2Impl⟩ := hc X l hX
  have toNNRealSubmodule : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two n2Impl
  let x : (Fin m ⊕ Unit) ⊕ ((idealMvPowerSeries_2 g → Fin (4 * l)) ⊕ (idealMvPowerSeries_2 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a subringInProof_17.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨b1Impl, b2Impl⟩ := eMembership_9 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, b3Impl⟩ := eMembership_9 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ subringInProof_17.pos (hx (.inl (.inl i))), b1Impl k, b2Impl a, b3Impl a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (subringInProof_17.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) toNNRealSubmodule
    · exact (p' _).mono (by omega) toNNRealSubmodule
end SiegelModularVarieties.GaloisOrbitLemmas.R
end

section
namespace SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
open Matrix Complex SiegelModularVarieties.colIdentityMemValuationSubring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.IntegralClosureBounds (submoduleMatrix_5)
theorem subalgebraLeFinrank (uniformPoints_3 : SubringSpanBoundCondition) (aut : F.SubfieldCountableCondition) (t0 : InlInrCondition_2) : BinaryPolynomialIsAlgClosedCondition_2 := by
  intro g M m n lv R₀ hR hnGe _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + (8 * M ^ 2 + 7 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)))), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hnGe.1.subalgebraBound_2)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hnGe.1.le.1)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G finsuppAntidiagIffDegree logLeSubmodule analyticAtInProof ⟨⟨s1, s2, n1, n2Impl, ez, euImpl⟩, rtImpl, subIsSymm⟩
  have lieInProof_7 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨lieInProof_7.ne'⟩
  have pr := isPrimitiveRoot lieInProof_7
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := finsuppAntidiagIffDegree.basis.isAlgebraic_field
  have toXInProof : Countable (submoduleMatrix_5 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have algebraMapInProof : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (submoduleMatrix_5 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [rtImpl, rtImpl, matrixEqPow_4, matrixEqPow_4, zpow_natCast, e])⟩)
  have f2 : ∀ (U : LtImpl g → L) τ, (∀ a, G.j (U a) = detNeAlgebraMap l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    hPowIdentity_8.rangeInProof_31 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact dvdDvdEq t0 analyticAtInProof _ _ fun i => ⟨b i, by simp⟩)
  have f3Impl := ((f1.union (f2 _ _ fun a => (subIsSymm a).1)).union (f2 _ _ fun a => (subIsSymm a).2)).to_subtype
  let E := IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (submoduleMatrix_5 T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPositionImpl.K, ← Set.union_assoc, ← Set.union_assoc]
  have contDiffAtInProof : FiniteDimensional (submoduleMatrix_5 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have addSubmonoidInProof_2 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := rankLeAdjoin (D := Fin (32 * l ^ 2) × Dt g M l × Dt g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = mapDomainEqDegree c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = mapDomainEqDegree c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := existsAutFieldRange aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := existsElimPowBound uniformPoints_3 t0 lv analyticAtInProof s1 n1 (σ := s) (ez ▸ fx _) fun c => (euImpl c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := existsElimPowBound uniformPoints_3 t0 lv analyticAtInProof s2 n2Impl (σ := s) (ez ▸ fx _) fun c => (euImpl c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, rtImpl, matrixEqPow_4, map_zpow₀, e],
        fun a h => by rw [hs, (subIsSymm a).1, hd], fun a h => by rw [hs, (subIsSymm a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (submoduleMatrix_5 T) E K, (Module.finrank_mul_finrank (submoduleMatrix_5 T) E K).ge.trans ?_⟩
  have b1Impl : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have b2Impl : Fintype.card (Dt g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left b1Impl _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (finsuppAntidiagIffDegree.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1Impl (Nat.mul_le_mul b2Impl b2Impl)))
end SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
end
