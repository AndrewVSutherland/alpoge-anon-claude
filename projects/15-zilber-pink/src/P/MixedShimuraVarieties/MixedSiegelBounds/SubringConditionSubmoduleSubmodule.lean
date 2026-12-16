import P.MumfordTateHeights.EffectiveLieBounds.RBoundContainsSpecialLinear2
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringNumberFieldCondition

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.L
open Matrix Complex SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.EffectiveLieBounds
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht rtImpl MvPolynomialAevalCondition matrixInProof_2 submoduleField closedBallMembership idealSpan_2 PrimrecConstCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def SubringConditionSubmoduleSubmodule_2 : Prop := SubringCondition_11 7 fun g r _ 𝔲 D R => ∀ p ∈ detEqUniv g r, ∀ d (t : ℝ), NumberFieldFinrankCondition_4 (rtImpl (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ SiegelOptimalBounds.E 45 R ∧ ∃ T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p, OptimalSubvarieties.TotalDegreeCondition (detNeAlgebraMap g 𝔲 ⊔ closedBallMembership ⊥ T) N
theorem rBoundContainsSpecialLinear_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (X : ThetaValueBounds.Ext) (h0 : submoduleField) (idealIdentity : SubringSubCondition_2) (lc : SubringNumberFieldCondition_4) : SubringConditionSubmoduleSubmodule_2 := by
  classical
  intro g M lv r 𝔲 D R ⟨finiteTypeEqSpec, hn, hα, sp⟩
  have hM : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1
  have hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R := le_trans (Nat.le_add_left _ g) ((SiegelOptimalBounds.rBound 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans finiteTypeEqSpec.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans finiteTypeEqSpec.2
  have R1Impl : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, natDegreeEqQ⟩ := ThetaGaloisOrbits.isAlgebraicLeN G l b
    (idealIdentity g M ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, cardFactorial_4⟩ := PolynomialBounds.elimCard_7 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R finiteTypeEqSpec
  have hAckBound := le_refl R
  have cardFactorial_2 := le_refl (SiegelOptimalBounds.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, eCImpl⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (elimAddCases g r M)) +
    Fintype.card (elimAddCases g r M × elimAddCases g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, toAffinePoint, hc⟩ := ((((ElimInlCondition_2.const C).mul ElimInlCondition_2.idImpl).pow (SiegelOptimalBounds.E 40 R)).add (ElimInlCondition_2.const R)).matrixAckMembership (c' := SiegelOptimalBounds.E 45 R) (by
    rw [← eCImpl, ← eB]; exact (SiegelOptimalBounds.polynomialIdentity_2 (k := 44) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))))
  have M0 := lv.1
  generalize SiegelOptimalBounds.E 40 R = c₁ at lc hc
  generalize SiegelOptimalBounds.E 45 R = c₂ at toAffinePoint
  clear cardFactorial_2 be hR finiteTypeEqSpec lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, subgroupInProof, ⟨s, cc, hs, x0, x1⟩, -⟩ := natDegreeEqQ p pm
  clear natDegreeEqQ
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T subgroupInProof.1)
  have t0 := (valueNonneg_2 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : elimAddCases g r M → ℂ, ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have polynomialMvPolynomial : ∀ i, OptimalSubvarieties.optionEquivLeftEqZero D.α (OptimalSubvarieties.co M T) i = OptimalSubvarieties.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [OptimalSubvarieties.optionEquivLeftEqZero, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, distLeAdd.θ, ← EffectiveLieBounds.mulDivMulLeftEq ((D.sep p pm T subgroupInProof.1).2 ⟨1, one_mem _, T, subgroupInProof, (OptimalSubvarieties.arithmeticActionEqEval T).symm⟩), rtImpl, polynomialMvPolynomial, polynomialMvPolynomial,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ aevalIdentity_26 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := aevalIdentityEqHeight h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, prodEqZero, hβ⟩ := existsSingleInlIdentity hs cc j
    obtain ⟨γ, f, g0Impl, hf⟩ := D.gen T subgroupInProof.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, prodEqZero⟩, ⟨prodEqZero.1.symm, fun S x => (prodEqZero.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, a4Impl⟩ := natAbsEqProd (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (cardFactorial_4 ι R A a x).2) R1Impl
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (polynomialMvPolynomial i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => g0Impl k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at a4Impl
    refine ⟨q, a1, a2, a4Impl ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [a4Impl]
    refine (cardMembership_7 h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [aevalIdentityEqNatAbs h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((aevalIdentityBound_3 h0 y _).trans hh) (aevalIdentityNonneg_2 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, addSubmonoidInProof_2, toAffinePoint_10⟩ := finiteDimensionalLeFinrank_7 k (x := fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (GaloisOrbitLemmas.CardBallCondition.zModEqOne_5 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := existsNumberFieldFinrank K
  have hU : ∀ j, aevalIdentity_26 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (natAbsInProof_3 h0 K (toAffinePoint_10 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (toAffinePoint_10 (some _)) (zpow_mem (toAffinePoint_10 (some _)) _)⟩)
    ⟨subgroupInProof.1, toAffinePoint_10 none, fun i => by rw [rtImpl, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, T, subgroupInProof, (ThetaGaloisOrbits.lieInProof_74 l (subringEqSupport ((toSubmoduleInProof_4 X D.symm).2 R sp)) _ N
    (ThetaGaloisOrbits.lieBound l ThetaGaloisOrbits.subInProof_68 subgroupInProof.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (valueNonneg_2 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) toAffinePoint))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast addSubmonoidInProof_2.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (elimAddCases g r M × elimAddCases g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have a4Impl := Finset.sum_le_card_nsmul Finset.univ (fun i : elimAddCases g r M × elimAddCases g r M => aevalIdentity_26 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (monoLeRfl_2 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (toAffinePoint_10 (some _))
      (zpow_mem (toAffinePoint_10 (some _)) _)).trans (by
      have := aevalIdentityEqNatAbs h0 K (x := u i.2) (toAffinePoint_10 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at a4Impl
  rw [logIdentity_2 h0]
  have ackBound_2 := a4Impl.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 ackBound_2
  change _ + ∑ i : elimAddCases g r M × elimAddCases g r M, aevalIdentity_26 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end MixedSiegelBounds.L
