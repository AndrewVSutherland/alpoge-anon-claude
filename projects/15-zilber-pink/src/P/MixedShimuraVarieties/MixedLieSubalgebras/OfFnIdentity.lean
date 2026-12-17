import P.MixedShimuraVarieties.MixedLieSubalgebras.InfDistCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.ContainsSpecialLinearPolynomial
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open Matrix PureShimura MixedShimura MixedShimura.D MixedShimuraBounds.matrixInProof_16
open PureShimura.AdelicGaloisAction.arithmeticActionSubring (rangeInclusionIdentity)
open SiegelModularVarieties (idealMvPowerSeries_2)
open PureShimuraBounds (subringMvPolynomial mvPowerSeries_3 mvPowerSeries submoduleCompletion casesZero)
open SiegelOptimalBounds (E Le)
open MixedSiegelBounds.S (evalGtIdentity evalIdentity_4)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower
variable {F : ℕ → ℕ} {D : Dt} {R R' : ℕ}

theorem dimBound_3 (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' := ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩,
  fun j => let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem invPosTransLe {P c y} (s : subringMvPolynomial R P) (h : D.KillingFormToSubmoduleCondition P c y) (p : 0 < c) (l : c⁻¹ ≤ R) : mvPowerSeries D R y :=
  have q := (inv_pos.2 p).trans_le l
  ⟨P, s, hcMulLeMulOfNonnegRight a (one_div_pos.2 q) ((one_div _).le.trans (inv_le_of_inv_le₀ p l)) h⟩
theorem containsSpecialLinearPolynomial (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (G : submoduleCompletion F) : SubgroupZModSubalgebraCondition F := by
  have up : ∀ {R k y}, SiegelOptimalBounds.ContainsSpecialLinearImpl R → Le k (E 2 R) y → k ≤ 99 → y ≤ F R := fun b l o =>
    (SiegelOptimalBounds.polynomialIdentity_2 b (l.mono o)).trans (ackBoundPowBound G (m := 0) b le_rfl)
  have A : ∀ {R y}, y ≤ R → Le 0 (E 2 R) y := fun l => .subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 l)
  have n1 : ∀ {R}, Le 0 R 1 := .ackBound
  have n2Impl : ∀ {R}, Le 0 R 2 := .ackBound
  refine ⟨fun D D' E' e R y y' p s s' ⟨P, u, v⟩ ⟨P', u', v'⟩ => ?_, fun g D _ π R τ s hg s2 s4Impl t => ?_⟩
  · have intermediateFieldFrame : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s.1)
    have ce : Le 1 (E 2 R) (Fintype.card (Fin D.n ⊕ Fin D'.n)) := (MixedSiegelBounds.S.ad (A s.2.1.1) (A s'.2.1.1)).lamInProof_2 (by simp)
    have nu := up s.1 (evalGtIdentity (MixedSiegelBounds.S.ad (evalIdentity_4 ce n2Impl) n1) (A le_rfl)) (by norm_num)
    refine invPosTransLe a (P := ⟨AdelicGaloisAction.fromBlocksIdentity e P.1 P'.1, AdelicGaloisAction.fromBlocksIdentity e P⁻¹.1 P'⁻¹.1, by rw [AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, P.mul_inv, P'.mul_inv, AdelicGaloisAction.ShimuraDatumOperations.matrixEqOne_26],
      by rw [AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, P.inv_mul, P'.inv_mul, AdelicGaloisAction.ShimuraDatumOperations.matrixEqOne_26]⟩) (impCastLe (fun i j => ⟨subgroupZModLeX e (fun i j => (u i j).1) (fun i j => (u' i j).1) i j,
        subgroupZModLeX e (fun i j => (u i j).2) (fun i j => (u' i j).2) i j⟩) (rStrictBound G R).le)
      (memPtsSubgroupZMod a.G.f.conjInProof_19 p (one_div_pos.2 intermediateFieldFrame) P P' _ y y' rfl v v') (by positivity) ?_
    rw [inv_div, one_mul, div_div_eq_mul_div, div_one]
    exact_mod_cast nu
  · obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
    have intermediateFieldFrame : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s2.1)
    obtain ⟨c₁, c1, c0, k₁⟩ := SiegelModularVarieties.cardFactorial_3 g (1 / R) (one_div_pos.2 intermediateFieldFrame) R s2.1 hg (by rw [one_div, inv_inv])
    obtain ⟨P, q1Impl, q2Impl⟩ := submoduleMembership_114 a h c0
    have cg : Le 2 (E 2 R) (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) := (evalGtIdentity (MixedSiegelBounds.S.ad (A hg) (A hg)) (MixedSiegelBounds.S.ad (A hg) (A hg))).lamInProof_2 (by simp)
    have nu := up s2.1 (evalGtIdentity (evalGtIdentity (MixedSiegelBounds.S.ad (evalGtIdentity n2Impl (A hg)) n2Impl) (MixedSiegelBounds.S.ad (evalIdentity_4 cg n2Impl) n1)) (evalIdentity_4 (Le.subInProof_2 (j := 0) le_rfl) n2Impl)) (by norm_num)
    refine invPosTransLe a (impCastLe (signIdentity_3 (x := R) P fun k i => ?_) (up s2.1 (MixedSiegelBounds.S.ad (evalGtIdentity (A s2.2.1.1).primrecGtFactorial
      (evalIdentity_4 (MixedSiegelBounds.S.ad (A le_rfl) n1) (A s2.2.1.1))) (MixedSiegelBounds.S.ad (A le_rfl) n1)) (by norm_num))) (q2Impl _ t.1 (k₁ _ t).1) (by positivity) ?_
    · obtain ⟨p, q, o⟩ := q1Impl k i
      obtain ⟨Q, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := s4Impl i p q
      rw [AdelicGaloisAction.arithmeticActionSubring.rangeInclusionEqDerivation] at mulBoundInProof_4
      have := (denIsIntegral R (algebraMap ℚ ℂ (b i p q)) ⟨Q, oneMemPow, powBoundInProof, oneBound, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
        ((congrArg _ mulBoundInProof_4).trans (map_zero _))⟩).1
      rw [map_intCast, Complex.norm_intCast] at this
      rw [o]; exact_mod_cast this
    · rw [inv_div, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 c0).le c1 2) (by positivity)).trans (by exact_mod_cast nu)
theorem ofFnIdentity : SubmoduleCompletionCondition_13 F := by
  rintro ms addBound_3 G red ⟨r1, r2⟩ g r B R hg ⟨s1, s2, s3Impl, s4Impl⟩ N l p n1 h1 ⟨P, u, v⟩ h3 ⟨h4, N', h5, h6Impl⟩
  have intermediateFieldFrame : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s1.1)
  have f1 := (rStrictBound G R).le
  obtain ⟨e, he, ms⟩ := ms g r (1 / R) (one_div_pos.2 intermediateFieldFrame) R s1.1 (by omega) (by omega) (by rw [one_div, inv_inv])
  obtain ⟨H, L, b1Impl, b2Impl, b3Impl⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨w, hw⟩ := ((addBound_3 _ _ _ (PureShimura.L.submoduleSpanInduction h3.2)).2.1 N').1 h6Impl
  have w1Impl := (red B.E _ (dimBound_3 s3Impl (f1.trans (rStrictBound G _).le))).2.1 _ _ N' w (r1 _ _ _ _ _ _ _ B.prodIdentity_2 (dimBound_3 s2 f1) (dimBound_3 s1 f1)
    (r2 g _ _ _ R _ B.singleIdentity_6 (by omega) s2 s4Impl h1.2.1) (invPosTransLe a (impCastLe u f1) v (one_div_pos.2 intermediateFieldFrame) (by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 f1))) (PureShimura.L.submoduleSpanInduction h3.2) hw
  have e1 : 3 ^ e ≤ casesZero F R := (SiegelOptimalBounds.polynomialIdentity_2 s1.1 ((evalIdentity_4 (Le.ackBound (j := 0)) (Le.subInProof_2 (j := 0) he)).mono (by norm_num))).trans
    ((ackBoundPowBound G (m := 0) s1.1 le_rfl).trans (powBoundInProof_28 G (by norm_num) R))
  have e2 : F (F (F R)) ≤ casesZero F R := powBoundInProof_28 G (m := 3) (by norm_num) R
  have e3Impl : 2 ≤ casesZero F R := le_trans (le_trans (by norm_num) s1.1) (powBoundInProof_28 G (m := 0) (by norm_num) R)
  have e4 := (Nat.lt_pow_self (by norm_num)).le.trans e1
  generalize casesZero F R = C at *
  have k : ∀ (z : ℤ) (c d : ℕ), |z| ≤ (c * N ^ d : ℕ) → c ≤ C → d ≤ C → |(z : ℝ)| ≤ C * N ^ C := fun z c d h s t => by
    exact_mod_cast h.trans (Int.ofNat_le.2 (Nat.mul_le_mul s (Nat.pow_le_pow_right n1 t)))
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ C * N ^ C := fun z h => k z _ e (h.trans (by
    exact_mod_cast (Nat.pow_le_pow_left (show N + 2 ≤ 3 * N by omega) e).trans_eq (mul_pow _ _ _))) e1 e4
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => w x.1 x.2, Sum.rec (fun x => y _ (b1Impl _ _ _).1) fun x => k _ _ 2 ((w1Impl _ _).trans (by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))) e2 e3Impl,
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans b2Impl.symm,
    ⟨L, fun k i j => y _ (b1Impl k i j).2, b3Impl⟩, N', hw⟩
end MixedShimuraBounds.C
