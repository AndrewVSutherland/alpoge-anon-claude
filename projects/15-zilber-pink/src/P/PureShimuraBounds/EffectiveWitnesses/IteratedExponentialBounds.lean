import P.PureShimuraBounds.EffectiveWitnesses.IntermediateFieldCondition
import P.SiegelModularVarieties.PureShimuraAssembly.OneMvPowerSeries
import P.PureShimuraBounds.EffectiveWitnesses.TwoPosLtTwoPowSelf
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open Matrix Finset PureShimura PureShimura.PadicFrobenius PureShimura.PowerSeriesExpansions PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition

theorem isIntegralEqAdd {X : ℝ} (h : 2 ≤ X) {a b c : ℕ} (e : a + b ≤ c) : a * X ^ b + 1 ≤ X ^ c :=
  (finrankEqSubmodule h a b).trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem algebraMapIdentity {X : ℝ} (h : 2 ≤ X) {m c : ℕ} (e : m ≤ c) : m + 1 ≤ X ^ c := by simpa using isIntegralEqAdd h (a := m) (b := 0) e
theorem Q.matrixAckMembership {X : ℝ} (h : 2 ≤ X) {m j b c : ℕ} {z} (u : Q m (X ^ b) j z) (e : (2 * m + 3) ^ j + b ≤ c) : TrdegGeneralTypeCondition (X ^ c) z :=
  hsCard u (by have := isIntegralEqAdd h e; push_cast at this; linarith)
theorem Q.subringLinearMap {X : ℝ} (h : 2 ≤ X) {m b c : ℕ} {z} (u : TrdegGeneralTypeCondition (X ^ b) z) (e : b ≤ c) : Q m (X ^ c) 0 z :=
  hsCard u (by rw [pow_zero, one_mul]; exact pow_le_pow_right₀ (by linarith) e)
theorem pNeNatDegree_3 {R : ℕ} {z : ℂ} (h : IsAlgebraicSubringCondition R z) : TrdegGeneralTypeCondition (R + 1) z := by
  obtain ⟨P, p0, -, c, e⟩ := h
  refine leadingCoeffPolynomial_2 ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 p0) (fun i => ?_) ((Polynomial.eval_map_algebraMap P z).trans e)
  rw [Polynomial.coeff_map]
  refine ⟨isIntegral_algebraMap, fun σ => ?_⟩
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  have : |(P.coeff i : ℝ)| ≤ R := by exact_mod_cast c i
  linarith [Real.add_one_le_exp (R : ℝ)]
theorem hAuxBnd {R : ℕ} (b : ContainsSpecialLinearImpl R) : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ A 1 R :=
  ⟨(addLePow_51 b).1, (addLePow_51 b).2.1, (addLePow_51 b).2.2.trans (PureShimuraBounds.N.factorialBound R)⟩
theorem mulLeAdd_39 (k R : ℕ) : 2 * A k R ≤ A (k + 1) R := ((symDistinct _).trans (PureShimuraBounds.N.factorialBound _)).trans_eq (Function.iterate_succ_apply' _ k R).symm
theorem monotoneInProof_52 (R : ℕ) : Monotone (A · R) := monotone_nat_of_le_succ fun k => (Nat.le_mul_of_pos_left _ two_pos).trans (mulLeAdd_39 k R)
theorem aevalIff_2 : SubmoduleMatrixCondition_4 := fun σ τ _ _ R x z X b c h hx rtImpl i => by
  obtain ⟨P, psImpl, e, t, n⟩ := rtImpl (i, ())
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, addBound⟩ := hAuxBnd b
  have := lIdentity b
  have F := castNonnegLeMulOfOneLeLeft (algebraMapIdentity h (le_refl (2 ^ R ^ 3)))
  have U := mapSumSumGt (σ := Unit) (k := R + 1) F (sq2Impl b (by omega) le_rfl)
  let y : σ × Unit ⊕ Unit → Polynomial ℂ := Sum.elim (fun a => .C (x a.1)) fun _ => .X
  have ev : ∀ t, (P.eval₂ Polynomial.C y).eval t = PureShimuraBounds.ev (x, t) P := fun t =>
    (MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) _ _ _).trans (MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => Polynomial.eval_C)
      (funext (Sum.forall.2 ⟨fun _ => Polynomial.eval_C, fun _ => Polynomial.eval_X⟩)) rfl)
  have k := U.ev (j := 0) (PowerSeries.C (R := ℂ)) (x := Polynomial.coeToPowerSeries.ringHom ∘ y) psImpl.1 (sq2Impl b le_rfl (by
    simpa [LstSubgroupCondition.ι] using c)) (fun μ => monomialInProof_3 F 0 (.subringLinearMap h (hsCard (pNeNatDegree_3 (psImpl.2 μ)) (algebraMapIdentity h le_rfl)) (by omega))) (Sum.forall.2
      ⟨fun a => (congrArg (T _ _ _) (Polynomial.coe_C (x a.1))).mpr (monomialInProof_3 F 0 (.subringLinearMap (b := 1) h ((pow_one X).symm ▸ hx _) (by omega))),
        fun _ => (congrArg (T _ _ _) Polynomial.coe_X).mpr (monomialInProof_3 F _ F.ackMembership)⟩)
  rw [← show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = PowerSeries.C from RingHom.ext Polynomial.coe_C,
    ← MvPolynomial.eval₂_comp_left] at k
  have n1 := ackBound b le_rfl (show 2 * (0 + 2 * R + 1) ≤ R ^ 3 by omega)
  refine hsCard (pNeNatDegree (P := P.eval₂ Polynomial.C y) (n := R + 1) (fun q => n (by rw [← ev, q, Polynomial.eval_zero])) (Nat.lt_succ_of_le
    ((MvPolynomial.aeval_natDegree_le P psImpl.1 y (Sum.forall.2 ⟨fun _ => (Polynomial.natDegree_C _).trans_le zero_le_one,
      fun _ => Polynomial.natDegree_X_le⟩)).trans_eq (mul_one R))) (fun l => (congrArg (TrdegGeneralTypeCondition _) (Polynomial.coeff_coe _ l.1)).mp
        ((k _ ((Finsupp.degree_single _ _).trans_lt l.2)).matrixAckMembership h le_rfl))
    ((ev _).trans e)) (isIntegralEqAdd h ?_)
  omega
theorem mvPowerSeriesDegree (pts : FamIsAlgClosedCondition) : MvPowerSeriesDegreeCondition := fun D C s K N g R fd b c smImpl d J ⟨n, υ, _, primrecGtEncode, _, _, efImpl, pr⟩ _ l X x ψ W h _ f hf i ν e => by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, addBound⟩ := hAuxBnd b
  have := lIdentity b
  have n1 := ackBound b le_rfl (show 2 * ((J + 2) * (2 * R + 13)) ≤ R ^ 3 by
    have := Nat.mul_le_mul (show J + 2 ≤ 3 * R by omega) (show 2 * R + 13 ≤ 3 * R by omega)
    rw [mul_mul_mul_comm] at this; omega)
  have : A 1 R ≤ A 4 R ∧ A 4 R ≤ A 5 R ∧ 2 * A 5 R ≤ A 7 R := ⟨monotoneInProof_52 R (by omega), monotoneInProof_52 R (by omega), (mulLeAdd_39 5 R).trans (monotoneInProof_52 R (by omega))⟩
  refine (powLePowRightTwoPos (J := J) (castNonnegLeMulOfOneLeLeft (algebraMapIdentity h (show 2 ^ R ^ 3 ≤ A 5 R by omega))) (fun _ _ => eqOrNeRoot) ⟨by have := smImpl.1; omega, fun i a b =>
    s.hH.2.1 ▸ (smImpl.2 i a b).trans (by omega)⟩ ((Nat.factorial_le_pow _).trans (sq2Impl b (smImpl.1.trans R.le_succ) (smImpl.1.trans R.le_succ)))
    (sq2Impl b (by omega) (by omega)) (sq2Impl b le_rfl (by have := primrecGtEncode.1; rw [Fintype.card_fin] at this; omega)) smImpl.1 (by omega) (fun _ => id) pr f
    (fun i => .subringLinearMap h (aevalIff_2 _ _ (A 4 R) _ _ X (show 65536 ≤ _ by omega) (by rw [Fintype.card_fin]; omega) h (fun j => (congrArg (TrdegGeneralTypeCondition X) (f.pt.1 _)).mp (hf j 0 (by simp)))
      (pts D C s K N g R fd b c smImpl n υ primrecGtEncode efImpl x) i) (Function.iterate_add_apply _ 1 4 R).ge)
    (fun j ν l => .subringLinearMap (b := 1) h ((pow_one X).symm ▸ hf j ν (by omega)) (by omega)) i ν (by omega)).matrixAckMembership h (by omega)
theorem sumEqZero_11 (s : submoduleInProof_7) (d R : ℕ) (b : ContainsSpecialLinearImpl R) (smImpl : MatrixDerivationCondition s.s.L R) (X : ℝ) (W : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin d) ℂ)) (h : 2 ≤ X)
    (u : ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition X ((W i).coeff ν)) : (∀ i j, TrdegGeneralTypeCondition (X ^ A 1 R) (M₁ W i j)) ∧ ∀ i j, TrdegGeneralTypeCondition (X ^ A 1 R) (M₂ W i j) := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, addBound⟩ := hAuxBnd b
  have := lIdentity b
  have n1 := ackBound (m := R) b (by omega) (show 18 ≤ R ^ 3 by omega)
  exact (small (castNonnegLeMulOfOneLeLeft (algebraMapIdentity h (le_refl R))) (fun _ _ => eqOrNeRoot) ⟨smImpl.1, s.hH.2.1 ▸ smImpl.2⟩ (by omega) fun i ν l =>
    .subringLinearMap (b := 1) h ((pow_one X).symm ▸ u i ν (by omega)) (by omega)).imp (fun k i j => (k i j).matrixAckMembership h (by omega)) fun k i j => (k i j).matrixAckMembership h (by omega)

end PureShimuraBounds.EffectiveWitnesses
