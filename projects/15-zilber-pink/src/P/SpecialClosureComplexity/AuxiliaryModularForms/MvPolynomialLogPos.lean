import P.SpecialClosureComplexity.AuxiliaryModularForms.PowBound
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex PureShimura.Z.subringInProof
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition SubmoduleMvPolynomialCondition PowLePowRightOneLeTwoCondition CardCondition Le KeepKeepData RankMatrixCondition ZsImpl EtaleCoordinates existsFderivContDiff)
open InvariantKernel (PlaceValuationIdentityCondition)
open W.BaseChangeLmulCharpolyBaseChangeTheory (mvPolynomialLin)
open SpecialClosureComplexity (submoduleInProof_31 CardConditionLogCondition)
variable {D₀ D : Dt} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

variable (S : EvenAevalIdentityValuationData) (R : ∀ D : Dt, ℕ → (MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ) → MvPolynomial (Fin (existsFderivContDiff D + 1)) ℂ → Prop)
theorem logPos_44 (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (mvPolynomialInProof_7 : IsHomogeneousEvalCondition_5) (cr : PlaceValuationIdentityCondition D₀) (al : AlgImpl (S.C D₀)) (h : ∀ n, ∃ (c : ℕ) (r : Dt → ℕ → ℕ)
    (z : ∀ D M, MatrixMvPolynomialCondition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 3 ≤ X →
    (∃ w, RankMatrixCondition D 3 w (z D 3) ((X + 2) ^ c) ∧ ZsImpl D 3 w ((S.C D).θ 3) (z D 3) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
      ∃ s 𝔇, EtaleCoordinates D (z D 3) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
    ∀ D' ι' M', IsStarProjectionCondition D' → PrimeMatrixCondition D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
      ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((X + Real.log N + 2) ^ c) d ∧ ∀ α, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) →
        ∃ j, D'.OpensDifferentiableAtToMulData j ∧ KeepKeepData D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D 3 (aevalIff_2 α y)) (z D' M')) (n : ℕ) :
    ∃ c : ℕ, ∀ D ι (X : ℕ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
      ∃ (r w : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), RankMatrixCondition D 3 w z ((X + 2) ^ c) ∧ ZsImpl D 3 w ((S.C D).θ 3) z ∧
        (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
        ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, PrimeMatrixCondition D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
          PbImpl ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c) := by
  obtain ⟨c, r, z, h⟩ := h (n + D₀.n)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨c₀, -⟩ := addBound_2 D₀
  have b0Impl := detNatAbs (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) b0Impl (by omega)).1
  obtain ⟨ρ, d₀, k, B₀, ackBound_4, d0, mvPolynomialInProof, t0, -⟩ := mvPolynomialInProof_7 D₀ _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  generalize (isKillingDistinct D₀.L ℤ).det.natAbs = a at b0Impl e0
  have finrankEqSubmodule : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (powBoundInProof_29 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have existsIsUnitFactorial_2 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := finrankEqSubmodule X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, fun D ι X s l toAffinePoint => ?_⟩
  obtain ⟨⟨w, e1, z1Impl, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (impOfNatLe_3 toAffinePoint (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (impOfNatLe_3 b0Impl (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, supIdentityBound e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (existsIsUnitFactorial_2 X)), z1Impl, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (existsIsUnitFactorial_2 X)), fun N α mulLeMulLeftInlInr dα inlInr_2 => ?_⟩
  · have analyticAtInProof : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ a => ⟨etaleCoordinates_3 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (finrankEqSubmodule X _ analyticAtInProof)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N inlInr_2
  obtain ⟨j, hj, t1, t2⟩ := h3 α (impOfNatLe_3 mulLeMulLeftInlInr le_rfl (by omega)) dα
  have analyticAtInProof := Real.log_natCast_nonneg N
  refine ⟨⟨mulLeMulLeftInlInr.2.2.1, mulLeMulLeftInlInr.2.2.2.1⟩, mul_pos p1 mvPolynomialInProof, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (AutomorphicForms.P.pullIff c₀).2 (((((((AutomorphicForms.P.pullIff c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d0.ne'))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ackBound_4) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => generalPositionDominates (addGtPow (t1 i) t0 mvPolynomialInProof z0.1) (le_trans ?_ (finrankEqSubmodule X _ analyticAtInProof)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (supIdentityEqNone e0 q)
    have := (valueNonposIsIntegral (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem logPosSubmodule (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (mvPolynomialInProof_7 : IsHomogeneousEvalCondition_5) (h : AlgebraicCoordinates.EtaleCoordinatesCondition S) : AuxiliaryModularForms.AlgEtaleCoordinatesCondition S := fun D₀ cr al n =>
  (logPos_44 S (fun D w s 𝔇 => ∃ β h, AuxiliaryModularForms.submoduleInProof_53 D 3 w s 𝔇 β h) addBound_2 mvPolynomialInProof_7 cr al (fun n => (h D₀ cr n).imp fun _ => .imp fun _ => .imp
    fun _ h D ι X a b c d => (h D ι X 3 a b c three_pos dvd_rfl d).imp_left (.imp fun _ e => ⟨e.1, e.2.1, fun Ξ q =>
      let ⟨s, 𝔇, β, g, u, v⟩ := e.2.2 Ξ q; ⟨s, 𝔇, u, β, g, v⟩⟩)) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, e3Impl, e4⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => let ⟨s, 𝔇, u, β, g, v⟩ := e3Impl Ξ q; ⟨s, 𝔇, β, g, u, v⟩, e4⟩

theorem mvPolynomialLogPos (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : EqvCondition_2 S := fun _ mvPolynomialInProof_7 pl h => by
  have mvPolynomialAddBound : AlgEtaleCoordinatesCondition S := fun D₀ cr al n => (logPos_44 S (fun _ _ _ _ => True) addBound_2 mvPolynomialInProof_7 cr al (fun n => (h D₀ cr n).imp fun _ => .imp
    fun _ => .imp fun _ h D ι X a b c d => let ⟨⟨w, e1, e2⟩, e3Impl, e4⟩ := h D ι X 3 a b c three_pos dvd_rfl d
      ⟨⟨w, e1, e2, fun Ξ q => (e3Impl Ξ q).imp fun _ => .imp fun _ u => ⟨u, trivial⟩⟩, e4⟩) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, e3Impl, e4⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => (e3Impl Ξ q).imp fun _ => .imp fun _ u => u.1, e4⟩
  refine ⟨mvPolynomialAddBound, fun D cr => ?_⟩
  by_cases al : AlgImpl (S.C D)
  swap
  · exact ⟨0, fun y q η _ _ _ p => (al ⟨y, q, η, p⟩).elim⟩
  obtain ⟨c, h⟩ := mvPolynomialAddBound D cr al D.n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨r, w, z, e0, z0, -, w₁, w₂, -, h⟩ := h D 1 _ s0 le_rfl detNatAbs
  obtain ⟨ρ, d, k, B₀, ackBound_4, d0, mvPolynomialInProof, -, t0⟩ := mvPolynomialInProof_7 D _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  refine ⟨b + k + k * w₂ + ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 1) * (c + 1), fun y q η α N hValuePos_3 p hm totalDegreeIffEval => ?_⟩
  have dα := denDvdQ_2 totalDegreeIffEval.1 (detIff.1 totalDegreeIffEval).2.2.1
  have m := hm.2 y q
  obtain ⟨-, s, s0, hs⟩ := (pl _ _ _ _ _ _ _ _ _ _ (h N α (detNatAbs_2 (idealIsGeneral hm totalDegreeIffEval.2.1) totalDegreeIffEval.1 dα) dα totalDegreeIffEval.1)).1 y q η hValuePos_3 (supIdentityEqNone e0 m) p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((s / ρ) ^ k * d) z0.1
  have analyticAtInProof := Real.log_natCast_nonneg N
  refine ⟨(b3Impl _).model.ne _ m, t, ne_zero_pow z0.1.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero s0 ackBound_4))
    (Nat.cast_ne_zero.2 d0.ne'))), fun i => natAbsInProof_3 z0.1 (by positivity) ?_⟩
  rw [mul_pow, e, mul_assoc]
  refine W.ConsInjectiveIffLinearIndependentTheory.mono (actSmulExpAdd (valueNonposIsIntegral (t0 i) m) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ ackBound_4]; exact hs i) (le_trans ?_ (powBoundInProof_29 (by linarith) _ _ _))
  generalize (isKillingDistinct D.L ℤ).det.natAbs + 3 = a
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have u1 : 1 ≤ η + Real.log N + 2 + a := by linarith
  have primrecGtUnpair := (pow_le_pow_left₀ (by positivity) (show a + Real.log N + 2 ≤ η + Real.log N + 2 + a by linarith) c).trans
    (pow_le_pow_right₀ u1 c.le_succ)
  have wittVector := le_self_pow₀ u1 c.succ_ne_zero
  generalize (η + Real.log N + 2 + a) ^ (c + 1) = T at primrecGtUnpair wittVector ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left primrecGtUnpair k.cast_nonneg, le_mul_of_one_le_right b.cast_nonneg (u1.trans wittVector),
    mul_le_mul_of_nonneg_left (show η ≤ T by linarith) (by positivity : (0 : ℝ) ≤ k * w₂)]

end PureShimura.IsAlgebraicSubringCondition_2.Q
