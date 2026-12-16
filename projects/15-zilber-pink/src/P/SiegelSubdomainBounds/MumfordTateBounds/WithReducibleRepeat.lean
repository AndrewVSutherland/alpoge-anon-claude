import P.SiegelSubdomainBounds.MumfordTateBounds.ValuationEqAeval
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleCompletionCondition
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight
import P.PureShimuraVarieties.AdelicGaloisAction.Split
import P.SiegelSubdomainBounds.SiegelReductionTheory.PNoncommRing
import P.MixedShimuraVarieties.ThetaFormComparison.NumDivDenNatAbsMul
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura Matrix SymplecticEmbeddingZilberPink.B PureShimura.L
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2 derivationInProof toR matrixInProof_33)
attribute [local irreducible] PureShimuraBounds.A
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem hyperfilterInProof {f : ι → ℤ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ (Fintype.card ι * a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem mulBoundInProof_161 {x y : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x * y| ≤ (a * b : ℕ) :=
  (abs_mul _ _).trans_le ((mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul a b).symm)
theorem colLeP {M N : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ a) (k : ∀ i j, |N i j| ≤ b) (i j) :
    |(M * N) i j| ≤ (Fintype.card ι * (a * b) : ℕ) := hyperfilterInProof fun l => mulBoundInProof_161 (h i l) (k l j)
theorem factorialIdentity_16 {q : ℚ} (h : matrixInProof_38 a q) : ∃ m : ℤ, (m : ℚ) = a.factorial * q ∧ |m| ≤ (a.factorial * a : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos h.2
  exact ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], mulBoundInProof_161 ((Nat.abs_cast e).trans_le
    (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos))) ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 h.1))⟩

theorem val (spanIdentity_17 : ContainsSpecialLinearMinpoly) : FiniteDimensionalFinrankCondition_2 := by
  rintro D g m c R ⟨factorialBoundIdentity, ⟨nR, -⟩, -⟩ ⟨matrixGeneralLinearGroup_2, -, h1, h2⟩ τ natDegreeEqQ y ⟨⟨hy, cm⟩, al⟩
  replace factorialBoundIdentity : ContainsSpecialLinearImpl R := factorialBoundIdentity
  choose K k1Impl k2Impl using fun i p q => factorialIdentity_16 (h1 i p q)
  choose Z z1Impl z2Impl using fun i p q => factorialIdentity_16 (h2 i p q)
  have pairIdentity : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (idealMvPowerSeries_2 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  let U : Set (matrixSymplecticGroup g ℤ) := {M | (∃ x ∈ D.subDep y, ∃ w, derivationInProof M = continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have mvPolynomialNeAeval : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, w, e⟩, -⟩ M' ⟨⟨x', u', w', e'⟩, -⟩
    refine SiegelModularVarieties.MumfordTateBounds.T.injectiveInProof_6 ?_
    rw [SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12, SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12, e, e']
    exact (Commute.add_left (Commute.add_right (sub_eq_zero.1 ((mulIdentity_146 c x x').symm.trans (by
      rw [cenIff.1 (AdelicGaloisAction.CountGeneralPositionCondition.iffSubmoduleMemBot.1 cm u') x u, map_zero]))) (commuteInProof_5 c w' x).symm) ((commuteInProof_5 c w x').add_right (commuteInProof_14 c w w'))).eq
  have sp : SiegelModularVarieties.ofRealIdentity (τ y) ∈ Submodule.span ℝ ((fun M : matrixSymplecticGroup g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : matrixSymplecticGroup g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    have k : ∀ M ∈ U, ∀ X : matrixSymplecticGroup g ℝ, (∀ p q, (M p q : ℝ) = R.factorial * X p q) → X ∈ W := fun M u X h =>
      (W.smul_mem_iff pairIdentity).1 (e ▸ Submodule.subset_span ⟨M, u, Matrix.ext h⟩)
    rw [(natDegreeEqQ y hy).2]
    refine add_mem (W.smul_mem _ ((submoduleIff (W := W.comap (continuousLinearMapProj_2 ℝ c))).2 (fun x u => ?_) (subDep_2 hy).2.2)) (sum_mem fun i _ => W.smul_mem _
      (k (of (Z i)) ⟨⟨0, zero_mem _, Pi.single i R.factorial, Matrix.ext fun p q => ?_⟩, fun p q => (z2Impl i p q).trans
        (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))⟩ _ fun p q => (Rat.cast_intCast _).symm.trans ((congrArg _ (z1Impl i p q)).trans (by push_cast; rfl))))
    · have := AdelicGaloisAction.FiniteDimensionalMatrixCondition.adjoinEqTop (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (c.ρ i)))
        (spanIdentity_17 D R y factorialBoundIdentity nR al cm) (fun a u l => k (of fun p q => ∑ i, a i * K i p q) ⟨⟨_, Submodule.smul_mem _ (R.factorial : ℚ) u, 0,
          Matrix.ext fun p q => by simp [derivationInProof, castInProof_3, Matrix.sum_apply, k1Impl, zeroLocusGt, Finset.mul_sum, mul_left_comm]⟩, fun p q =>
          (hyperfilterInProof fun i => mulBoundInProof_161 (l i) (k2Impl i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))⟩ _ fun p q => by
            have := fun i => congrArg (Rat.cast : ℚ → ℝ) (k1Impl i p q)
            push_cast at this
            simp [Fintype.linearCombination_apply, Matrix.sum_apply, this, zeroLocusGt, toR, Finset.mul_sum, mul_left_comm, Rat.smul_def]) u
      rw [Submodule.mem_comap, castInProof_3]
      simp only [isAdicCompleteIdeal, Rat.cast_smul_eq_qsmul]
      exact this
    · rw [map_zero, zero_add, lowOnePoint, Fintype.linearCombination_apply_single]
      exact z1Impl i p q
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  refine ⟨(natDegreeEqQ y hy).1.1, U, fun M u => ⟨mvPolynomialNeAeval M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 (mvPolynomialNeAeval M' u' M u)).trans (SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_21 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((hyperfilterInProof fun p => colLeP (colLeP (colLeP j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 ?_))⟩, sp⟩
  have : A 12 R ≤ A 12 R := le_rfl
  exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
end PureShimuraBounds.MatrixNatCastNatAbsTheory
