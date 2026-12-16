import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrixCondition

section

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open MvPolynomial
variable {σ : Type}

private theorem supportCoeffEqExplicitBounds (P : MvPolynomial σ ℤ) : supportCoeff P = ExplicitBounds.supportCoeff P := rfl

theorem aevalLeSum {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, MatrixDerivationCondition X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      supportCoeff (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [supportCoeffEqExplicitBounds, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (ExplicitBounds.supportCoeffBound_2 _ _).trans ?_
    rw [ExplicitBounds.supportCoeffLeNatAbs_4]
    refine Nat.mul_le_mul_left _ ((ExplicitBounds.supportCoeffBound_5 _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (ExplicitBounds.supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem powLePowRightTotalDegreeNeg : MvPolynomialMaxCondition := by
  intro σ X a b P P' hX
  have hClosedBallMembership : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right hClosedBallMembership hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (ExplicitBounds.supportCoeffIdentity P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc ExplicitBounds.supportCoeff (P + P') ≤ X ^ max a b + X ^ max a b :=
          (ExplicitBounds.supportCoeffBound_3 _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right hClosedBallMembership (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right hClosedBallMembership (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (ExplicitBounds.supportCoeffBound_2 _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (ExplicitBounds.supportCoeffBound _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds.supportCoeff (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [ExplicitBounds.supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = supportCoeff P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (ExplicitBounds.bLePow_4 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((aevalLeSum Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (ExplicitBounds.supportCoeffBound _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds.supportCoeff (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (aevalLeSum Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hClosedBallMembership (hm m hm')))
        _ = supportCoeff P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem powBoundInProof_352 {X X' b b' : ℕ} (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow ecInProof_2 (hX.trans ecInProof_2) hb

theorem MatrixDerivationCondition.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : MatrixDerivationCondition X b P) (hX : 1 ≤ X)
    (ecInProof_2 : X ≤ X') (hb : b ≤ b') : MatrixDerivationCondition X' b' P :=
  ⟨h.1.trans hb, h.2.trans (powBoundInProof_352 hX ecInProof_2 hb)⟩

theorem NatDegreeCoeffCondition.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeCoeffCondition X b q) (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hb : b ≤ b') : NatDegreeCoeffCondition X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX ecInProof_2 hb⟩

def MvPolynomialSmallAevalIsLeftData.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData X b s r a) (hX : 1 ≤ X)
    (ecInProof_2 : X ≤ X')
    (hb : b ≤ b') : MvPolynomialSmallAevalIsLeftData X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (powBoundInProof_352 hX ecInProof_2 hb),
    fun i j => (S.inv.2.2.2 i j).trans (powBoundInProof_352 hX ecInProof_2 hb)⟩
  scale := S.scale
  hScaleDistinct := ⟨S.hScaleDistinct.1, S.hScaleDistinct.2.trans (powBoundInProof_352 hX ecInProof_2 hb)⟩
  eqn := S.eqn
  eqnMonic := fun i => ⟨(S.eqnMonic i).1, (S.eqnMonic i).2.1.mono hX ecInProof_2 hb, (S.eqnMonic i).2.2⟩

theorem monoInProof_8 : ArithmeticSubmoduleMatrixCondition_4 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX ecInProof_2 hb => ⟨S.mono (by omega) ecInProof_2 hb, rfl⟩,
    fun _ _ _ _ _ _ hX ecInProof_2 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) ecInProof_2 hκ, he⟩⟩

end ExplicitBounds.SharpInequalityReduction
