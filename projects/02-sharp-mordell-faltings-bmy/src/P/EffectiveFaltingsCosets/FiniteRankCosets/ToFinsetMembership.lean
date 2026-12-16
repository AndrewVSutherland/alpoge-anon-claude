module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.Approx

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionGCondition
open MvPolynomial LiftCondition_5

theorem toFinsetLeN {Γ : Type} {s : Set Γ} (hs : s.Finite) {N : ℕ} (h : s.encard ≤ N) :
    hs.toFinset.card ≤ N := by
  rw [hs.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem toFinsetMembership_2 {S : UltrafilterTendstoTendstoCharZero} {O : ValuationSubring S.E} (R : ValuationSubringEtaleCoordinatesMv S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (hpvImpl : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (valuationCondition_94 : ValuationCondition_17 O p I) (w : S.G.Point S.E) (a : ℕ) (hG : w ∈ R.G₀) (hw : R.MatrixDerivationCondition w)
        (hpa : p ^ a • w = 0)
    (hτ : ∀ τ ∈ I, S.arithmeticActionImpl τ w - w ∈ R.S₀) : (R.n * p ^ valuationCondition_94.toFinset.card) • w ∈ R.S₀ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuationLeOne_52 O t)) hpvImpl
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.Point S.E := fun i => p ^ i • w with hAlgebraMapEqEval
  have hMvPolynomialEqDegree : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.MatrixDerivationCondition (X i) := fun i => (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hw _).1
  have hAddIdentity_137 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [hAlgebraMapEqEval, pow_succ, smul_smul, mul_comm]
  have hArithmeticCarrier : ∀ i, ∀ τ ∈ I, S.arithmeticActionImpl τ (X i) - X i ∈ R.S₀ := fun i τ hSiegelEqBy => by
    simp only [hAlgebraMapEqEval, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ hSiegelEqBy) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, hAlgebraMapEqEval]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.completionIdentity (X i) with hVdef
  have hn : ∀ i, R.completionIdentity (R.n • X i) = R.completionIdentity (X i) := fun i => R.completionIdentityIdentity_12 (hXs i) (hMvPolynomialEqDegree i) hj
      (hper i)
  have hstepImpl : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.completionIdentityLeMax (hXs i) (hMvPolynomialEqDegree i) p
    rw [← hAddIdentity_137, hn (i + 1)] at h
    exact h
  have hlt1 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.completionIdentityLeSize (hXs i) (hMvPolynomialEqDegree i)) (hXs i).sizeLtOne
  have hdec : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (hstepImpl i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt hpvImpl (hlt1 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using hstepImpl i) zero_le
  have hend : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have hClosedBallMembership : X i = 0 := by
      simp only [hAlgebraMapEqEval]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul,
          hpa,
        smul_zero]
    simp only [hVdef, hClosedBallMembership, R.completionIdentityEqZero_4]
  have hValuationDistinct_24 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have hlowImpl : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push Not at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.valuationLeCompletionIdentity (hXs (i + k)) (hMvPolynomialEqDegree (i + k)) p (hn (i + k)) ih.2
        rw [← hAddIdentity_137, hn (i + k + 1)] at hl
        refine ⟨fun hz0Impl => ?_, lt_trans (hdec _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (hz0Impl ▸ hl) zero_le
        rcases mul_eq_zero.1 this with h | h
        · exact hValuationDistinct_24 h
        · exact ih.1 h
    exact (key a).1 (hend (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨hlowImpl i h0, (hlt1 i).le, R.distLeR I hI (hXs i) (hMvPolynomialEqDegree i) (hArithmeticCarrier i)⟩
  have hK := toFinsetEqZero V _ valuationCondition_94 hmem hdec hz
  set K := valuationCondition_94.toFinset.card
  have hps := R.sizeBound_20 (hXs K) (hMvPolynomialEqDegree K)
  have h0 : R.maxLeRange (X K) = 0 := EtaleCoordinates.MatrixDerivationCondition.yEqZero_10 _ hps.1 hK
  have h := (R.evalMembership_7 (hXs K) (hMvPolynomialEqDegree K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end Corollaries.LogCotangent.PointConditionGCondition
