import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z

theorem ringKrullDimIdentity_6 : ringKrullDim addSubmonoidInProof = 8 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem idealLeI {R : Type} [CommRing R] [IsNoetherianRing R] (I p : Ideal R)
    (hp : p ∈ I.minimalPrimes) : ∃ e : R, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I := by
  classical
  have hpP : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let S := hfin.toFinset.erase p
  let A : Ideal R := S.inf id
  have hA : ¬ A ≤ p := by
    intro h
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' hpP).1 h
    have hq' := Finset.mem_erase.1 hq
    have hqm : q ∈ I.minimalPrimes := hfin.mem_toFinset.1 hq'.2
    exact hq'.1 (le_antisymm hqp (hp.2 hqm.1 hqp))
  obtain ⟨e, germInProof_15, hep⟩ := SetLike.not_le_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_refl I.radical)
    (IsNoetherian.noetherian I.radical)
  refine ⟨e ^ c, fun h => hep (hpP.mem_of_pow_mem _ h), c, ?_⟩
  rw [← Ideal.span_singleton_pow, ← mul_pow]
  refine le_trans (Ideal.pow_right_mono ?_ c) hc
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_le_right
  · have hqS : q ∈ S := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
    refine le_trans (Ideal.mul_le_left (I := Ideal.span {e}) (J := p)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Finset.inf_le hqS : A ≤ id q) germInProof_15

theorem differentialEqAevalAeval (I : ℕ → Ideal addSubmonoidInProof) (q : Ideal addSubmonoidInProof) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (hUnivGtGood : ∀ r < 9, ¬ ∃ p : Ideal addSubmonoidInProof, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum addSubmonoidInProof), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP realInProof_31
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', hHP_8⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, hHP_8.trans realInProof_31⟩ (hUnivGtGood n (by omega))
    · obtain ⟨s, hs, hslImpl⟩ := ih (by omega) P' hP' (hHP_8.trans realInProof_31)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [hslImpl]
        exact lt_of_le_of_ne hHP_8 heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

theorem hmonoIdeal : IsogenyEstimates.TranscendenceMethod.Z.AlgBallCondition := by
  intro I q hq hmono h9Impl
  by_contra hno
  have hUnivGtGood : ∀ r < 9, ¬ ∃ p : Ideal addSubmonoidInProof, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q := by
    rintro r hr ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, c, hc⟩ := idealLeI (I r) p hp
    exact hno ⟨r, hr, p, hp.1.1, h1, h2, e, he, c, hc⟩
  obtain ⟨P, hP, realInProof_31⟩ := Ideal.exists_minimalPrimes_le h9Impl
  obtain ⟨s, hs, -⟩ := differentialEqAevalAeval I q hmono hUnivGtGood 9 le_rfl P hP realInProof_31
  have h := Order.LTSeries.length_le_krullDim s
  rw [hs] at h
  have h8Impl : Order.krullDim (PrimeSpectrum addSubmonoidInProof) = 8 := ringKrullDimIdentity_6
  rw [h8Impl] at h
  exact absurd h (by decide)

end IsogenyEstimates.TranscendenceMethod
