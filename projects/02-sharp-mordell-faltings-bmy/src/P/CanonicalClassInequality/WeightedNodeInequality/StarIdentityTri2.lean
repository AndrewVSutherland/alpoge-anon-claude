import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem idealInclusion_4 {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}
    {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ} (hI : FinEffectiveFormFinsuppBundleData L t x B) {ι : Type} [Fintype ι] {s : ι → K} (hs : s ≠ 0) :
    EffectiveFormCondition L Ω B (idealInclusion s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  rw [idealInclusion, dif_pos ⟨s i, by simp, hi⟩]
  exact hI.finInProof_2 _

theorem starIdentityTri : ArithmeticFixedDegreeCondition := by
  intro k prodEqZero existsCastSubmatrix starIdentity_2 auxTerm hT hG hN hF hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h B z hI hn hst
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.spanRange_3 ha0
  obtain ⟨hspImpl, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', heImpl⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := starIdentity_2 L Ω K t x hb hK _ _ G e hspImpl
  obtain ⟨M', hM'⟩ := starIdentity_2 L Ω K t x hb hK _ _ G e' hspImpl
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h B z hI hn ε e M hε he hM
  obtain ⟨q1Impl, q2Impl, q3Impl, -⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h B z hI hn 1 e' M' (by simp) heImpl hM'
  have s1 := (hT L Ω t hb _ ν h.spanRange_3 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.spanRange_3 1 (by simp)).2.1
  set δ := integralIdentity_2 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : EffectiveFormCondition L Ω B (ringHomBound K t) := idealInclusion_4 hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have pImpl := hn.pImpl
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have hq0Impl : (0 : ℝ) < q := hδ.trans_lt hq1Impl
  have ev : ∀ N, B (IsOpenIsConnectedCondition + q • ringHomBound K t) N = B IsOpenIsConnectedCondition N + q * B (ringHomBound K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (IsOpenIsConnectedCondition + q • ringHomBound K t) (IsOpenIsConnectedCondition + q • ringHomBound K t) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition := by
    rw [ev, hI.symm IsOpenIsConnectedCondition, hI.symm (ringHomBound K t) (_ + _), ev, ev, hn.rangeIdentity_3, hI.symm IsOpenIsConnectedCondition (ringHomBound K t)]
    ring
  have Hc : B (IsOpenIsConnectedCondition + q • ringHomBound K t) (∑ i, (M i - D)) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + (q + δ) * B (ringHomBound K t) IsOpenIsConnectedCondition := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (p3Impl i).1, (p3Impl i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition := by positivity
  have key := auxTerm L Ω K t x hb hK B hI _ _ G e e' M M' D (IsOpenIsConnectedCondition + q • ringHomBound K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h)
  · rw [HH, Hc] at key
    have k1Impl : (B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + (q + δ) * B (ringHomBound K t) IsOpenIsConnectedCondition) ^ 2 ≤ (B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have k2Impl := primrecGtPair a hg ha
    have k3 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have k4 := mul_lt_mul_of_pos_right hq2Impl fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at k4
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [q1Impl, q2Impl]
      positivity
    · rw [(q3Impl i).1, (q3Impl i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.parInProof_7 N hN') (mul_nonneg hq0Impl.le (hf N hN'))

end Arithmetic.Parshin.CanonicalClassInequality
