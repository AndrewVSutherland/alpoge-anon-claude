import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z

noncomputable section

theorem castAddIdentity {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.maxLeRange z (Fin.castAdd 4 i) = Λ.inlEqValueNonpos i (z i) := by
  rw [PeriodPairMatrixPrimData.maxLeRange, Fin.addCases_left]

theorem natAddIdentity_3 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.maxLeRange z (Fin.natAdd 4 i) = Λ.derivWeierstrassPInProof i (z i) := by
  rw [PeriodPairMatrixPrimData.maxLeRange, Fin.addCases_right]

theorem evalEqPeriodPair (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (lIdentity L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [lIdentity, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem monicInProof_31 (L : PeriodPair) (c : ℂ) : (lIdentity L c).Monic := by
  unfold lIdentity
  monicity!

theorem natDegreeBound_25 (L : PeriodPair) (c : ℂ) : (lIdentity L c).natDegree ≤ 3 := by
  unfold lIdentity
  compute_degree

theorem separableInProof_17 (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 addBound : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval addBound = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ addBound) (h23 : r2 ≠ addBound) : P.Separable := by
  have hNeInProof : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {addBound} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {addBound} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots hNeInProof]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {addBound} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits hNeInProof (IsAlgClosed.splits P), ← heq]
  exact hnd

def mulMemOfReal (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem latticeIffDen (L : PeriodPair) (a b : ℚ) :
    mulMemOfReal L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem lamInclusion (L : PeriodPair) (a b a' b' : ℚ) :
    mulMemOfReal L a b - mulMemOfReal L a' b' = mulMemOfReal L (a - a') (b - b') := by
  simp only [mulMemOfReal]
  push_cast
  ring

theorem periodPairEqZero_6 (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (mulMemOfReal L a b) = 0 := by
  have h2 : mulMemOfReal L (2 * a) (2 * b) ∈ L.lattice := (latticeIffDen L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (mulMemOfReal L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (mulMemOfReal L a b) ⟨_, h2⟩
  have e : mulMemOfReal L a b - mulMemOfReal L (2 * a) (2 * b) = -mulMemOfReal L a b := by
    simp only [mulMemOfReal]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (mulMemOfReal L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem separableInProof_12 (hinj : PeriodPairLatticeCondition_10) (L : PeriodPair) (c : ℂ) : (lIdentity L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (lIdentity L c).eval (PeriodPair.weierstrassP L (mulMemOfReal L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [evalEqPeriodPair L c _ (fun h => hn ((latticeIffDen L a b).1 h)), periodPairEqZero_6 L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (mulMemOfReal L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (mulMemOfReal L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (mulMemOfReal L a b) (mulMemOfReal L a' b') (fun h => hn ((latticeIffDen L a b).1 h))
      (fun h => hn' ((latticeIffDen L a' b').1 h)) (by linear_combination heq)
      (by rw [periodPairEqZero_6 L a b ha hb, periodPairEqZero_6 L a' b' ha' hb'])
    rw [lamInclusion, latticeIffDen] at h
    exact hd h
  exact separableInProof_17 _ (monicInProof_31 L c) (natDegreeBound_25 L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem mulIdentity_247 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.natDegreeBound v (nodeInProof i) = v i • (2 * eisensteinSeriesUpperHalfPlane i) := by
  simp only [PeriodPairMatrixPrimData.natDegreeBound, PeriodPairMatrixPrimData.derivationAddSubmonoid, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, nodeInProof,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem polynomialIdentity_39 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.natDegreeBound v (eisensteinSeriesUpperHalfPlane i) = v i • Polynomial.aeval (nodeInProof i) (Polynomial.derivative (Λ.traceEqZero i)) := by
  simp only [PeriodPairMatrixPrimData.natDegreeBound, PeriodPairMatrixPrimData.derivationAddSubmonoid, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, eisensteinSeriesUpperHalfPlane,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory IsogenyEstimates.TranscendenceMethod.Z

theorem ringHomKer_10 : IsogenyEstimates.TranscendenceMethod.Z.AlgDerivCondition := by
  intro l Λ z hz b hb
  have hle : idealAddSubmonoid_2 Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.maxLeRange z)).toRingHom := by
    rw [idealAddSubmonoid_2, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.detEqFromCols i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [nodeInProof, eisensteinSeriesUpperHalfPlane, MvPolynomial.aeval_X, castAddIdentity, natAddIdentity_3, Polynomial.coe_aeval_eq_eval,
      PeriodPairMatrixPrimData.traceEqZero, PeriodPairMatrixPrimData.inlEqValueNonpos, PeriodPairMatrixPrimData.derivWeierstrassPInProof]
    rw [evalEqPeriodPair _ _ _ hzi]
    ring
  exact hle hb

theorem separableInProof_15 : IsogenyEstimates.TranscendenceMethod.Z.SeparableCondition_4 := by
  intro hinj l Λ i
  exact separableInProof_12 hinj _ _

theorem idealQuotient_9 : IsogenyEstimates.TranscendenceMethod.Z.IdealAddSubmonoidCondition_3 := by
  intro hinj l Λ p hp hPBound_11 i c hxc v hvImpl
  by_contra hviImpl
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have hInjectiveEqAlgebraMap_5 : Function.Injective (algebraMap ℂ (addSubmonoidInProof ⧸ p)) := (algebraMap ℂ (addSubmonoidInProof ⧸ p)).injective
  have hx : π (nodeInProof i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.natDegreeBound v (nodeInProof i) ∈ p := by
    have := hvImpl _ hxc
    simpa using this
  have hy : eisensteinSeriesUpperHalfPlane i ∈ p := by
    rw [mulIdentity_247] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : addSubmonoidInProof ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (hInjectiveEqAlgebraMap_5 (h.trans (map_zero _).symm)) (mul_ne_zero hviImpl two_ne_zero)
    · exact h
  have logHeightLeFinrank : ∀ P : Polynomial ℂ, π (Polynomial.aeval (nodeInProof i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.traceEqZero i).eval c = 0 := by
    have hc : eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i) ∈ p := hPBound_11 (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, logHeightLeFinrank] at hc
    apply hInjectiveEqAlgebraMap_5
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.traceEqZero i)).eval c = 0 := by
    have hd := hvImpl _ hy
    rw [polynomialIdentity_39, hπ, map_smul, logHeightLeFinrank, Algebra.smul_def, ← map_mul] at hd
    have := hInjectiveEqAlgebraMap_5 (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hviImpl
    · exact h
  have hs := (separableInProof_15 hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end IsogenyEstimates.TranscendenceMethod
