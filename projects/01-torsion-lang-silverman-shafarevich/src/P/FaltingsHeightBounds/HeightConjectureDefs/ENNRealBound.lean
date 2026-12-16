module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MeasureUnionNullIffMeasurableProdTheory

open MeasureTheory MvPolynomial ExistsPartitionApproximatesLinearTheory

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
  {ε : CharZeroDerivationRankGermData g M → ℂ}

private theorem mulIdentity_176 (P : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * expInProof_2 M τ z (σ c)) P z = mvPolynomialEval_3 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * expInProof_2 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem mulIdentity_246 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε (P * Q) z =
      mvPolynomialEval_3 s τ σ ε P z * mvPolynomialEval_3 s τ σ ε Q z := by
  simp [mvPolynomialEval_3, MvPolynomial.eval₂_mul]

private theorem addIdentity_174 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε (P + Q) z =
      mvPolynomialEval_3 s τ σ ε P z + mvPolynomialEval_3 s τ σ ε Q z := by
  simp [mvPolynomialEval_3, MvPolynomial.eval₂_add]

private theorem valueEqZero_156
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = 0 := by
  have hP : P ∈ idealMvPolynomial_7 L s τ M σ ε := by
    rw [← hkerImpl]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← mulIdentity_176]
  exact h1

private theorem differentiableInProof_2 (hτ : SiegelImpl τ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    Differentiable ℂ (mvPolynomialEval_3 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvPolynomialEval_3 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvPolynomialEval_3]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvPolynomialEval_3 s τ σ ε (p + q) =
        fun z => mvPolynomialEval_3 s τ σ ε p z + mvPolynomialEval_3 s τ σ ε q z :=
      funext fun z => addIdentity_174 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : mvPolynomialEval_3 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvPolynomialEval_3 s τ σ ε p z * (ε c * expInProof_2 M τ z (σ c)) := by
      funext z
      rw [mulIdentity_246]
      simp [mvPolynomialEval_3]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiableGt hτ.2 (σ c)))

private theorem mapSubSubSelfEq
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvPolynomialEval_3 s τ σ ε P z = mvPolynomialEval_3 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := valueEqZero_156 hkerImpl h0 z
  simp only [mvPolynomialEval_3, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem valueNeZero_64 (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvPolynomialEval_3 s τ σ ε P z ≠ 0 := by
  refine valueNeZero_42 (differentiableInProof_2 hτ P) ?_
  by_contra hallImpl
  push Not at hallImpl
  apply h
  have hP : P ∈ idealMvPolynomial_7 L s τ M σ ε := by
    rw [idealMvPolynomial_7, RingHom.mem_ker]
    funext z
    rw [mulIdentity_176]
    exact hallImpl z
  rw [← hkerImpl] at hP
  exact hP

private theorem existsMvPolynomial_12 (hM : 0 < M) (k : intermediateFieldInProof_4 hM ρ) :
    ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

private theorem existsMvPolynomial_9 (hM : 0 < M) (k : intermediateFieldInProof_4 hM ρ) :
    ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  obtain ⟨P, Q, hQ, hk⟩ := existsMvPolynomial_12 hM k
  exact ⟨(P, Q), hQ, hk⟩

private theorem differentiableAtIdentity_3 (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) {k : F}
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᵐ z, mvPolynomialInProof_34 s τ σ ε ρ k z =
        mvPolynomialEval_3 s τ σ ε P z / mvPolynomialEval_3 s τ σ ε Q z ∧
      DifferentiableAt ℂ (mvPolynomialInProof_34 s τ σ ε ρ k) z := by
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  obtain ⟨hMvPolynomial_38, hAevalGtElim, hk0Impl, hfunImpl⟩ : ∃ hMvPolynomial_38 : MvPolynomial (CharZeroDerivationRankGermData g M) L ×
      MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ hMvPolynomial_38.2 ≠ 0 ∧ k = ρ hMvPolynomial_38.1 / ρ hMvPolynomial_38.2 ∧
      mvPolynomialInProof_34 s τ σ ε ρ k = fun z =>
        mvPolynomialEval_3 s τ σ ε hMvPolynomial_38.1 z / mvPolynomialEval_3 s τ σ ε hMvPolynomial_38.2 z :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by
      funext z
      rw [mvPolynomialInProof_34, dite_eq_left_of_eq_true (eq_true hex)]⟩
  have hPowIdentity_9 : ρ (hMvPolynomial_38.1 * Q) = ρ (P * hMvPolynomial_38.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hAevalGtElim hQ).1 (hk0Impl.symm.trans hk)
  have hP0 := differentiableInProof_2 (s := s) (σ := σ) (ε := ε) hτ hMvPolynomial_38.1
  have hAevalAevalDistinct := differentiableInProof_2 (s := s) (σ := σ) (ε := ε) hτ hMvPolynomial_38.2
  filter_upwards [valueNeZero_64 hτ hkerImpl hAevalGtElim,
    valueNeZero_64 hτ hkerImpl hQ] with z hz0Impl hz
  rw [hfunImpl]
  refine ⟨?_, ?_⟩
  · have h1 := mapSubSubSelfEq hkerImpl hPowIdentity_9 z
    rw [mulIdentity_246, mulIdentity_246] at h1
    rw [div_eq_div_iff hz0Impl hz]
    exact h1
  · simp only [div_eq_mul_inv]
    exact (hP0 z).fun_mul ((hAevalAevalDistinct z).fun_inv hz0Impl)

private theorem countableInProof_4 [NumberField L] {K : Type} [Field K] [Algebra L K]
    (R : Subalgebra L K) (hR : R.FG) : Countable R := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨t, rfl⟩ := hR
  rw [Algebra.adjoin_eq_range]
  exact (MvPolynomial.aeval _).rangeRestrict_surjective.countable

private theorem differentiableAtDistinct [NumberField L] (hM : 0 < M) (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (R : Subalgebra L (intermediateFieldInProof_4 hM ρ)) (hR : R.FG) :
    ∀ᵐ z, (∀ a b : R, mvPolynomialInProof_34 s τ σ ε ρ (((a * b : R) : intermediateFieldInProof_4 hM ρ) : F) z =
        mvPolynomialInProof_34 s τ σ ε ρ ((a : intermediateFieldInProof_4 hM ρ) : F) z *
          mvPolynomialInProof_34 s τ σ ε ρ ((b : intermediateFieldInProof_4 hM ρ) : F) z) ∧
      (∀ a b : R, mvPolynomialInProof_34 s τ σ ε ρ (((a + b : R) : intermediateFieldInProof_4 hM ρ) : F) z =
        mvPolynomialInProof_34 s τ σ ε ρ ((a : intermediateFieldInProof_4 hM ρ) : F) z +
          mvPolynomialInProof_34 s τ σ ε ρ ((b : intermediateFieldInProof_4 hM ρ) : F) z) ∧
      (∀ a : L, mvPolynomialInProof_34 s τ σ ε ρ
        (((algebraMap L R a : R) : intermediateFieldInProof_4 hM ρ) : F) z = s a) ∧
      (∀ a : R, a ≠ 0 → mvPolynomialInProof_34 s τ σ ε ρ ((a : intermediateFieldInProof_4 hM ρ) : F) z ≠ 0) ∧
      (∀ a : R, DifferentiableAt ℂ
        (mvPolynomialInProof_34 s τ σ ε ρ ((a : intermediateFieldInProof_4 hM ρ) : F)) z) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  have : Countable R := countableInProof_4 R hR
  choose PQ hSymbol_3 hPQ using fun a : R => existsMvPolynomial_9 hM (a : intermediateFieldInProof_4 hM ρ)
  have h1 : ∀ᵐ z, ∀ a : R, (mvPolynomialInProof_34 s τ σ ε ρ ((a : intermediateFieldInProof_4 hM ρ) : F) z =
        mvPolynomialEval_3 s τ σ ε (PQ a).1 z / mvPolynomialEval_3 s τ σ ε (PQ a).2 z ∧
      DifferentiableAt ℂ (mvPolynomialInProof_34 s τ σ ε ρ ((a : intermediateFieldInProof_4 hM ρ) : F)) z) ∧
      mvPolynomialEval_3 s τ σ ε (PQ a).2 z ≠ 0 ∧
      (ρ (PQ a).1 ≠ 0 → mvPolynomialEval_3 s τ σ ε (PQ a).1 z ≠ 0) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases hP : ρ (PQ a).1 = 0
    · filter_upwards [differentiableAtIdentity_3 hτ hkerImpl (hSymbol_3 a) (hPQ a),
        valueNeZero_64 hτ hkerImpl (hSymbol_3 a)] with z hz hz'
      exact ⟨hz, hz', fun h => absurd hP h⟩
    · filter_upwards [differentiableAtIdentity_3 hτ hkerImpl (hSymbol_3 a) (hPQ a),
        valueNeZero_64 hτ hkerImpl (hSymbol_3 a),
        valueNeZero_64 hτ hkerImpl hP] with z hz hz' complexInProof_12
      exact ⟨hz, hz', fun _ => complexInProof_12⟩
  have h2 : ∀ᵐ z, ∀ a b : R,
      mvPolynomialInProof_34 s τ σ ε ρ (((a * b : R) : intermediateFieldInProof_4 hM ρ) : F) z =
        mvPolynomialEval_3 s τ σ ε ((PQ a).1 * (PQ b).1) z /
          mvPolynomialEval_3 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (differentiableAtIdentity_3 hτ hkerImpl (P := (PQ a).1 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (hSymbol_3 a) (hSymbol_3 b)
    · rw [map_mul, map_mul, ← div_mul_div_comm, ← hPQ a, ← hPQ b]
      rfl
  have h3 : ∀ᵐ z, ∀ a b : R,
      mvPolynomialInProof_34 s τ σ ε ρ (((a + b : R) : intermediateFieldInProof_4 hM ρ) : F) z =
        mvPolynomialEval_3 s τ σ ε ((PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) z /
          mvPolynomialEval_3 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (differentiableAtIdentity_3 hτ hkerImpl
      (P := (PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (hSymbol_3 a) (hSymbol_3 b)
    · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (hSymbol_3 a) (hSymbol_3 b), ← hPQ a,
        ← hPQ b]
      rfl
  have h4 : ∀ᵐ z, ∀ a : L, mvPolynomialInProof_34 s τ σ ε ρ
      (((algebraMap L R a : R) : intermediateFieldInProof_4 hM ρ) : F) z = s a := by
    refine ae_all_iff.2 fun a => ?_
    have hC : ρ (MvPolynomial.C a) = algebraMap L F a := ρ.commutes a
    refine (differentiableAtIdentity_3 hτ hkerImpl
      (k := (((algebraMap L R a : R) : intermediateFieldInProof_4 hM ρ) : F)) (P := MvPolynomial.C a)
      (Q := 1) (by simp) ?_).mono
      fun z hz => ?_
    · rw [hC, map_one, div_one]
      rfl
    · rw [hz.1]
      simp [mvPolynomialEval_3]
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  refine ⟨fun a b => ?_, fun a b => ?_, h4, fun a ha => ?_, fun a => (h1 a).1.2⟩
  · rw [h2 a b, (h1 a).1.1, (h1 b).1.1, mulIdentity_246, mulIdentity_246,
      div_mul_div_comm]
  · rw [h3 a b, (h1 a).1.1, (h1 b).1.1, addIdentity_174, mulIdentity_246,
      mulIdentity_246, mulIdentity_246, div_add_div _ _ (h1 a).2.1 (h1 b).2.1]
  · rw [(h1 a).1.1]
    refine div_ne_zero ((h1 a).2.2 fun h0 => ha ?_) (h1 a).2.1
    have h5 : ((a : intermediateFieldInProof_4 hM ρ) : F) = 0 := by rw [hPQ a, h0, zero_div]
    apply Subtype.ext
    apply Subtype.ext
    exact h5

private theorem algebraicNumbersDsimpEq (hM : 0 < M) (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε) (a b : intermediateFieldInProof_4 hM ρ) :
    ∀ᵐ z, mvPolynomialInProof_34 s τ σ ε ρ ((a / b : intermediateFieldInProof_4 hM ρ) : F) z =
      mvPolynomialInProof_34 s τ σ ε ρ (a : F) z / mvPolynomialInProof_34 s τ σ ε ρ (b : F) z := by
  obtain ⟨⟨Pa, naturalInProof_63⟩, hQa, ha⟩ := existsMvPolynomial_9 hM a
  obtain ⟨⟨PbImpl, AlgebraicNumbersImpl⟩, hQb, hb⟩ := existsMvPolynomial_9 hM b
  dsimp only at hQa ha hQb hb
  by_cases hPb : ρ PbImpl = 0
  · have hb0Impl : (b : F) = 0 := by rw [hb, hPb, zero_div]
    have hab : ((a / b : intermediateFieldInProof_4      hM ρ) : F) = ρ 0 / ρ 1 := by
      rw [IntermediateField.coe_div,  hb0Impl, div_zero, map_zero, zero_div]
    filter_upwards [differentiableAtIdentity_3           hτ hkerImpl (by simp) hab,
      differentiableAtIdentity_3 hτ hkerImpl hQb          hb] with z hz hzb
    rw [hz.1, hzb.1, valueEqZero_156          hkerImpl hPb z]
    simp [mvPolynomialEval_3]
  · have hab : ((a / b : intermediateFieldInProof_4 hM ρ) : F) = ρ (Pa * AlgebraicNumbersImpl) / ρ (naturalInProof_63 * PbImpl) := by
      rw [IntermediateField.coe_div, ha, hb, map_mul, map_mul, div_div_div_eq]
    filter_upwards [differentiableAtIdentity_3 hτ hkerImpl (by rw [map_mul]; exact mul_ne_zero hQa hPb) hab,
      differentiableAtIdentity_3 hτ hkerImpl hQa ha, differentiableAtIdentity_3 hτ hkerImpl hQb hb]
      with z hz hza hzb
    rw [hz.1, hza.1, hzb.1, mulIdentity_246, mulIdentity_246, div_div_div_eq]

end Realize

theorem eNNRealBound_26 {g M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    [NumberField L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
    {ε : CharZeroDerivationRankGermData g M → ℂ} (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (hτ : SiegelImpl τ)
    (hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L s τ M σ ε)
    (hsep : VolumeIcoMatrixCondition hM ρ s τ σ ε) :
    ∫⁻ z in icoMatrix τ M, (‖mvPolynomialCoeff hM m s τ σ ε z‖₊ : ENNReal) ^ 2 ≤ m.eNNReal s := by
  have := m.isFractionRing
  choose p q _ hpq using fun c' : CharZeroDerivationRankGermData g M =>
    IsFractionRing.div_surjective (A := m.ring) (expInProof_10 hM ρ c')
  have hdivImpl : ∀ c', ∀ᵐ z, mvPolynomialInProof_34 s τ σ ε ρ (ρ (X c') / ρ (X (arithmeticAbelianHeights_5 hM))) z =
      mvPolynomialInProof_34 s τ σ ε ρ ((p c' : intermediateFieldInProof_4 hM ρ) : F) z /
        mvPolynomialInProof_34 s τ σ ε ρ ((q c' : intermediateFieldInProof_4 hM ρ) : F) z := by
    intro c'
    filter_upwards [algebraicNumbersDsimpEq hM hτ hkerImpl (p c' : intermediateFieldInProof_4 hM ρ) (q c')] with z hz
    have e : ρ (X c') / ρ (X (arithmeticAbelianHeights_5 hM)) =
        (((p c' : intermediateFieldInProof_4 hM ρ) / (q c' : intermediateFieldInProof_4 hM ρ) :
          intermediateFieldInProof_4 hM ρ) : F) := by
      rw [← (show ((expInProof_10 hM ρ c' : intermediateFieldInProof_4 hM ρ) : F) =
        ρ (X c') / ρ (X (arithmeticAbelianHeights_5 hM)) from rfl), ← hpq c']
      rfl
    rw [e]
    exact hz
  have hallImpl := (differentiableAtDistinct hM hτ hkerImpl m.ring m.ring_fg).and (ae_all_iff.2 hdivImpl)
  obtain ⟨v, hvImpl, hPv⟩ := hallImpl.exists_mem
  obtain ⟨Z, hZImpl, hAeAllIff_5⟩ := hsep
  have hT0Impl : volume (toMeasurable volume vᶜ ∪ toMeasurable volume Z) = 0 := by
    rw [measure_union_null_iff, measure_toMeasurable, measure_toMeasurable]
    exact ⟨mem_ae_iff.1 hvImpl, hZImpl⟩
  set A0Impl := icoMatrix τ M \ (toMeasurable volume vᶜ ∪ toMeasurable volume Z) with hA0Impl
  have hMeasurableSetEqDiff : MeasurableSet A0Impl := (measurableSetIcoMatrix hτ M).diff
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _))
  let x : (Fin g → ℂ) → (Fin g → ℂ) := fun z j =>
    mvPolynomialInProof_34 s τ σ ε ρ ((m.coord j : intermediateFieldInProof_4 hM ρ) : F) z
  let hDetDistinct_2 : (Fin g → ℂ) → ℂ := fun z =>
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => x w j) z (Pi.single k 1)).det
  have hZModEqDet_2 : Measurable hDetDistinct_2 := by
    have he : ∀ j k : Fin g, Measurable fun z => fderiv ℂ (fun w => x w j) z (Pi.single k 1) :=
      fun j k => measurable_fderiv_apply_const ℂ _ _
    have hdetImpl : hDetDistinct_2 = fun z => ∑ π : Equiv.Perm (Fin g), (Equiv.Perm.sign π : ℤ) •
        ∏ i, fderiv ℂ (fun w => x w (π i)) z (Pi.single i 1) := by
      funext z
      simp only [hDetDistinct_2, Matrix.det_apply, Matrix.of_apply, Units.smul_def]
    rw [hdetImpl]
    refine Finset.measurable_sum _ fun π _ => ?_
    exact (Finset.measurable_prod _ fun i _ => he (π i) i).const_smul _
  set A := A0Impl ∩ hDetDistinct_2 ⁻¹' {0}ᶜ with hA
  have isCoprimeAlgebraMap_2 : MeasurableSet A := hMeasurableSetEqDiff.inter (hZModEqDet_2 (measurableSet_singleton 0).compl)
  have hAeAllIff_2 : ∀ z ∈ A0Impl, z ∈ v := fun z hz => by
    by_contra h
    exact hz.2 (Or.inl (subset_toMeasurable _ _ h))
  have absoluteValueInProof_13 : ∀ z ∈ A, z ∈ v := fun z hz => hAeAllIff_2 z hz.1
  have phiInProof_4 : ∀ z ∈ A, z ∈ icoMatrix τ M \ Z := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (Or.inr (subset_toMeasurable _ _ h))⟩
  let φ : ∀ z, z ∈ A → (m.ring →+* ℂ) := fun z hz =>
    { toFun := fun a => mvPolynomialInProof_34 s τ σ ε ρ ((a : intermediateFieldInProof_4 hM ρ) : F) z
      map_one' := by simpa using (hPv z (absoluteValueInProof_13 z hz)).1.2.2.1 1
      map_mul' := (hPv z (absoluteValueInProof_13 z hz)).1.1
      map_zero' := by simpa using (hPv z (absoluteValueInProof_13 z hz)).1.2.2.1 0
      map_add' := (hPv z (absoluteValueInProof_13 z hz)).1.2.1 }
  let emb : ∀ X : Fin g → ℂ, {z // z ∈ A ∧ x z = X} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = X j} :=
    fun X z => ⟨φ z.1 z.2.1, RingHom.ext fun a => (hPv _ (absoluteValueInProof_13 _ z.2.1)).1.2.2.1 a,
      fun j => congrFun z.2.2 j⟩
  have hinj : ∀ X, Function.Injective (emb X) := by
    intro X z z' h
    have hφ : φ z.1 z.2.1 = φ z'.1 z'.2.1 := congrArg Subtype.val h
    by_contra hNeInProof
    obtain ⟨c', hc'⟩ := hAeAllIff_5 z.1 (phiInProof_4 _ z.2.1) z'.1 (phiInProof_4 _ z'.2.1)
      (fun e => hNeInProof (Subtype.ext e))
    apply hc'
    rw [(hPv _ (absoluteValueInProof_13 _ z.2.1)).2 c', (hPv _ (absoluteValueInProof_13 _ z'.2.1)).2 c']
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ (p c')) (RingHom.congr_fun hφ (q c'))
  have hdx : ∀ z ∈ A, ∀ j, DifferentiableAt ℂ (fun w => x w j) z := fun z hz j =>
    (hPv _ (absoluteValueInProof_13 _ hz)).1.2.2.2.2 (m.coord j)
  have hfd : ∀ z ∈ A, HasFDerivWithinAt x ((fderiv ℂ x z).restrictScalars ℝ) A z :=
    fun z hz => ((differentiableAt_pi.2 (hdx z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdetA : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det = Complex.normSq (hDetDistinct_2 z) := by
    intro z hz
    have hFderivEqContinuousLinearMap : fderiv ℂ x z = ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => x w j) z :=
      fderiv_pi (hdx z hz)
    rw [restrictScalarsEqNormSq, hFderivEqContinuousLinearMap]
    rfl
  have hform : ∀ z, mvPolynomialCoeff hM m s τ σ ε z =
      mvPolynomialInProof_34 s τ σ ε ρ ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) z * hDetDistinct_2 z :=
    fun z => rfl
  have hFderivDistinct : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det ≠ 0 := by
    intro z hz h0
    rw [hdetA z hz, Complex.normSq_eq_zero] at h0
    exact hz.2 h0
  have key : ∀ f d : ℂ, ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 =
      (‖f * d‖₊ : ENNReal) ^ 2 := by
    intro f d
    rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
      ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  calc ∫⁻ z in icoMatrix τ M, (‖mvPolynomialCoeff hM m s τ σ ε z‖₊ : ENNReal) ^ 2
      = ∫⁻ z in A0Impl, (‖mvPolynomialCoeff hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
        (setLIntegral_congr (sdiff_null_ae_eq_self hT0Impl)).symm
    _ = ∫⁻ z in A0Impl, A.indicator (fun z => (‖mvPolynomialCoeff hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z := by
        refine setLIntegral_congr_fun hMeasurableSetEqDiff fun z hz => ?_
        by_cases hzAImpl : z ∈ A
        · rw [Set.indicator_of_mem hzAImpl]
        · rw [Set.indicator_of_notMem hzAImpl]
          have h0 : hDetDistinct_2 z = 0 := by
            by_contra h
            exact hzAImpl ⟨hz, h⟩
          rw [hform, h0, mul_zero]
          simp
    _ ≤ ∫⁻ z, A.indicator (fun z => (‖mvPolynomialCoeff hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in A, (‖mvPolynomialCoeff hM m s τ σ ε z‖₊ : ENNReal) ^ 2 := lintegral_indicator isCoprimeAlgebraMap_2 _
    _ = ∫⁻ z in A, ENNReal.ofReal |((fderiv ℂ x z).restrictScalars ℝ).det| *
        (‖mvPolynomialInProof_34 s τ σ ε ρ ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) z‖₊ : ENNReal) ^ 2 := by
        refine setLIntegral_congr_fun isCoprimeAlgebraMap_2 fun z hz => ?_
        rw [hdetA z hz, key, ← hform]
    _ ≤ ∫⁻ X, ∑' z : {z // z ∈ A ∧ x z = X},
        (‖mvPolynomialInProof_34 s τ σ ε ρ ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) z‖₊ : ENNReal) ^ 2 :=
      eNNRealLeSum volume isCoprimeAlgebraMap_2 hfd hFderivDistinct _
    _ ≤ m.eNNReal s := by
      unfold TopFormModel.eNNReal
      exact lintegral_mono fun X =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj X) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

end Arithmetic.AbelianHeights.MeasureUnionNullIffMeasurableProdTheory
