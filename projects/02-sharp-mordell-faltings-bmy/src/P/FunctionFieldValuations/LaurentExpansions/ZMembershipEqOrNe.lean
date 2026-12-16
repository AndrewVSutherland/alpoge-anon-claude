import P.FunctionFieldValuations.LaurentExpansions.Points

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing WithZero
open scoped Classical LaurentSeries
namespace InvMulLtOneLocalityTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem expIdentity_212 {P : valuationSubringInProof K L} {u : L} (h : P.valuationIdentity u = 1) : P.1 u = exp (-1) := by
  have u0 : u ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at h
  rw [P.subtypeIdentity u0, h]

theorem finitePlaceLeOne {P x : valuationSubringInProof K L} {k : ℕ} {z : L} (hz : z ∈ pImpl (k • mvPolynomialEqAeval x)) (h : P ≠ x) : P.1 z ≤ 1 := by
  simpa [Finsupp.single_eq_of_ne h] using withZeroIff.1 hz P

theorem expBound_9 {x : valuationSubringInProof K L} {k : ℕ} {z : L} (hz : z ∈ pImpl (k • mvPolynomialEqAeval x)) : x.1 z ≤ exp (k : ℤ) := by
  simpa using withZeroIff.1 hz x

theorem coeffIdentity_79 (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (l : ℤ) : (J (a • z)).coeff l = a * (J z).coeff l := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

variable [IsAlgClosed K] [submoduleInProof_4 K L]

theorem aEqZero {y : L} (h : ∀ P : valuationSubringInProof K L, P.1 y ≤ 1) {P : valuationSubringInProof K L} (hP : P.1 y < 1) : y = 0 := by
  have : y ∈ pImpl (-mvPolynomialEqAeval P) := withZeroIff.2 fun R => by
    rcases eq_or_ne R P with rfl | c
    · simpa using OfSubmoduleQuotientExpEqOneTheory.valuationLtOne_8.1 hP
    · simpa [Finsupp.single_eq_of_ne c] using h R
  rwa [botIdentity_4 (by simp), Submodule.mem_bot] at this

variable [CharZero K] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L} {ν : ValuationSubringTranscendentalPair W f Q} {i : Fin m}
  {k : ℕ} {z : L} (h : ValuationSubringData_7) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem comapSubmoduleMembership_7 (ht : ν.ContinuousOnClosedBallCondition) (hz : z ∈ pImpl (k • mvPolynomialEqAeval (Q i))) (hV : z ∈ (ν.logLeLogHeight i).1.V) :
    z * comapSubmodule_5 (Q i) f ^ k ∈ subringInProof_112 ν i := by
  obtain ⟨⟨o, u, -⟩, -, p, -⟩ := h.valuationSubringInProof_24 K L W hW f m Q ν ht i
  obtain ⟨u1, primrecGtUnpair⟩ := (p _).1 u
  refine (p _).2 ⟨mul_mem hV (pow_mem u1 k), fun P hP => ?_⟩
  rw [map_mul, map_pow]
  rcases eq_or_ne P (Q i) with rfl | c
  · rw [expIdentity_212 o]
    refine (mul_le_mul_left (expBound_9 hz) _).trans_eq ?_
    rw [← exp_nsmul, ← exp_add]; simp
  · exact mul_le_one' (finitePlaceLeOne hz c) (pow_le_one' (primrecGtUnpair P hP) k)

theorem detLogIffSubring (hz : z ∈ pImpl (k • mvPolynomialEqAeval (Q i))) (hV : ∀ V ∈ isReducedCompleteOrthogonal W f, z ∈ V.V) {U : ValuationSubring L}
    (hU : HermiteCondition W U) (hf : ¬ MatrixAlgCondition K U f) (c : detLog W f U ≠ subringInProof_112 ν i) : z ∈ detLog W f U :=
  h.locality K L W hW f ν.tr U hU hf z (fun b hb _ => hV _ hb) fun P hP => finitePlaceLeOne hz fun e =>
    c (by rw [← hP, e]; exact (ν.centre i).symm)

theorem aevalAevalEqZero (ht : ν.ContinuousOnClosedBallCondition) {J : L →ₐ[K] K⸨X⸩} (hJImpl : InfinitePlaceFinitePlaceCondition (Q i) (comapSubmodule_5 (Q i) f) J)
    (hz : z ∈ pImpl (k • mvPolynomialEqAeval (Q i))) (hV : ∀ V ∈ isReducedCompleteOrthogonal W f, z ∈ V.V) (hc : ∀ l ≤ 0, W.valuation ((J z).coeff l) < 1) :
    ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity z = 0 := by
  obtain ⟨⟨-, u, o⟩, one, p, -⟩ := h.valuationSubringInProof_24 K L W hW f m Q ν ht i
  obtain ⟨_, _, bV, bbImpl, -⟩ := h.basic K L W hW
  have z0 := hV _ (ν.hMem_4 i)
  have a0 : (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity z) < 1 := by
    have := ((h.valuationSubringInProof_52 K L W hW f m Q ν ht i J hJImpl _ (comapSubmoduleMembership_7 h hW ht hz z0)).2 (k + 1)).1 fun l hl => by
      have := ((h.valuationSubringInProof_20 K L _ _).2 J hJImpl z).2.2 k (l - k)
      rw [zpow_natCast, sub_add_cancel] at this
      rw [this]
      exact hc _ (by omega)
    have u1 := ((p _).1 u).1
    rw [OrderEmbOfFinCondition.polynomialIdentityIdentity _ z0 (pow_mem u1 k), OrderEmbOfFinCondition.redIdentity_4 _ u1, map_mul, map_pow, expIdentity_212 o, ← exp_nsmul,
      ← le_div_iff₀ exp_pos, ← exp_sub] at this
    refine OfSubmoduleQuotientExpEqOneTheory.valuationLtOne_8.2 (this.trans_eq ?_)
    congr 1; simp
  have evalLePow_2 : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.detLog f ≠ subringInProof_112 ν i → z ∈ b.detLog f := fun b c =>
    detLogIffSubring h hW hz hV (bbImpl b).1 ((bbImpl b).2 f).1 c
  have reg : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.2.1 (b.1.polynomialIdentity z) ≤ 1 := fun b hb => by
    by_cases c : b.detLog f = subringInProof_112 ν i
    · rw [one b hb c]; exact a0.le
    · exact (((bbImpl b).2 z).2.1.1 ((h.contractInProof K L W hW f ν.tr _ (bbImpl b).1).2.2.1 (evalLePow_2 b c))).2
  have zero : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.2.1 (b.1.polynomialIdentity z) < 1 → b.1.polynomialIdentity z = 0 := fun b hb hl => by
    have := (bV b.1).1
    exact aEqZero (fun P => reg ⟨b.1, P⟩ hb) hl
  have := h.connected K L W hW f ν.tr {V ∈ isReducedCompleteOrthogonal W f | V.polynomialIdentity z = 0} (fun _ a => a.1)
    ⟨_, ν.hMem_4 i, zero _ (ν.hMem_4 i) a0⟩ fun b b' hb hb' e => by
      by_cases c : b.detLog f = subringInProof_112 ν i
      · rw [one b' hb' (e ▸ c), ← one b hb.1 c]; exact hb
      · have := ((h.contractInProof K L W hW f ν.tr _ (bbImpl b).1).2.2.2.2.2.2.2.1 _ (bbImpl b').1).1 e z (evalLePow_2 b c)
        exact ⟨hb', zero b' hb' (((bbImpl b').2 z).2.2.1 (this.2 (((bbImpl b).2 z).2.2.2 ⟨hV _ hb.1, by
          rw [hb.2]; simp⟩))).2⟩
  exact fun V a => (this.ge a).2

theorem zMembership_35 (ht : ν.ContinuousOnClosedBallCondition) {J : L →ₐ[K] K⸨X⸩} (hJImpl : InfinitePlaceFinitePlaceCondition (Q i) (comapSubmodule_5 (Q i) f) J)
    (hz : z ∈ pImpl (k • mvPolynomialEqAeval (Q i))) (hc : ∀ l ≤ 0, (J z).coeff l ∈ W) : ∀ V ∈ isReducedCompleteOrthogonal W f, z ∈ V.V := by
  obtain ⟨-, -, bV, -⟩ := h.basic K L W hW
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  choose a ha using fun V => (bV V).2.1 z
  obtain ⟨V₀, h₀, valuationBound⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  have key : ∀ (c : K) V, c * a V ∈ W → c • z ∈ V.V := fun c V e => by
    rw [← V.V.valuation_le_one_iff, Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, V.V.valuation_le_one_iff]
    exact (V.above _).2 e
  rcases le_or_gt (W.valuation (a V₀)) 1 with c | c
  · intro V hV
    simpa using key 1 V (by rw [one_mul, ← W.valuation_le_one_iff]; exact (valuationBound V hV).trans c)
  have p := zero_lt_one.trans c
  have a0 : a V₀ ≠ 0 := fun e => by simp [e] at p
  refine absurd (aevalAevalEqZero h hW ht hJImpl (Submodule.smul_mem _ (a V₀)⁻¹ hz) (fun V hV => key _ V ?_)
    (fun l hl => ?_) V₀ h₀) (V₀.polynomialIdentityIffValuation_2.2 ?_)
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ p]; exact valuationBound V hV
  · rw [coeffIdentity_79, map_mul, map_inv₀, inv_mul_lt_one₀ p]
    exact ((W.valuation_le_one_iff _).2 (hc l hl)).trans_lt c
  · rw [Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one]

end InvMulLtOneLocalityTheory
open InvMulLtOneLocalityTheory

theorem zMembershipEqOrNe (h : ValuationSubringData_7) : LaurentExpansions.RealRangeCondition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J hJImpl k z hz hc
  have hV := zMembership_35 h hW ht hJImpl hz hc
  refine ⟨comapSubmoduleMembership_7 h hW ht hz (hV _ (ν.hMem_4 i)), fun j => ?_⟩
  rcases eq_or_ne j i with rfl | c
  · rcases le_or_gt ((Q j).1 z) 1 with e | e
    · have := ((h.valuationSubringInProof_20 K L _ _).2 J hJImpl z).2.1 0 e
      rw [zpow_zero, mul_one] at this
      exact this ▸ hc _ (by simp)
    · rw [valuationSubringInProof.valueEqZero_124 _ e]; exact zero_mem _
  · obtain ⟨a, b⟩ := (h.basic K L W hW).2.2.2.2 (Q j)
    refine ((b z).2.1.1 ((h.contractInProof K L W hW f ν.tr _ a).2.2.1 (detLogIffSubring (ν := ν) h hW hz hV a (b f).1 fun e =>
      c (ν.inj ?_)))).2
    exact (h.valuationSubringInProof_24 K L W hW f m Q ν ht i).2.1 _ (ν.hMem_4 j) ((ν.centre j).trans e)

end Arithmetic.FunctionFieldValuations.LaurentExpansions
