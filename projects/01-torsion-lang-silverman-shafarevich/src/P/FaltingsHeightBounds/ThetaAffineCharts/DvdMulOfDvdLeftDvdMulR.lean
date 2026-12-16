module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {i : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}

private def aevalElim_5 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) P

private theorem equivEqAevalElim (P : MvPolynomial (CharZeroDerivationRankGermData g M) L)
    (z : Fin g → ℂ) :
    mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) P z = aevalElim_5 i τ P z := by
  simp [mvPolynomialEval_3, aevalElim_5]

private theorem aevalElimEqZero_2 {P : MvPolynomial (CharZeroDerivationRankGermData g M) L}
    (hP : P ∈ idealMvPolynomial_3 L i τ M) (z : Fin g → ℂ) : aevalElim_5 i τ P z = 0 := by
  have key : ∀ Q : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => expInProof_2 M τ z c) Q) z = aevalElim_5 i τ Q z := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [aevalElim_5]
    | add p q hp hq => simp_all [aevalElim_5]
    | mul_X p c hp => simp_all [aevalElim_5]
  rw [idealMvPolynomial_3, RingHom.mem_ker] at hP
  rw [← key, hP]
  rfl

private theorem aevalElimNeZero (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69) (hτ : SiegelImpl τ)
    (hρ : RingHomKerCondition L i τ M F ρ) {Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, aevalElim_5 i τ Q z ≠ 0 := by
  have hQ' : Q ∉ idealMvPolynomial_3 L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hQ
  exact existsMemOfMeasureNeZeroOfAe g M τ hτ L i Q hQ'

private theorem equivEqAevalElim_2 (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69) (hτ : SiegelImpl τ)
    (hρ : RingHomKerCondition L i τ M F ρ) {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      aevalElim_5 i τ P z / aevalElim_5 i τ Q z := by
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  have hdefImpl : ∀ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      aevalElim_5 i τ hex.choose.1 z / aevalElim_5 i τ hex.choose.2 z := by
    intro z
    rw [mvPolynomialInProof_34]
    split_ifs
    rw [equivEqAevalElim, equivEqAevalElim]
  obtain ⟨hQ', hx⟩ := hex.choose_spec
  have hrel : hex.choose.1 * Q - P * hex.choose.2 ∈ idealMvPolynomial_3 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    rw [div_eq_div_iff hQ hQ'] at hx
    exact hx.symm
  filter_upwards [aevalElimNeZero existsMemOfMeasureNeZeroOfAe hτ hρ hQ,
    aevalElimNeZero existsMemOfMeasureNeZeroOfAe hτ hρ hQ'] with z hz hz'
  have h0 := aevalElimEqZero_2 hrel z
  rw [hdefImpl, div_eq_div_iff hz' hz]
  simp only [aevalElim_5, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem existsMvPolynomial_21 (hM : 0 < M) {x : F} (hx : x ∈ intermediateFieldInProof_4 hM ρ) :
    ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨X c, _, h0, rfl⟩
  | algebraMap a => exact ⟨C a, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    refine ⟨P * S + R * Q, Q * S, by simp [hQ, hS], ?_⟩
    rw [div_add_div _ _ hQ hS]
    simp only [map_add, map_mul]
    ring
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    exact ⟨P * R, Q * S, by simp [hQ, hS], by rw [div_mul_div_comm]; simp⟩

private theorem equivIdentity_58 (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69) (hτ : SiegelImpl τ)
    (hρ : RingHomKerCondition L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (x * y) z =
      mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ x z *
        mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have hAddLeS : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q * (ρ R / ρ S) = ρ (P * R) / ρ (Q * S) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  filter_upwards [equivEqAevalElim_2 (P := P) existsMemOfMeasureNeZeroOfAe hτ hρ hQ, equivEqAevalElim_2 (P := R) existsMemOfMeasureNeZeroOfAe hτ hρ hS,
    equivEqAevalElim_2 (P := P * R) existsMemOfMeasureNeZeroOfAe hτ hρ hAddLeS] with z h1 h2 h3
  rw [e, h1, h2, h3]
  simp only [aevalElim_5, eval₂_mul]
  rw [div_mul_div_comm]

private theorem equivIdentity_34 (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69) (hτ : SiegelImpl τ)
    (hρ : RingHomKerCondition L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (x + y) z =
      mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ x z +
        mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have hAddLeS : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q + ρ R / ρ S = ρ (P * S + R * Q) / ρ (Q * S) := by
    rw [div_add_div _ _ hQ hS]; simp only [map_add, map_mul]; ring
  filter_upwards [equivEqAevalElim_2 (P := P) existsMemOfMeasureNeZeroOfAe hτ hρ hQ, equivEqAevalElim_2 (P := R) existsMemOfMeasureNeZeroOfAe hτ hρ hS,
    equivEqAevalElim_2 (P := P * S + R * Q) existsMemOfMeasureNeZeroOfAe hτ hρ hAddLeS, aevalElimNeZero existsMemOfMeasureNeZeroOfAe hτ hρ hQ,
    aevalElimNeZero existsMemOfMeasureNeZeroOfAe hτ hρ hS] with z h1 h2 h3 hq hs
  rw [e, h1, h2, h3, div_add_div _ _ hq hs]
  simp only [aevalElim_5, eval₂_mul, eval₂_add]
  ring

private theorem equivIdentity_31 (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69) (hτ : SiegelImpl τ)
    (hρ : RingHomKerCondition L i τ M F ρ) (a : L) :
    ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (algebraMap L F a) z = i a := by
  have h : algebraMap L F a = ρ (C a) / ρ 1 := by simp
  filter_upwards [equivEqAevalElim_2 (P := C a) (Q := 1) existsMemOfMeasureNeZeroOfAe hτ hρ (by simp)] with z hz
  rw [h, hz]
  simp [aevalElim_5]

private theorem analyticOnNhdAevalElim (hAn : MatrixSiegelCondition) (hτ : SiegelImpl τ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    AnalyticOnNhd ℂ (aevalElim_5 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : aevalElim_5 i τ (C a : MvPolynomial (CharZeroDerivationRankGermData g M) L) = fun _ => i a := by
      funext z; simp [aevalElim_5]
    rw [e]; exact analyticOnNhd_const
  | add p q hp hq =>
    have e : aevalElim_5 i τ (p + q) = fun z => aevalElim_5 i τ p z +
        aevalElim_5 i τ q z := by
      funext z; simp [aevalElim_5]
    rw [e]; exact hp.add hq
  | mul_X p c hp =>
    have e : aevalElim_5 i τ (p * X c) = fun z => aevalElim_5 i τ p z *
        expInProof_2 M τ z c := by
      funext z; simp [aevalElim_5]
    rw [e]; exact hp.mul (hAn g M τ hτ c)

private theorem eEqZero {f h : (Fin g → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (hfh : ∀ z, f z * h z = 0) (z₀ : Fin g → ℂ) (hz₀ : f z₀ ≠ 0) : ∀ z, h z = 0 := by
  have logHeightLeFinrank : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hf z₀ (Set.mem_univ _)).continuousAt.eventually_ne hz₀] with z hz
    exact (mul_eq_zero.1 (hfh z)).resolve_left hz
  intro z
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z₀)
    logHeightLeFinrank (Set.mem_univ z)

private theorem valueEqZero_1476 {ι : Type} (S : Finset ι)
    (u : ι → (Fin g → ℂ) → ℂ) (hu : ∀ r, AnalyticOnNhd ℂ (u r) Set.univ)
    (h : ∀ z, ∏ r ∈ S, u r z = 0) : ∃ r ∈ S, ∀ z, u r z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd (h 0) (by simp)
  | @insert a s ha ih =>
    by_cases h0 : ∀ z, u a z = 0
    · exact ⟨a, Finset.mem_insert_self a s, h0⟩
    push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    have hprodImpl : AnalyticOnNhd ℂ (fun z => ∏ r ∈ s, u r z) Set.univ := by
      have := Finset.analyticOnNhd_prod (𝕜 := ℂ) s (fun r _ => hu r)
      convert this using 1
      funext z
      simp [Finset.prod_apply]
    obtain ⟨r, hr, hr0⟩ := ih (eEqZero (hu a) hprodImpl
      (fun z => by rw [← Finset.prod_insert (f := fun r => u r z) ha]; exact h z) z₀ hz₀)
    exact ⟨r, Finset.mem_insert_of_mem hr, hr0⟩

private theorem equivEqR (hAn : MatrixSiegelCondition) (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69)
    (hτ : SiegelImpl τ) (hρ : RingHomKerCondition L i τ M F ρ) {x : F}
    (hx : ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (halg : IsAlgebraic L x) :
    ∃ r : ℂ, ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ x z = r := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree
  set R : MvPolynomial (CharZeroDerivationRankGermData g M) L :=
    ∑ n ∈ Finset.range (d + 1), C (p.coeff n) * P ^ n * Q ^ (d - n) with hR
  have hMulEqLeTrans_3 : ρ R = 0 := by
    have key : ρ R = ρ Q ^ d * Polynomial.aeval (ρ P / ρ Q) p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, hR, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.algHom_C, Algebra.smul_def, div_pow,
        ← pow_mul_pow_sub (ρ Q) hn']
      field_simp
    rw [key, hpx, mul_zero]
  have hmem : R ∈ idealMvPolynomial_3 L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hMulEqLeTrans_3
  have hallImpl : ∀ z, ∑ n ∈ Finset.range (d + 1), i (p.coeff n) * aevalElim_5 i τ P z ^ n *
      aevalElim_5 i τ Q z ^ (d - n) = 0 := by
    intro z
    have h0 := aevalElimEqZero_2 hmem z
    simpa [hR, aevalElim_5, MvPolynomial.eval₂_sum] using h0
  have hp' : p.map i ≠ 0 := Polynomial.map_ne_zero hp0
  have oneLeExpExp : ∀ z, aevalElim_5 i τ Q z ≠ 0 →
      (p.map i).eval (aevalElim_5 i τ P z / aevalElim_5 i τ Q z) = 0 := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective i.injective]
    have e : ∑ n ∈ Finset.range (d + 1), (p.map i).coeff n *
        (aevalElim_5 i τ P z / aevalElim_5 i τ Q z) ^ n =
        (aevalElim_5 i τ Q z ^ d)⁻¹ * ∑ n ∈ Finset.range (d + 1), i (p.coeff n) *
          aevalElim_5 i τ P z ^ n * aevalElim_5 i τ Q z ^ (d - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [Polynomial.coeff_map, div_pow, ← pow_mul_pow_sub (aevalElim_5 i τ Q z) hn']
      field_simp
    rw [e, hallImpl z, mul_zero]
  have hPa := analyticOnNhdAevalElim (i := i) hAn hτ P
  have hQa := analyticOnNhdAevalElim (i := i) hAn hτ Q
  have hPc : Continuous (aevalElim_5 i τ P) := continuousOn_univ.1 hPa.continuousOn
  have hQc : Continuous (aevalElim_5 i τ Q) := continuousOn_univ.1 hQa.continuousOn
  set S := (p.map i).roots.toFinset
  have hG : ∀ z, ∏ r ∈ S, (aevalElim_5 i τ P z - r * aevalElim_5 i τ Q z) = 0 := by
    have hcont : Continuous fun z =>
        ∏ r ∈ S, (aevalElim_5 i τ P z - r * aevalElim_5 i τ Q z) :=
      continuous_finsetProd _ fun r _ => hPc.sub (continuous_const.mul hQc)
    have hae : (fun z => ∏ r ∈ S, (aevalElim_5 i τ P z - r * aevalElim_5 i τ Q z))
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [aevalElimNeZero existsMemOfMeasureNeZeroOfAe hτ hρ hQ] with z hz
      apply Finset.prod_eq_zero (i := aevalElim_5 i τ P z / aevalElim_5 i τ Q z)
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp']
        exact oneLeExpExp z hz
      · rw [div_mul_cancel₀ _ hz, sub_self]
    intro z
    exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hcont continuous_const).1 hae) z
  obtain ⟨r, -, hr⟩ := valueEqZero_1476 S
    (fun r z => aevalElim_5 i τ P z - r * aevalElim_5 i τ Q z)
    (fun r => hPa.sub (analyticOnNhd_const.mul hQa)) hG
  refine ⟨r, ?_⟩
  filter_upwards [equivEqAevalElim_2 (P := P) existsMemOfMeasureNeZeroOfAe hτ hρ hQ,
    aevalElimNeZero existsMemOfMeasureNeZeroOfAe hτ hρ hQ] with z h1 hz
  rw [h1, div_eq_iff hz]
  linear_combination hr z

private theorem algebraicClosureIdentity_11 (hAn : MatrixSiegelCondition) (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69)
    (hτ : SiegelImpl τ) (hρ : RingHomKerCondition L i τ M F ρ) (hM : 0 < M) :
    ∃ ψ : algebraicClosure L (intermediateFieldInProof_4 hM ρ) →+* ℂ,
      (∀ x : algebraicClosure L (intermediateFieldInProof_4 hM ρ), ∀ᵐ z,
        mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
          (((x : intermediateFieldInProof_4 hM ρ)) : F) z = ψ x) ∧
      ∀ a : L, ψ (algebraMap L _ a) = i a := by
  have hrep : ∀ x : intermediateFieldInProof_4 hM ρ, ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => existsMvPolynomial_21 hM x.2
  have hconst : ∀ x : algebraicClosure L (intermediateFieldInProof_4 hM ρ), ∃ r : ℂ, ∀ᵐ z,
      mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (((x : intermediateFieldInProof_4 hM ρ)) : F) z =
        r := by
    intro x
    have h1 : IsAlgebraic L (x : intermediateFieldInProof_4 hM ρ) := mem_algebraicClosure_iff.1 x.2
    have h2 : IsAlgebraic L ((x : intermediateFieldInProof_4 hM ρ) : F) :=
      IntermediateField.isAlgebraic_iff.1 h1
    exact equivEqR hAn existsMemOfMeasureNeZeroOfAe hτ hρ (hrep x) h2
  choose placeInProof_31 hMapZeroIdentity using hconst
  have hNeInProof : (ae (volume : Measure (Fin g → ℂ))).NeBot :=
    ae_neBot.2 (NeZero.ne _)
  have eqc : ∀ r s : ℂ, (∀ᵐ _z : Fin g → ℂ, r = s) → r = s := fun r s h => h.exists.choose_spec
  refine ⟨{ toFun := placeInProof_31, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    hMapZeroIdentity, ?_⟩
  · apply eqc
    filter_upwards [hMapZeroIdentity 1, equivIdentity_31 existsMemOfMeasureNeZeroOfAe hτ hρ (1 : L)] with z h1 h2
    rw [← h1, show (((1 : algebraicClosure L (intermediateFieldInProof_4 hM ρ)) :
      intermediateFieldInProof_4 hM ρ) : F) = algebraMap L F 1 by simp, h2, map_one]
  · intro x y
    show placeInProof_31 (x * y) = placeInProof_31 x * placeInProof_31 y
    apply eqc
    filter_upwards [hMapZeroIdentity (x * y), hMapZeroIdentity x, hMapZeroIdentity y, equivIdentity_58 existsMemOfMeasureNeZeroOfAe hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · show placeInProof_31 0 = 0
    apply eqc
    filter_upwards [hMapZeroIdentity 0, equivIdentity_31 existsMemOfMeasureNeZeroOfAe hτ hρ (0 : L)] with z h1 h2
    rw [← h1, show (((0 : algebraicClosure L (intermediateFieldInProof_4 hM ρ)) :
      intermediateFieldInProof_4 hM ρ) : F) = algebraMap L F 0 by simp, h2, map_zero]
  · intro x y
    show placeInProof_31 (x + y) = placeInProof_31 x + placeInProof_31 y
    apply eqc
    filter_upwards [hMapZeroIdentity (x + y), hMapZeroIdentity x, hMapZeroIdentity y, equivIdentity_34 existsMemOfMeasureNeZeroOfAe hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · intro a
    show placeInProof_31 (algebraMap L _ a) = i a
    apply eqc
    filter_upwards [hMapZeroIdentity (algebraMap L _ a), equivIdentity_31 existsMemOfMeasureNeZeroOfAe hτ hρ a] with z h1 h2
    rw [← h1, ← h2]
    rfl

private theorem algebraMapEqZero_21 {C A : Type} [Field C] [CommRing A] [Algebra C A]
    [Algebra.FiniteType C A] (m : Ideal A) [m.IsMaximal] (ψ : C →+* ℂ) :
    ∃ φ : A →+* ℂ, (∀ x, φ (algebraMap C A x) = ψ x) ∧ ∀ k ∈ m, φ k = 0 := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType C (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C m)
      (Ideal.Quotient.mkₐ_surjective C m)
  have : Module.Finite C (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let _ : Algebra C ℂ := ψ.toAlgebra
  let lift : (A ⧸ m) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk m), fun x => ?_, fun k hk => ?_⟩
  · show lift (Ideal.Quotient.mk m (algebraMap C A x)) = ψ x
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact lift.commutes x
  · show lift (Ideal.Quotient.mk m k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hk, map_zero]

private theorem algebraMapEqZero_43 (hAn : MatrixSiegelCondition) (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69)
    (hτ : SiegelImpl τ) (hρ : RingHomKerCondition L i τ M F ρ) (hM : 0 < M) (b : CharZeroDerivationRankGermData g M)
    (m : Ideal (coordBlowupChartRing hM ρ b)) [m.IsMaximal] :
    ∃ φ : coordBlowupChartRing hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (coordBlowupChartRing hM ρ b) a) = i a) ∧
      (∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
        ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
          (((k : intermediateFieldInProof_4 hM ρ)) : F) z = φ k) ∧
      ∀ k ∈ m, φ k = 0 := by
  classical
  obtain ⟨ψ, hψ, hAlgebraMapIdentity_25⟩ := algebraicClosureIdentity_11 hAn existsMemOfMeasureNeZeroOfAe hτ hρ hM
  have hCA : ∀ x : algebraicClosure L (intermediateFieldInProof_4 hM ρ),
      (x : intermediateFieldInProof_4 hM ρ) ∈ coordBlowupChartRing hM ρ b := fun x =>
    Algebra.subset_adjoin (Set.mem_union_left _ (mem_algebraicClosure_iff.1 x.2))
  let ι : algebraicClosure L (intermediateFieldInProof_4 hM ρ) →+* coordBlowupChartRing hM ρ b :=
    { toFun := fun x => ⟨x, hCA x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (algebraicClosure L (intermediateFieldInProof_4 hM ρ)) (coordBlowupChartRing hM ρ b) :=
    ι.toAlgebra
  have : Algebra.FiniteType (algebraicClosure L (intermediateFieldInProof_4 hM ρ))
      (coordBlowupChartRing hM ρ b) := by
    refine ⟨⟨Finset.univ.image fun c =>
      (⟨_, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ : coordBlowupChartRing hM ρ b), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨c, rfl⟩
      · change algebraMap (algebraicClosure L (intermediateFieldInProof_4 hM ρ)) _
          ⟨x, mem_algebraicClosure_iff.2 hx⟩ ∈ _
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩))
    | algebraMap a =>
      change algebraMap (algebraicClosure L (intermediateFieldInProof_4 hM ρ)) _
        ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap a)⟩ ∈ _
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      change (⟨x, hx⟩ + ⟨y, hy⟩ : coordBlowupChartRing hM ρ b) ∈ _
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ * ⟨y, hy⟩ : coordBlowupChartRing hM ρ b) ∈ _
      exact mul_mem ihx ihy
  obtain ⟨φ, hTensorProductLift, measurableInProof_43⟩ := algebraMapEqZero_21 m ψ
  refine ⟨φ, fun a => (hTensorProductLift _).trans (hAlgebraMapIdentity_25 a), fun k hk => ?_, measurableInProof_43⟩
  filter_upwards [hψ ⟨(k : intermediateFieldInProof_4 hM ρ), mem_algebraicClosure_iff.2 hk⟩] with z hz
  rw [hz]
  exact (hTensorProductLift _).symm

private theorem continuousOnEqEquiv (hAn : MatrixSiegelCondition) (existsMemOfMeasureNeZeroOfAe : MatrixSiegelCondition_69)
    (hτ : SiegelImpl τ) (hρ : RingHomKerCondition L i τ M F ρ) (hM : 0 < M) {b : CharZeroDerivationRankGermData g M}
    (φ : coordBlowupChartRing hM ρ b →+* ℂ)
    (coordBlowupChartRingIsAlgebraic : ∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
      ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldInProof_4 hM ρ)) : F) z = φ k)
    {z₀ : Fin g → ℂ} (hz₀ : expInProof_2 M τ z₀ b ≠ 0)
    (expInProof_152 : ∀ c, φ ⟨expInProof_10 hM ρ c / expInProof_10 hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
        expInProof_2 M τ z₀ c / expInProof_2 M τ z₀ b)
    (k : coordBlowupChartRing hM ρ b) :
    ∃ G : (Fin g → ℂ) → ℂ, ContinuousOn G {z | expInProof_2 M τ z b ≠ 0} ∧ G z₀ = φ k ∧
      ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldInProof_4 hM ρ)) : F) z = G z := by
  have hrep : ∀ x : intermediateFieldInProof_4 hM ρ, ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => existsMvPolynomial_21 hM x.2
  have hθ : ∀ c, Continuous fun z => expInProof_2 M τ z c := fun c =>
    continuousOn_univ.1 (hAn g M τ hτ c).continuousOn
  have hb : expInProof_10 hM ρ b ≠ 0 := by
    intro h0
    have e : (⟨expInProof_10 hM ρ b / expInProof_10 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : coordBlowupChartRing hM ρ b) = 0 :=
      Subtype.ext (by simp [h0])
    have := expInProof_152 b
    rw [e, map_zero, div_self hz₀] at this
    exact zero_ne_one this
  have hbF : ρ (X b) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ≠ 0 := by
    intro h0
    apply hb
    exact Subtype.ext h0
  obtain ⟨eqnsInProof_3, hClosedBallMembership⟩ := div_ne_zero_iff.1 hbF
  obtain ⟨x, hx⟩ := k
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, rfl⟩
    · exact ⟨fun _ => φ ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩,
        continuousOn_const, rfl, coordBlowupChartRingIsAlgebraic ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩ hx⟩
    · refine ⟨fun z => expInProof_2 M τ z c / expInProof_2 M τ z b,
        (hθ c).continuousOn.div (hθ b).continuousOn fun z hz => hz, (expInProof_152 c).symm, ?_⟩
      have e : (((expInProof_10 hM ρ c / expInProof_10 hM ρ b : intermediateFieldInProof_4 hM ρ)) :
          F) = ρ (X c) / ρ (X b) := by
        rw [IntermediateField.coe_div]
        exact div_div_div_cancel_right₀ hClosedBallMembership _ _
      filter_upwards [equivEqAevalElim_2 (P := X c) existsMemOfMeasureNeZeroOfAe hτ hρ eqnsInProof_3] with z hz
      rw [e, hz]
      simp [aevalElim_5]
  | algebraMap a =>
    exact ⟨fun _ => φ ⟨_, Subalgebra.algebraMap_mem _ a⟩, continuousOn_const, rfl,
      coordBlowupChartRingIsAlgebraic _ (isAlgebraic_algebraMap a)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z + G₂ z, hc₁.add hc₂, ?_, ?_⟩
    · show G₁ z₀ + G₂ z₀ = φ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, equivIdentity_34 existsMemOfMeasureNeZeroOfAe hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z * G₂ z, hc₁.mul hc₂, ?_, ?_⟩
    · show G₁ z₀ * G₂ z₀ = φ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, equivIdentity_58 existsMemOfMeasureNeZeroOfAe hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl

private theorem continuousOnDistinct_5 (hAn : MatrixSiegelCondition) (hτ : SiegelImpl τ)
    (b : CharZeroDerivationRankGermData g M) (I : Fin g → CharZeroDerivationRankGermData g M) :
    ContinuousOn (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
        (Pi.single k 1)).det) {z | expInProof_2 M τ z b ≠ 0} := by
  have infinitePlaceInProof_41 : ∀ j, AnalyticOnNhd ℂ
      (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b)
      {z | expInProof_2 M τ z b ≠ 0} := fun j =>
    ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
      ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun z hz => hz
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.matrix_det (continuous_matrix fun j k => ?_)
  exact continuousOn_iff_continuous_domRestrict.1
    (((infinitePlaceInProof_41 j).fderiv.continuousOn).clm_apply continuousOn_const)

theorem dvdMulOfDvdLeftDvdMulR : ArithmeticAbelianHeightsCondition_61 := by
  intro hAn existsMemOfMeasureNeZeroOfAe reflInProof_13 reflInProof_15 reflInProof_10 g
  obtain ⟨M₁, hM₁, hEqc⟩ := reflInProof_13 g
  obtain ⟨M₂, hM₂, hEqc_3⟩ := reflInProof_15 g
  obtain ⟨M₃, hComputable, hEqc_2⟩ := reflInProof_10 g
  refine ⟨M₁ * M₂ * M₃, by positivity, ?_⟩
  intro M hM hdivImpl τ hτ L _ _ i y hy F _ _ ρ hρ m hm b
  have d₁ : M₁ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_right M₁ M₂) M₃).trans hdivImpl
  have d₂ : M₂ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_left M₂ M₁) M₃).trans hdivImpl
  have d₃ : M₃ ∣ M := (dvd_mul_left M₃ _).trans hdivImpl
  obtain ⟨c, hc0, hJb⟩ := hEqc_2 M hM d₃ τ hτ L i y hy F ρ hρ m hm
  choose matrixMorGt hJA hValuePos_35 fderivInProof_27 using hJb b
  let castAddNatAdd : (Fin g → CharZeroDerivationRankGermData g M) → coordBlowupChartRing hM ρ b := fun I => ⟨matrixMorGt I, hJA I⟩
  have hunit : Ideal.span (Set.range castAddNatAdd) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    obtain ⟨φ, algebraMapCoordBlowupChartRing, coordBlowupChartRingIsAlgebraic, measurableInProof_43⟩ := algebraMapEqZero_43 hAn existsMemOfMeasureNeZeroOfAe hτ hρ hM b m'
    obtain ⟨z₀, hz₀, expInProof_152⟩ := hEqc_3 M hM d₂ τ hτ L i y hy F ρ hρ b φ algebraMapCoordBlowupChartRing coordBlowupChartRingIsAlgebraic
    obtain ⟨I, hdetImpl⟩ := hEqc M hM d₁ τ hτ b z₀ hz₀
    obtain ⟨G, hCoeffMemSubring, mvPolynomialEval_42, hRingHomIdentity_13⟩ :=
      continuousOnEqEquiv hAn existsMemOfMeasureNeZeroOfAe hτ hρ hM φ coordBlowupChartRingIsAlgebraic hz₀ expInProof_152 (castAddNatAdd I)
    have hU : IsOpen {z | expInProof_2 M τ z b ≠ 0} :=
      isOpen_ne_fun (continuousOn_univ.1 (hAn g M τ hτ b).continuousOn) continuous_const
    have hae : (fun z => c * G z) =ᵐ[volume.restrict {z | expInProof_2 M τ z b ≠ 0}]
        fun z => (Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun z => expInProof_2 M τ z (I j) / expInProof_2 M τ z b) z
            (Pi.single k 1)).det := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hRingHomIdentity_13, fderivInProof_27 I] with z h₁ h₂
      rw [← h₁]
      exact h₂
    have rangeConst : ContinuousOn (fun z => c * G z) {z | expInProof_2 M τ z b ≠ 0} :=
      continuousOn_const.mul hCoeffMemSubring
    have heq : c * G z₀ = _ := Measure.eqOn_open_of_ae_eq hae hU rangeConst
      (continuousOnDistinct_5 hAn hτ b I) hz₀
    have hzeroImpl : φ (castAddNatAdd I) = 0 := measurableInProof_43 _ (hle (Ideal.subset_span ⟨I, rfl⟩))
    rw [mvPolynomialEval_42, hzeroImpl, mul_zero] at heq
    exact hdetImpl heq.symm
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hunit
  obtain ⟨a, ha⟩ := hunit
  let e := Fintype.equivFin (Fin g → CharZeroDerivationRankGermData g M)
  refine ⟨Fintype.card (Fin g → CharZeroDerivationRankGermData g M), fun k => (a (e.symm k) : _),
    fun k => matrixMorGt (e.symm k), fun k => e.symm k, fun k => ⟨(a (e.symm k)).2, hJA _, hValuePos_35 _⟩, ?_⟩
  have h1 := congrArg (fun x : coordBlowupChartRing hM ρ b => (x : intermediateFieldInProof_4 hM ρ)) ha
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
  rw [← h1]
  exact Equiv.sum_comp e.symm (fun I => (a I : intermediateFieldInProof_4 hM ρ) * matrixMorGt I)

end Arithmetic.AbelianHeights
