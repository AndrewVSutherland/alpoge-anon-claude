module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition3
import P.FaltingsHeightBounds.ThetaAffineCharts.EquivRefl
import P.FaltingsHeightBounds.ThetaAffineCharts.EvalNeEq
import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter InterSubsetInterComplInterTheory

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}

private theorem coneDifferentiable_2 (hτ : SiegelImpl τ) (hρ : RingHomKerCondition L i τ M F ρ) :
    UltrafilterTendstoTendstoCharZero i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.1 (lamLamBound g M τ hτ c).differentiableOn
  hQNotMem Q hQ :=
    evalNeEq lamLamBound arithmeticAbelianHeights_11 g M τ hτ L i Q hQ

private theorem analyticOnNhdUniv_2 (hτ : SiegelImpl τ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    AnalyticOnNhd ℂ (integralClosureLocalRing i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : integralClosureLocalRing i τ (C a : MvPolynomial (CharZeroDerivationRankGermData g M) L) = fun _ => i a :=
      funext fun z => mvPolynomialIdentity_225 a z
    rw [h]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have h : integralClosureLocalRing i τ (p + q) = fun z => integralClosureLocalRing i τ p z + integralClosureLocalRing i τ q z :=
      funext fun z => addIdentity_320 p q z
    rw [h]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p c hp =>
    have h : integralClosureLocalRing i τ (p * X c) = fun z => integralClosureLocalRing i τ p z * expInProof_2 M τ z c := by
      funext z
      rw [mulIdentity_496]
      simp [integralClosureLocalRing, mvPolynomialEval_3]
    rw [h]
    exact fun z hz => (hp z hz).mul (lamLamBound g M τ hτ c z hz)

private theorem polynomialEqZero_39 {hM : 0 < M} (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    (k : intermediateFieldInProof_4 hM ρ) (p : Polynomial L) (hp : Polynomial.aeval k p = 0) :
    ∀ᶠ z in filterInProof_15 g, Polynomial.eval (equivRefl_2 i τ k z) (p.map i) = 0 := by
  set n := p.natDegree + 1
  have htermImpl : ∀ᶠ z in filterInProof_15 g, ∀ j ∈ Finset.range n,
      equivRefl_2 i τ (p.coeff j • k ^ j) z = i (p.coeff j) * equivRefl_2 i τ k z ^ j := by
    refine (eventually_all_finset _).2 fun j _ => ?_
    filter_upwards [equivReflIdentity hS (algebraMap L (intermediateFieldInProof_4 hM ρ) (p.coeff j)) (k ^ j),
      equivReflIdentity_2 hS (p.coeff j), equivReflIdentity_5 hS k j] with z h1 h2 h3
    rw [Algebra.smul_def, h1, h2, h3]
  filter_upwards [htermImpl, equivReflIdentity_4 hS (Finset.range n) (fun j => p.coeff j • k ^ j),
    equivReflIdentity_2 hS (0 : L)] with z hz hsum hzeroImpl
  have hk : ∑ j ∈ Finset.range n, p.coeff j • k ^ j = algebraMap L (intermediateFieldInProof_4 hM ρ) 0 := by
    rw [map_zero, ← hp, Polynomial.aeval_eq_sum_range]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
  rw [hk, hzeroImpl, Finset.sum_congr rfl hz] at hsum
  rw [map_zero] at hsum
  simpa [Polynomial.coeff_map] using hsum.symm

theorem coneDifferentiableRingHom : ArithmeticAbelianHeightsCondition_172 := by
  intro g M hM hC τ hτ L _ _ i y hy hdefImpl hζ F _ _ ρ hρ k hk
  have hS : UltrafilterTendstoTendstoCharZero i τ ρ := coneDifferentiable_2 hτ hρ
  have hkerImpl : RingHom.ker ρ = idealMvPolynomial_7 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [show RingHom.ker ρ = idealMvPolynomial_3 L i τ M from hρ]
    simp [idealMvPolynomial_3, idealMvPolynomial_7]
  refine hC τ hτ L i y hy hζ hdefImpl F ρ hρ i τ (Equiv.refl _) (fun _ => 1) hτ (fun _ => norm_one)
    hkerImpl k ?_
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hKIdentity⟩ := evalDistinct_4 k
  have oneLeExpExp := polynomialEqZero_39 hS k p hpk
  have hdivImpl := equivReflDistinct hS hQ hKIdentity
  have hpi : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).2 hp0
  have hVolume := analyticOnNhdUniv_2 (i := i) hτ P
  have hMvPolynomialIdentity_59 := analyticOnNhdUniv_2 (i := i) hτ Q
  set S := (p.map i).roots.toFinset
  have hex : ∃ c ∈ S, ∀ z, integralClosureLocalRing i τ P z = c * integralClosureLocalRing i τ Q z := by
    by_contra hNeInProof
    push Not at hNeInProof
    have mvPolynomialInProof_1019 : ∀ c ∈ S,
        volume {z | integralClosureLocalRing i τ P z - c * integralClosureLocalRing i τ Q z = 0} = 0 := fun c hc =>
      arithmeticAbelianHeights_11 g _ (fun z hz => (hVolume z hz).sub (analyticAt_const.mul (hMvPolynomialIdentity_59 z hz)))
        (let ⟨z, hz⟩ := hNeInProof c hc; ⟨z, sub_ne_zero.2 hz⟩)
    set U := ⋃ c ∈ S, {z | integralClosureLocalRing i τ P z - c * integralClosureLocalRing i τ Q z = 0}
    have hallImpl : ∀ᵐ z, z ∈ U := by
      filter_upwards [measureMonoNull (oneLeExpExp.and hdivImpl)] with z hz
      obtain ⟨hz1Impl, hz2, hz3⟩ := hz
      refine Set.mem_biUnion (x := equivRefl_2 i τ k z) ?_ ?_
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpi).2 hz1Impl)
      · change integralClosureLocalRing i τ P z - equivRefl_4 i τ ρ (k : F) z * integralClosureLocalRing i τ Q z = 0
        rw [hz3, div_mul_cancel₀ _ hz2, sub_self]
    have hU : volume U = 0 := (measure_biUnion_null_iff S.countable_toSet).2 mvPolynomialInProof_1019
    rw [ae_iff] at hallImpl
    have h0 : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
      measure_mono_null (fun z _ => em (z ∈ U)) (measure_union_null hU hallImpl)
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, ?_⟩
  filter_upwards [measureMonoNull hdivImpl] with z hz
  obtain ⟨hz1Impl, hz2⟩ := hz
  change equivRefl_4 i τ ρ (k : F) z = c
  rw [hz2, hc z, mul_div_cancel_right₀ _ hz1Impl]

end Arithmetic.AbelianHeights
