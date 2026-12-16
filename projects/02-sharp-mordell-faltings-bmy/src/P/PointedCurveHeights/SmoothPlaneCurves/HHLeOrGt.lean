import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.EqOfMulEqMul
import P.PointedCurveHeights.DiscFormComparison.TendstoGtCoeff
import P.PointedCurveHeights.SmoothPlaneCurves.LaurentSeriesIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.PowerSeriesEqAeval
import P.PointedCurveHeights.DiscFormComparison.PolynomialMvPolynomial
import P.PointedCurveHeights.SmoothPlaneCurves.NormLeMul

open MvPolynomial Matrix Filter Topology
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves

open StepProofs.IsHomogeneousIsSmoothFormCondition.SummableIntIffSummableNatAndNegSumTheory

private theorem aevalEqEval_42 {k : ℕ} (P : MvPolynomial (Fin k) ℂ) {W : Fin k → ℂ⸨X⸩}
    (hW : ∀ j, W j ∈ subalgebraInProof_44) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    aeval W P ∈ subalgebraInProof_44 ∧ derivationInProof_2 (aeval W P) s = eval (fun j => derivationInProof_2 (W j) s) P := by
  let W' : Fin k → subalgebraInProof_44 := fun j => ⟨W j, hW j⟩
  have h1 : aeval W P = subalgebraInProof_44.val (aeval W' P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨h1 ▸ (aeval W' P).2, ?_⟩
  rw [h1]
  have h2 := derivationIdentity_14 s hs hs1 (aeval W' P)
  have h3 : (fun i => polynomialMvPolynomial_19 s hs hs1 (W' i)) = fun j => derivationInProof_2 (W j) s :=
    funext fun j => derivationIdentity_14 s hs hs1 (W' j)
  rw [Subalgebra.coe_val, ← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h3, aeval_def,
    Algebra.algebraMap_self]
  rfl

private theorem derivationNeZero_3 {f : ℂ⸨X⸩} (hf : f ∈ subalgebraInProof_44) (rEqZero : f ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), derivationInProof_2 f s ≠ 0 := by
  have ht := StepProofs.IsHomogeneousIsSmoothFormCondition.DerivZpowDifferentiableAtZpowTheory.tendstoGtCoeff_2 hf f.order
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have hNeInProof : f.coeff f.order ≠ 0 := fun h => rEqZero (HahnSeries.coeff_order_eq_zero.mp h)
  filter_upwards [ht.eventually_ne hNeInProof] with s hs h0
  exact hs (by simp only [derivationInProof_2] at h0; rw [h0, zero_mul])

private theorem sNeNorm {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ p s := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
    simpa using hs
  obtain ⟨s, hs1, hs2Impl, hEquivIdentity⟩ := (h1.and (h.and self_mem_nhdsWithin)).exists
  exact ⟨s, hEquivIdentity, hs1, hs2Impl⟩

private theorem derivationIdentity_12 {a b : ℂ⸨X⸩} (ha : a ∈ subalgebraInProof_44) (hb : b ∈ subalgebraInProof_44) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : derivationInProof_2 (a * b) s = derivationInProof_2 a s * derivationInProof_2 b s := by
  have := map_mul (polynomialMvPolynomial_19 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [derivationIdentity_14, derivationIdentity_14, derivationIdentity_14] at this

private theorem derivationIdentity_45 {a b : ℂ⸨X⸩} (ha : a ∈ subalgebraInProof_44) (hb : b ∈ subalgebraInProof_44) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : derivationInProof_2 (a - b) s = derivationInProof_2 a s - derivationInProof_2 b s := by
  have := map_sub (polynomialMvPolynomial_19 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [derivationIdentity_14, derivationIdentity_14, derivationIdentity_14] at this

private theorem derivationIdentity_35 {a : ℂ⸨X⸩} (ha : a ∈ subalgebraInProof_44) (k : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : derivationInProof_2 (a ^ k) s = derivationInProof_2 a s ^ k := by
  have := map_pow (polynomialMvPolynomial_19 s hs hs1) ⟨a, ha⟩ k
  rwa [derivationIdentity_14, derivationIdentity_14] at this

private theorem derivationIdentity_123 {u v : Fin 3 → ℂ⸨X⸩} (hu : ∀ j, u j ∈ subalgebraInProof_44)
    (hvImpl : ∀ j, v j ∈ subalgebraInProof_44) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (∀ j, (u ⨯₃ v) j ∈ subalgebraInProof_44) ∧
      (fun j => derivationInProof_2 ((u ⨯₃ v) j) s) = (fun j => derivationInProof_2 (u j) s) ⨯₃ (fun j => derivationInProof_2 (v j) s) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [cross_apply] <;>
      exact sub_mem (mul_mem (hu _) (hvImpl _)) (mul_mem (hu _) (hvImpl _))
  · ext j
    fin_cases j <;> simp only [cross_apply] <;>
      simp [derivationIdentity_45 (mul_mem (hu _) (hvImpl _)) (mul_mem (hu _) (hvImpl _)) hs hs1,
        derivationIdentity_12 (hu _) (hvImpl _) hs hs1]

private theorem mvPolynomialIdentity_119 {k : ℕ} (v : Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) : aeval v p = eval v p := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

private theorem derivationEqZero_10 (s : ℂ) : derivationInProof_2 0 s = 0 := by simp [derivationInProof_2]

theorem hHLeOrGt : ArithmeticCondition_481 := by
  intro _ hUopenInProof δ a n G H H' x X ρ c y z m hδ hG hMvPolynomialEqZero hx hbrImpl hy hz hyw hzw hc hcXImpl hH hHImpl hValuePos_6 hHInProof_3 evalPderiv_4
  obtain ⟨hMvPolynomialEqDegree, hClosedBallMembership, hPowerSeries_16, hHahnSeries_36, hPowIdentity_9⟩ := hbrImpl
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ := by positivity
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 3 := ⟨δ - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at evalPderiv_4 ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxi : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have hCoeffIdentity_68 : ∀ j, ∀ n < 0, (X j).coeff n = 0 := fun j n hn => (hClosedBallMembership j).2 n hn
  have hyc : y ∈ subalgebraInProof_44 := summableIntIffSummableNatAndNeg y hyw
  have hzcImpl : z ∈ subalgebraInProof_44 := summableIntIffSummableNatAndNeg z hzw
  set W : Fin 3 → ℂ⸨X⸩ := c • X with hWdef
  have hWcImpl : ∀ j, W j ∈ subalgebraInProof_44 := fun j =>
    Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption) (hcXImpl j)
  have hWEqPolynomial : ∀ j, LaurentSeries.derivative ℂ (W j) ∈ subalgebraInProof_44 := fun j => by
    have := hWcImpl j
    rw [subalgebraIff_8] at this ⊢
    exact fun s hs hs1 => StepProofs.IsHomogeneousIsSmoothFormCondition.DerivZpowDifferentiableAtZpowTheory.summableGtLaurentSeries this hs hs1
  have evalInProof_32 : aeval W G = 0 := by
    rw [hWdef, StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.aevalEqAlgebraMap_2 hG, hMvPolynomialEqDegree, mul_zero]
  have argumentInProof_12 : y * aeval W H' = z * aeval W H := by
    rw [hWdef, StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.aevalEqAlgebraMap_2 hH,
      StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.aevalEqAlgebraMap_2 hHImpl]
    linear_combination c ^ n * hHInProof_3
  have hAevalDistinct_42 : aeval W H' ≠ 0 := by
    rw [hWdef, StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.aevalEqAlgebraMap_2 hHImpl]
    exact mul_ne_zero (pow_ne_zero _ hc) hValuePos_6
  have hLaurentSeriesIdentity_3 : (fun j => LaurentSeries.derivative ℂ (W j)) =
      LaurentSeries.derivative ℂ c • X + c • fun j => LaurentSeries.derivative ℂ (X j) := by
    funext j
    simp only [hWdef, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact StepProofs.IsHomogeneousIsSmoothFormCondition.CoeffMulLeftCoeffMulRightTheory.laurentSeriesIdentity c (X j)
  have hPowIdentity_708 : evalLeUniv G W = c ^ (e + 2) • evalLeUniv G X := by
    funext j
    simp only [evalLeUniv, hWdef, Pi.smul_apply, smul_eq_mul]
    rw [StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.aevalEqAlgebraMap_2 (hG.pderiv (i := j))]
    rfl
  have hLaurentSeriesEqPow : W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j)) = (c ^ 2 * ρ) • evalLeUniv G X := by
    rw [hLaurentSeriesIdentity_3, hWdef]
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, hPowIdentity_9, smul_zero, zero_add,
      smul_smul]
    ring_nf
  set σ : ℂ⸨X⸩ := ρ * X i ^ e with hRoots_5
  set P : Fin 3 → ℂ⸨X⸩ := fun j =>
    (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e with hPdef
  have hPQ : ∀ j, P j = σ * evalLeUniv G W j := by
    intro j
    show (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e = σ * evalLeUniv G W j
    rw [hLaurentSeriesEqPow, hPowIdentity_708]
    simp only [hWdef, Pi.smul_apply, smul_eq_mul, hRoots_5]
    ring
  have hσ : σ = aeval ![ρ, X i] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) ℂ) := by
    simp [hRoots_5]
  have hCoeffIdentity_82 : ∀ k : Fin 2, ∀ n < 0, (![ρ, X i] k).coeff n = 0 := by
    intro k n hn
    fin_cases k
    · exact hPowerSeries_16 n hn
    · exact hCoeffIdentity_68 i n hn
  have hCoeffIdentity_93 : ∀ n < 0, σ.coeff n = 0 := fun n hn => by
    rw [hσ]; exact StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.aevalEqZero_67 _ _ hCoeffIdentity_82 hn
  have algebraMapInProof_146 : σ.coeff 0 = ρ.coeff 0 * x i ^ e := by
    rw [hσ, StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.powerSeriesEqAeval_2 _ _ hCoeffIdentity_82]
    simp [(hClosedBallMembership i).1]
  have hValuationNeInvNeZero : x i ≠ 0 := by
    intro h0
    apply hx
    have : ‖x‖ = 0 := by rw [← hxi, h0, norm_zero]
    exact norm_eq_zero.mp this
  have hCoeffDistinct_6 : σ.coeff 0 ≠ 0 := by
    rw [algebraMapInProof_146]; exact mul_ne_zero hHahnSeries_36.ne_zero (pow_ne_zero _ hValuationNeInvNeZero)
  have hHahnSeriesDistinct : σ ≠ 0 := fun h => hCoeffDistinct_6 (by rw [h, HahnSeries.coeff_zero])
  have hOrderIdentity_4 : σ.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hCoeffDistinct_6) (le_of_not_gt fun h => ?_)
    exact hHahnSeriesDistinct (HahnSeries.coeff_order_eq_zero.mp (hCoeffIdentity_93 _ h))
  have hfx : (fun j => (X j).coeff 0) = x := funext fun j => (hClosedBallMembership j).1
  have hSubalgebraEqLeTrans : eval x G = 0 := by
    have := StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.powerSeriesEqAeval_2 G X hCoeffIdentity_68
    rw [hMvPolynomialEqDegree, HahnSeries.coeff_zero, hfx] at this
    exact this.symm
  obtain ⟨j, hj⟩ : ∃ j, eval x (pderiv j G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (hMvPolynomialEqZero ℂ (RingHom.id ℂ) x hSubalgebraEqLeTrans hcon)
  have hCoeffNePolynomial : (evalLeUniv G X j).coeff 0 ≠ 0 := by
    have := StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.powerSeriesEqAeval_2 (pderiv j G) X hCoeffIdentity_68
    rw [hfx] at this
    simp only [evalLeUniv]
    rw [this]
    exact hj
  have hQne : evalLeUniv G W j ≠ 0 := by
    rw [hPowIdentity_708, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) fun h => hCoeffNePolynomial (by rw [h, HahnSeries.coeff_zero])
  have realInProof_53 : (evalLeUniv G W j).coeff (evalLeUniv G W j).order ≠ 0 := fun h =>
    hQne (HahnSeries.coeff_order_eq_zero.mp h)
  have hPNeBot : P j ≠ 0 := by rw [hPQ]; exact mul_ne_zero hHahnSeriesDistinct hQne
  have hPord : (P j).order = (evalLeUniv G W j).order := by
    rw [hPQ, HahnSeries.order_mul hHahnSeriesDistinct hQne, hOrderIdentity_4, zero_add]
  have coneInProof_46 : (P j).coeff (evalLeUniv G W j).order = σ.coeff 0 * (evalLeUniv G W j).coeff (evalLeUniv G W j).order := by
    have := HahnSeries.coeff_mul_order_add_order σ (evalLeUniv G W j)
    rw [hOrderIdentity_4, zero_add, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hOrderIdentity_4, ← hPQ] at this
    exact this
  have hExpBound_9 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hNormIdentity_34 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hDerivationIdentityIdentity := (derivationIdentity_123 hWcImpl hWEqPolynomial hExpBound_9 hNormIdentity_34).1
  have isMaximalInProof_12 : ∀ k, evalLeUniv G W k ∈ subalgebraInProof_44 := fun k => (aevalEqEval_42 (pderiv k G) hWcImpl hExpBound_9 hNormIdentity_34).1
  have hSubringGtMvPolynomial : ∀ k, P k ∈ subalgebraInProof_44 := fun k => mul_mem (hDerivationIdentityIdentity k) (pow_mem (hWcImpl i) e)
  set Wf : ℂ → Fin 3 → ℂ := fun s k => derivationInProof_2 (W k) s with derivationInProof_143
  have hHasDerivAtGtDerivation : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, HasDerivAt (fun t => derivationInProof_2 (W k) t)
      (derivationInProof_2 (LaurentSeries.derivative ℂ (W k)) s) s :=
    fun s hs hs1 k => StepProofs.IsHomogeneousIsSmoothFormCondition.DerivZpowDifferentiableAtZpowTheory.hasDerivAtGtCoeff (hWcImpl k) hs hs1
  have hderiv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      deriv Wf s = fun k => derivationInProof_2 (LaurentSeries.derivative ℂ (W k)) s := by
    intro s hs hs1
    rw [deriv_pi fun k => (hHasDerivAtGtDerivation s hs hs1 k).differentiableAt]
    funext k; exact (hHasDerivAtGtDerivation s hs hs1 k).deriv
  have hDifferentiableOnIdentity_11 : DifferentiableOn ℂ Wf {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (differentiableAt_pi.2 fun k => (hHasDerivAtGtDerivation s hs.1 hs.2 k).differentiableAt).differentiableWithinAt
  have hDerivationIdentity_19 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, evalLeUniv G (Wf s) k = derivationInProof_2 (evalLeUniv G W k) s := by
    intro s hs hs1 k
    show aeval (Wf s) (pderiv k G) = derivationInProof_2 (aeval W (pderiv k G)) s
    rw [(aevalEqEval_42 (pderiv k G) hWcImpl hs hs1).2]
    exact mvPolynomialIdentity_119 _ _
  have hPf : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k,
      (Wf s ⨯₃ deriv Wf s) k * Wf s i ^ e = derivationInProof_2 (P k) s := by
    intro s hs hs1 k
    rw [hderiv s hs hs1, ← (derivationIdentity_123 hWcImpl hWEqPolynomial hs hs1).2]
    simp only [hPdef]
    rw [derivationIdentity_12 (hDerivationIdentityIdentity k) (pow_mem (hWcImpl i) e) hs hs1, derivationIdentity_35 (hWcImpl i) e hs hs1]
  have hEvalIdentity_70 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → eval (Wf s) G = 0 := by
    intro s hs hs1
    rw [← (aevalEqEval_42 G hWcImpl hs hs1).2, evalInProof_32, derivationEqZero_10]
  have hprop : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k l,
      (Wf s ⨯₃ deriv Wf s) k * Wf s i ^ (e + 3 - 3) * evalLeUniv G (Wf s) l =
        (Wf s ⨯₃ deriv Wf s) l * Wf s i ^ (e + 3 - 3) * evalLeUniv G (Wf s) k := by
    intro s hs hs1 k l
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hPf s hs hs1, hDerivationIdentity_19 s hs hs1, hDerivationIdentity_19 s hs hs1,
      ← derivationIdentity_12 (hSubringGtMvPolynomial k) (isMaximalInProof_12 l) hs hs1, ← derivationIdentity_12 (hSubringGtMvPolynomial l) (isMaximalInProof_12 k) hs hs1, hPQ, hPQ, mul_right_comm]
  have hlim : Tendsto (fun s => (Wf s ⨯₃ deriv Wf s) j * Wf s i ^ (e + 3 - 3) / evalLeUniv G (Wf s) j)
      (𝓝[≠] 0) (𝓝 (σ.coeff 0)) := by
    have ht1Impl := StepProofs.IsHomogeneousIsSmoothFormCondition.DerivZpowDifferentiableAtZpowTheory.tendstoGtCoeff_2 (hSubringGtMvPolynomial j) (evalLeUniv G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hPord ▸ hn))
    have ht2Impl := StepProofs.IsHomogeneousIsSmoothFormCondition.DerivZpowDifferentiableAtZpowTheory.tendstoGtCoeff_2 (isMaximalInProof_12 j) (evalLeUniv G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
    have ht := ht1Impl.div ht2Impl realInProof_53
    rw [coneInProof_46, mul_div_cancel_right₀ _ realInProof_53] at ht
    refine ht.congr' ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
      simpa using hs
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hDerivationIdentity_19 s hs hs1]
    exact mul_div_mul_right _ _ (zpow_ne_zero _ hs)
  have hAevalIdentity_119 : aeval W H' ∈ subalgebraInProof_44 := (aevalEqEval_42 H' hWcImpl hExpBound_9 hNormIdentity_34).1
  have hCoeffEqZero : aeval W H ∈ subalgebraInProof_44 := (aevalEqEval_42 H hWcImpl hExpBound_9 hNormIdentity_34).1
  have hDifferentiableOnEqBy_3 : DifferentiableOn ℂ (derivationInProof_2 (aeval W H')) {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (StepProofs.IsHomogeneousIsSmoothFormCondition.DerivZpowDifferentiableAtZpowTheory.hasDerivAtGtCoeff hAevalIdentity_119 hs.1 hs.2).differentiableAt.differentiableWithinAt
  have listHeightLog := sNeNorm (derivationNeZero_3 hAevalIdentity_119 hAevalDistinct_42)
  have hHahnSeries_23 : W i ≠ 0 := by
    simp only [hWdef, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc fun h => hValuationNeInvNeZero ?_
    rw [← (hClosedBallMembership i).1, h, HahnSeries.coeff_zero]
  have hWne : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ Wf s ≠ 0 := by
    obtain ⟨s, hs, hs1, hsWImpl⟩ := sNeNorm (derivationNeZero_3 (hWcImpl i) hHahnSeries_23)
    exact ⟨s, hs, hs1, fun h => hsWImpl (congrFun h i)⟩
  have hNormStrictBound_3 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      derivationInProof_2 y s * eval (Wf s) H' = derivationInProof_2 z s * eval (Wf s) H := by
    intro s hs hs1
    rw [← (aevalEqEval_42 H' hWcImpl hs hs1).2, ← (aevalEqEval_42 H hWcImpl hs hs1).2,
      ← derivationIdentity_12 hyc hAevalIdentity_119 hs hs1, ← derivationIdentity_12 hzcImpl hCoeffEqZero hs hs1, argumentInProof_12]
  have hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 →
      derivationInProof_2 (aeval W H') s ≠ 0 → derivationInProof_2 (aeval W H') t ≠ 0 →
      Wf s ≠ 0 → Wf t ≠ 0 → Wf s ⨯₃ Wf t = 0 → s = t := by
    intro s t hs hPowEqLeSqrtOfSqLe ht hLogIdentity_12 hhs hFinrankIdentity hWs _ hst
    have hs1 : ‖s‖ < 1 := by linarith
    have ht1Impl : ‖t‖ < 1 := by linarith
    obtain ⟨τ, hτ⟩ := StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.vIdentity_33 hWs hst
    rw [(aevalEqEval_42 H' hWcImpl hs hs1).2] at hhs
    rw [(aevalEqEval_42 H' hWcImpl ht ht1Impl).2] at hFinrankIdentity
    have e1 := hNormStrictBound_3 s hs hs1
    have e2 := hNormStrictBound_3 t ht ht1Impl
    have hscImpl : ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous n →
        eval (Wf t) Q = τ ^ n * eval (Wf s) Q := by
      intro Q hQ
      rw [hτ, ← mvPolynomialIdentity_119, ← mvPolynomialIdentity_119,
        StepProofs.IsHomogeneousIsSmoothFormCondition.HomogeneousImpl.aevalEqAlgebraMap_2 hQ]
    rw [hscImpl H' hHImpl, hscImpl H hH] at e2
    rw [hscImpl H' hHImpl] at hFinrankIdentity
    have hPowNeLeftNeZeroOfMul : τ ^ n ≠ 0 := left_ne_zero_of_mul hFinrankIdentity
    have e3Impl : derivationInProof_2 y t * eval (Wf s) H' = derivationInProof_2 z t * eval (Wf s) H := by
      apply mul_left_cancel₀ hPowNeLeftNeZeroOfMul
      linear_combination e2
    refine StepProofs.IsHomogeneousIsSmoothFormCondition.TsumEqZeroAddTsumSubTheory.eq_of_mul_eq_mul hy.1 hy.2 hz.1 hz.2 hyw hzw
      hs hPowEqLeSqrtOfSqLe ht hLogIdentity_12 ?_
    apply mul_right_cancel₀ hhs
    change derivationInProof_2 y s * derivationInProof_2 z t * _ = derivationInProof_2 y t * derivationInProof_2 z s * _
    linear_combination derivationInProof_2 z t * e1 - derivationInProof_2 z s * e3Impl
  have hb := StepProofs.IsHomogeneousIsSmoothFormCondition.IsConnectedIooIsConnectedUnivTheory.normLeMul_5 (e + 3) hδ G hG hMvPolynomialEqZero m hm evalPderiv_4 Wf hDifferentiableOnIdentity_11
    hEvalIdentity_70 hWne i (σ.coeff 0) hprop j hlim (derivationInProof_2 (aeval W H')) hDifferentiableOnEqBy_3 listHeightLog hinj hUopenInProof
  rw [algebraMapInProof_146, norm_mul, norm_pow, hxi] at hb
  have hpi := Real.pi_gt_three
  have hq0Impl : 0 ≤ ‖x‖ ^ e * ‖ρ.coeff 0‖ * m := by positivity
  have hq2Impl : (‖x‖ ^ e * ‖ρ.coeff 0‖ * m) ^ 2 ≤ 40000 * ((e + 3 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 ≤
        Real.pi * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 := by
      gcongr
    nlinarith
  have hd : (3 : ℝ) ≤ ((e + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  nlinarith

end Arithmetic.MilnorWood.PlaneCurves
