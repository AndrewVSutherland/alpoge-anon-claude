import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.MatrixIdentity
import P.ShafarevichVarieties.DerivationsAtValuations.ContinuousAtPiContinuousAt
import P.ShafarevichVarieties.DerivationsAtValuations.LintegralIndicatorOfReal
import P.ShafarevichVarieties.PeriodMaps.BaseIsOpen
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties
open MultilinearMapInnerProductSpaceTheory MeasurableProdMkLeftAemeasurableTheory

theorem boundedDegree_27 : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → FderivMvPolynomialCondition → ArithmeticAbelianHeightsCondition_5 → MvPolynomialIsPreconnectedCondition → MvPolynomialEvalCondition_21 → BoundedDegreeImpl := by
  intro _ starIdentity_2 sl co hContinuousIdIdentity smImpl k E _ _ _ _ p m A₀ τ δ₀ δ₁ y hb hr hδ c
  obtain ⟨B₁, c₁, B1Impl, hs⟩ := starIdentity_2 k E p m A₀ τ δ₀ δ₁ y hb hr hδ
  obtain ⟨C, hC⟩ := smImpl p
  refine ⟨(c₁ + c) * (2 * p) + 2, ?_⟩
  rintro Δ A h δ σ J J' _ _ u u' θ ϑ ν G G' P B₀ hAevalGt hA aevalEqPolynomial S ⟨B', c', hsup⟩ ⟨M, hM⟩ prodEqZero
  refine ⟨(1 + p) * (|C| * M * (B₁ * (1 + |B₀| * 2 ^ c)) ^ (2 * p) * 2 ^ ((c₁ + c) * (2 * p) + 2)), fun φ => ?_⟩
  obtain ⟨R, eRImpl⟩ : ∃ R, R = 1 + ‖fun i => φ (Subalgebra.inclusion h (y i))‖ := ⟨_, rfl⟩
  have R1Impl : 1 ≤ R := eRImpl ▸ le_add_of_nonneg_right (norm_nonneg _)
  have SingleSubAddCancelCondition : ∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R := fun i => eRImpl ▸
    (norm_le_pi_norm (fun i => φ (Subalgebra.inclusion h (y i))) i).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Φ₀, s₀, e₀, n₀⟩ := hs (φ.comp (Subalgebra.inclusion h)) R R1Impl SingleSubAddCancelCondition
  obtain ⟨un, Φ, s₁, e₁⟩ := (sl k E p m A₀ τ δ₀ δ₁ y hb hr hδ _ Φ₀ s₀).2 Δ A h hAevalGt hA
  obtain ⟨tendstoGtAtTop, r1, r2⟩ := idealMembership (B₀ := B₀) c₁ c B1Impl R1Impl
  have d0 : aeval (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) Δ ≠ 0 := (un φ φ).1
  generalize (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) = w₀ at s₀ e₀ n₀ s₁ e₁ d0
  have hEvalEqAeval : ∀ w : Fin p → ℂ, eval w (map (algebraMap k ℂ) Δ) = aeval w Δ := fun w => eval_map _ w Δ
  obtain ⟨V, eVImpl⟩ : ∃ V, V = {w ∈ Metric.ball w₀ (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ |
    eval w (map (algebraMap k ℂ) Δ) ≠ 0} := ⟨_, rfl⟩
  have oLeToSubring : IsOpen V := eVImpl ▸ Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have sub : ∀ w ∈ V, w ∈ Metric.ball w₀ (B₁ * R ^ c₁)⁻¹ ∧ aeval w Δ ≠ 0 := fun w a => by
    rw [eVImpl] at a
    exact ⟨Metric.ball_subset_ball r1 a.1, hEvalEqAeval w ▸ a.2⟩
  have m₀ : w₀ ∈ V := eVImpl ▸ ⟨Metric.mem_ball_self tendstoGtAtTop, (hEvalEqAeval w₀).symm ▸ d0⟩
  have sV : IsOpenDifferentiableOnCondition (fun i => Subalgebra.inclusion h (τ i)) V Φ :=
    ⟨oLeToSubring, fun a => (s₁.2.1 a).mono sub, fun w a => s₁.2.2 w (sub w a)⟩
  have piTensorProductInProof : Φ w₀ = φ := (un _ _).2 ((e₁ w₀ (sub _ m₀).1 d0).trans e₀)
  have lo : ∀ w ∈ V, R / 2 ≤ 1 + ∑ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ^ 2 ∧
      ∀ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ≤ 2 * R := fun w a => eRImpl ▸ low fun i => by
    have t := n₀ w (sub w a).1 i
    rw [← e₁ w (sub w a).1 (sub w a).2] at t
    exact t
  obtain ⟨comapIffValuation, e'⟩ := fderivIdentity_2 (p := p) co S oLeToSubring sV.2.1
  have e : ∀ w ∈ V, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), valuationBound_10 ϑ (fun w => toAffinePoint (Φ w : A →+* ℂ) G')
      (fun w => P.toAffinePoint (Φ w : A →+* ℂ)) w v = powGt_2 ϑ δ G' P (Φ w) v := fun w a j v =>
    e' δ w j v v fun i x => aevalEqPolynomial V Φ sV w a x (v i)
  have h1 := hC (fun w => ‖powGt_2 ϑ δ G' P (Φ w) ![]‖ ^ 2) w₀ _ _
    (ν (toAffinePoint (Φ w₀ : A →+* ℂ) G') (P.toAffinePoint (Φ w₀ : A →+* ℂ)) * (B' * (2 * R) ^ c') ^ 2) _ tendstoGtAtTop r2 ((hEvalEqAeval w₀).symm ▸ d0) fun w a b => by
      have toSubmoduleInProof_3 : w ∈ V := eVImpl ▸ ⟨a, b⟩
      have n0 := norm_pos_iff.2 (MultilinearMapInnerProductSpaceTheory.evalIffFilter co S δ (Φ w))
      refine ⟨?_, by positivity, ?_, fun z => ?_⟩
      · obtain ⟨n, T, addBound_2, -, differentiableAtGtTop⟩ := S.iter.differentiableAtGtTop p _ _ _ _ comapIffValuation w toSubmoduleInProof_3
        obtain ⟨η, hJTranspose, eη⟩ := differentiableAtGtTop 0 ![]
        refine ((distBound_5 addBound_2 hJTranspose.continuousAt).pow 2).congr ?_
        filter_upwards [eη, oLeToSubring.mem_nhds toSubmoduleInProof_3] with w' a b
        exact congrArg (fun t => ‖t‖ ^ 2) (a.symm.trans (e w' b _ _))
      · rw [← e w toSubmoduleInProof_3, prodIdentity_3 (f := fun w => ν (toAffinePoint (Φ w : A →+* ℂ) G') (P.toAffinePoint (Φ w : A →+* ℂ))) (eVImpl ▸ hContinuousIdIdentity p w₀ _ _)
          (S.iter.const p _ _ _ _ comapIffValuation) m₀ toSubmoduleInProof_3]
        refine S.iter.sup p _ _ _ _ comapIffValuation w toSubmoduleInProof_3 _ fun x valuationBound β h0 t ht => ?_
        have o := (subringIffEval G' _ x).2 valuationBound
        have h0Impl : eval₂ (Φ w : A →+* ℂ) x (P.h β) ≠ 0 := eval_map (Φ w : A →+* ℂ) x (P.h β) ▸ h0
        simp only [ringHomIdentity_2] at ht
        have q := hsup (Φ w) (2 * R) (by linarith) (lo w toSubmoduleInProof_3).2 x o β h0Impl t fun i =>
          ⟨fun a => (tangentIff (((S.patch.pts ℂ _ x o).2 β h0Impl).1 i) _).1 ((ht i).1 a), (ht i).2⟩
        simpa only [GenData.toAffinePoint, eval_map] using q
      · have e3Impl : ∀ᶠ s : ℂ in 𝓝 0, w + s • z ∈ V :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • z) 0).eventually_mem (oLeToSubring.mem_nhds (by simpa using toSubmoduleInProof_3))
        refine MeasurableProdMkLeftAemeasurableTheory.submoduleEqTop (S.iter.first p _ _ _ _ comapIffValuation w toSubmoduleInProof_3 (e w toSubmoduleInProof_3 _ _ ▸ MultilinearMapInnerProductSpaceTheory.evalIffFilter co S δ (Φ w)) z)
          (e3Impl.mono fun s a => by rw [e _ a]) (neg_le_neg ?_)
        rw [e w toSubmoduleInProof_3, e w toSubmoduleInProof_3, div_le_iff₀ (by positivity), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (prodEqZero (Φ w) (2 * R) z (by linarith) (lo w toSubmoduleInProof_3).2) 2
  rw [← eVImpl, piTensorProductInProof] at h1
  refine ackBound (sq_nonneg _) (by positivity) R1Impl h1 ?_ ?_
  · obtain ⟨D, x, β, hD, hm⟩ := S.iter.mass p _ _ _ _ comapIffValuation ((S.ne φ).elim fun _ h => h.elim fun β _ => ⟨β⟩)
    refine le_trans ?_ (hM V Φ D x β sV fun i => ⟨(hD i).1, fun z a => ?_⟩)
    swap
    · obtain ⟨a1, a2, a3, a4Impl, ackBound_2⟩ := (hD i).2 z a
      exact ⟨a1, a2, eval_map (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ▸ a3, a4Impl.mono fun _ b => (subringIffEval G' _ _).2 b, ackBound_2⟩
    have t := sumIdentity_302 D (fun i z => ‖(P.toAffinePoint (Φ z.1 : A →+* ℂ)).natDegreeIdentity (RingHom.id ℂ) (β i) (x i z)
      fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2) (fun i => (hD i).1) fun i z a => by
        obtain ⟨a1, a2, a3, -⟩ := (hD i).2 z a
        have b := (((ProjectiveVarieties.Hodge.baseIsOpen σ J J' p _ _ _ _ comapIffValuation z.1 a1 (x i z) (β i)).2.2 a3).2
          fun a => fderiv ℂ (x i) z (0, Pi.single a 1)).continuousAt
        have b' : ContinuousAt (fun z => ((x i z, z.1), fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) z :=
          (a2.continuousAt.prodMk continuousAt_fst).prodMk (continuousAt_pi.2 fun a =>
            a2.fderiv.continuousAt.clm_apply continuousAt_const)
        exact ((ENNReal.continuous_pow 2).continuousAt.comp (ContinuousAt.comp (f := fun z => ((x i z, z.1),
          fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) b b').enorm).continuousWithinAt
    refine (mul_le_mul_left (((setLIntegral_mono' oLeToSubring.measurableSet fun w a => e w a _ _ ▸ hm w a).trans
      (setLIntegral_le_lintegral _ _)).trans_eq t) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hD i).1 fun z a => ?_
    rw [ringHomIdentity]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (lo _ ((hD i).2 z a).1).1 _)) _
  · have t : ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2 ≤ ∑ _i : Fin p, R ^ 2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      rw [← (Subtype.ext hl : y l = τ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (SingleSubAddCancelCondition l) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    nlinarith [one_le_pow₀ (n := 2) R1Impl]

end ProjectiveVarieties
