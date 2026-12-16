import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.DerivationsAtValuations.StarIdentityArchMap

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties.B

theorem C2Impl.fderivEqAdd {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → AddSubmonoidSubmoduleCarrier N A) (φ) :
    mvPolynomialInProof_133 (toAffinePoint f G) φ = f (mvPolynomialInProof_133 G φ) :=
  RingHom.congr_fun (f := mvPolynomialInProof_133 (toAffinePoint f G)) (g := f.comp (mvPolynomialInProof_133 G)) (ringHom_ext (fun r => by simp) fun u => by
    simp [mvPolynomialInProof_133, toAffinePoint, coeff_map]) φ

theorem starIdentityLogMap : RingsProductRootAdaptData → ProjectiveVarietiesCondition_22 := by
  intro o N n d u u' J _ e
  have starIdentity_2 := o.hMap_50
  have sl := o.hMap_31
  have co := o.logInProof_28
  obtain ⟨B₂, e₂, b0Impl, ha⟩ := e.arch
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν G G' P st
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, B1Impl, hs⟩ := starIdentity_2 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ R1Impl ackBound_4 hc => ?_⟩
  have intermediateFieldFrame : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ intermediateFieldFrame fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear intermediateFieldFrame
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have aevalEqPolynomial := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A J J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ st.base
  have f3Impl := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have condInr : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), valuationBound_10 ϑ (fun w => toAffinePoint (Φ w : A →+* ℂ) G') (fun w => P.toAffinePoint (Φ w : A →+* ℂ)) w v =
      powGt_2 ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => f3Impl p δ (v i) w (v i) fun x => aevalEqPolynomial x _)
  have cf : ∀ (v : Fin p → ℂ) j α, (differentiableOnGtFderiv δ G (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i ((G j).coeff α)) :=
    fun v j α => by simp [differentiableOnGtFderiv, toAffinePoint, coeff_sum, coeff_map, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have hNormEqNormOfNonneg : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 ackBound_4).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun _ => 1) f1 (fun i j => analyticOnNhd_const)
    (fun y _ => ⟨by simp, fun x => by rw [Matrix.one_mulVec]⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (mvPolynomialInProof_133 G (e.φ t))‖ / (B₂ * R ^ e₂)) R1Impl (by positivity) (fun b α => ⟨by
      rw [toAffinePoint, coeff_map]
      exact (hc _ _).1, fun i => by
      refine (congrArg (fun G : J → addSubmonoidInProof N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => aevalEqPolynomial x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, hNormEqNormOfNonneg]
      exact (inv_mul_le_one₀ ackBound_4).2 ((hc _ _).2 i)⟩) fun x hx x1 => by
      obtain ⟨ι, κ, h⟩ := ha t (toAffinePoint (Φ w : A →+* ℂ) G) R (fun j => (st.base.1 j).map _) R1Impl
        (fun j α => by rw [toAffinePoint, coeff_map]; exact (hc j α).1) x hx x1
      rw [C2Impl.fderivEqAdd] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [condInr, condInr, condInrEvalIff.evalIff, hNormEqNormOfNonneg] at h
  refine (NormEqProdEmbeddingsPowLeOneIffOfTheory.integralIdentityIdentity_2 p0 ackBound_4 h).trans (le_of_eq ?_)
  congr 2
  ring

end ProjectiveVarieties.B
