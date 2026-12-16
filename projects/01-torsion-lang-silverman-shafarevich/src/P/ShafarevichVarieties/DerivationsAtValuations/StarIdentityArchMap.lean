import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.IdealNormEqProdEmbeddings
import P.ShafarevichVarieties.AlternantForms.DistBound

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties

theorem condInrEvalIff.evalIff {σ : DepTauCardDepData} {k A J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p j : ℕ} (ϑ : AddSubmonoidMultilinearMapCarrier σ J')
    (δ : Fin p → Derivation k A A) (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P : GenData σ A) (φ : A →ₐ[k] ℂ) (v : Fin j → Fin p → ℂ) (c : ℂ) :
    ‖powGt_2 ϑ δ G' P φ fun i => c • v i‖ = ‖c‖ ^ j * ‖powGt_2 ϑ δ G' P φ v‖ := by
  have e : ∀ w, differentiableOnGtFderiv δ G' φ (c • w) = c • differentiableOnGtFderiv δ G' φ w := fun w => by
    simp only [differentiableOnGtFderiv, Finset.smul_sum, Pi.smul_apply, smul_assoc]
  simp only [powGt_2, e]
  rw [MultilinearMap.map_smul_univ _ fun _ => c, Finset.prod_const, Finset.card_fin, norm_smul, norm_pow]

theorem starIdentityArchMap : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → FderivMvPolynomialCondition → ArithmeticAbelianHeightsCondition_5 → ProjectiveVarietiesCondition_20 := by
  intro o starIdentity_2 sl co s N n d u u' e
  obtain ⟨B₂, e₂, b0Impl, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (o.valueEqZero_11 s N d).1
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν F G' P g st mu evalEqZero_3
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
  obtain ⟨c1, c2⟩ := co p k A (CardZModCondition s N d) J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ evalEqZero_3
  have f3Impl := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have condInr : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), valuationBound_10 ϑ (fun w => toAffinePoint (Φ w : A →+* ℂ) G') (fun w => P.toAffinePoint (Φ w : A →+* ℂ)) w v =
      powGt_2 ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => f3Impl p δ (v i) w (v i) fun x => aevalEqPolynomial x _)
  have mu' := ((o.aevalInProof s N A F).2.2.2.1 d mu).1 g.val
  have cn := fun y => LieSubmoduleCondition.distBound_5 (Φ y : A →+* ℂ) g (((o.valueEqZero_11 s N d).2 A F mu).2.1 g)
  generalize aevalInProof g.val F = F' at *
  have modelInProof_3 := (o.aevalInProof s N A F').2.2.2.2.2.1 ℂ (Φ w : A →+* ℂ)
  have eg : toAffinePoint (Φ w : A →+* ℂ) (valueEqZero_11 d F') = valueEqZero_11 d (map (Φ w : A →+* ℂ) F') :=
    _root_.funext fun j => MvPolynomial.ext _ _ fun α => by simp [toAffinePoint, coeff_map, hε]
  have cf : ∀ (v : Fin p → ℂ) j α, (differentiableOnGtFderiv δ (valueEqZero_11 d F') (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i (F'.coeff (ε j α))) :=
    fun v j α => by simp [differentiableOnGtFderiv, toAffinePoint, coeff_sum, coeff_map, hε, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have hNormEqNormOfNonneg : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 ackBound_4).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun y => g.val.map (Φ y : A →+* ℂ)) f1
    (fun i j => sh.2.1 (g.val i j)) (fun y _ => ⟨LieSubmoduleCondition.vandermondeGtDet _ g, cn y⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (mvPolynomialElimInr_2 F' (e.φ t))‖ / (B₂ * R ^ e₂)) R1Impl (by positivity) (fun b α => ⟨by
      rw [toAffinePoint, coeff_map, hε]
      exact (hc _).1, fun i => by
      refine (congrArg (fun G : CardZModCondition s N d → addSubmonoidInProof N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => aevalEqPolynomial x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, hNormEqNormOfNonneg]
      exact (inv_mul_le_one₀ ackBound_4).2 ((hc _).2 i)⟩) fun x hx x1 => by
      simp only [eg] at hx ⊢
      obtain ⟨ι, κ, h⟩ := ha t _ R (modelInProof_3.2.2.2.2 d mu') R1Impl (fun α => by rw [coeff_map]; exact (hc α).1) x hx x1
      rw [modelInProof_3.2.2.2.1] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [condInr, condInr, condInrEvalIff.evalIff, hNormEqNormOfNonneg] at h
  refine (NormEqProdEmbeddingsPowLeOneIffOfTheory.integralIdentityIdentity_2 p0 ackBound_4 h).trans (le_of_eq ?_)
  congr 2
  ring

end ProjectiveVarieties
