import P.MilnorWoodMethod.LaurentPlaneModels.MvPolynomialPosIndexPosIndexPosData
import P.MilnorWoodMethod.LaurentPlaneModels.ContinuousOnGtUniv

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : ComputableIrreducibleCondition k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


theorem existsMvPolynomial_7 (hL : ModelCondition) (hF : SubalgebraCoeffConditionCondition) (hG : IsAlgClosedAlgebraMapCondition) {γ : ℕ} (hB : OrderEncardCondition B γ) (hk : 0 < k)
    (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) (he : existsMvPolynomialAeval_2 u.1 φ f = 0) (hN : IsIntegrallyClosed B)
    (hb : BijectiveOfRealCondition φ b) : ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), CoeffDegreeCondition φ f b u Δ x := by
  obtain ⟨Δ, x, hs, hdegImpl, hx, -, hreg⟩ := hG B γ k d φ f u hB hk hφ hf he hN
  have H := arithmeticInProof_168 hF hB hk hφ hf he hb hx
  refine ⟨Δ, x, H, hs, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, hreg⟩
  · have hn := (hL.fderivIdentity_2 1 _ _ hs).2.1 ξ h
    rw [memInterIffMemOfPredEqEq, hdegImpl] at hn
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hn.trans_gt hk).ne'
    exact hz.1 ▸ hz.2.1
  · obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero ((H.ptsEqCard h).trans_gt hk).ne'
    obtain ⟨z, hz, -⟩ := (H.bijOnPts h).surjOn hw
    have hz' : z ∈ (zModGtAdd u Δ).detLogIff ξ := memInterIffMemOfPredEqEq u Δ ξ ▸ hz
    exact hz'.2 ▸ hs.2.1 z hz'.1

theorem CoeffDegreeCondition.asIdealEqP (H : CoeffDegreeCondition φ f b u Δ x) (hL : ModelCondition) : (zModGtAdd u Δ).asIdealEqP = k := by
  obtain ⟨T, hT⟩ := H.cofinite.exists
  rw [← (hL.fderivIdentity_2 1 _ _ H.cardBound).2.1 (fun _ => T) ((H.supportMatrix _).2 hT), memInterIffMemOfPredEqEq, (H.bijOnPts hT).ncard_eq,
    H.ptsEqCard hT]

private theorem CoeffDegreeCondition.mvPolynomialEqCard_2 (H : CoeffDegreeCondition φ f b u Δ x) (hE : TopologicalSpaceContinuousOn) {l : ℕ}
    {β' : Fin l → Option ℂ} {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (zModGtAdd u Δ).MvPolynomialEvalCondition_7 β' e σ r) (β : ℂ) :
    u.CardConnectedComponentsCondition β (if MvPolynomial.eval (fun _ => β) Δ = 0 then Finset.card {i | β' i = some β} else k) := by
  refine hE k d u _ (zModGtAdd u Δ) Prod.snd l β' e σ r H.pos H.cardBound h continuousOn_snd
    (H.cofinite.mono fun T hT => ?_) β
  rw [memInterIffMemOfPredEqEq]
  exact ((H.bijOn T hT).comp (H.bijOnPts hT)).congr fun z hz => (H.point z ⟨mem_univ _, hz.2⟩).2

private theorem memBallIffNormNormInvEq {X ι : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {β' : ι → Option ℂ} {e : ι → ℕ}
    {σ : ι → ℂ → X} {r : ℝ} (h : C.MvPolynomialEvalCondition_7 β' e σ r) {β : ℂ} (hβ : MvPolynomial.eval (fun _ => β) C.Δ = 0) {i : ι}
    {s : ℂ} (hs : s ∈ arithmeticInProof_5 (e i) r) (hz : C.p (σ i s) 0 ∈ ball β r) : β' i = some β := by
  obtain ⟨-, hb, -, hp⟩ := h.2.2.1 i
  rw [(hp s hs).2, mem_ball_iff_norm] at hz
  obtain ⟨h₁, h₂⟩ := h.2.1 β hβ
  cases hi : β' i with
  | none =>
    rw [hi] at hz
    have h₃ : r⁻¹ < ‖(s ^ e i)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact inv_strictAnti₀ (pow_pos (norm_pos_iff.2 hs.1) _) hs.2
    simp only [elimInProof_11, Option.elim] at hz
    linarith [norm_le_norm_add_norm_sub' (s ^ e i)⁻¹ β]
  | some c =>
    rw [hi] at hz
    by_contra hNeInProof
    have h₃ := h₂ c (hb c hi) fun h => hNeInProof (congrArg some h)
    have h₄ := norm_sub_le (c + s ^ e i - β) (s ^ e i)
    rw [add_sub_right_comm, add_sub_cancel_right, ← add_sub_right_comm, norm_pow] at h₄
    simp only [elimInProof_11, Option.elim] at hz
    linarith [hs.2]

theorem CoeffDegreeCondition.topIdentityCardBound (H : CoeffDegreeCondition φ f b u Δ x) (hL : ModelCondition) (hE : TopologicalSpaceContinuousOn) {β : ℂ}
    (hβ : (u.F β).Separable) : u.CardConnectedComponentsCondition β k := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.topIdentity _ _ H.cardBound
  simpa only [ite_eq_right ((H.supportMatrix fun _ => β).2 hβ)] using H.mvPolynomialEqCard_2 hE h β

private theorem CoeffDegreeCondition.posIndexPosGt (H : CoeffDegreeCondition φ f b u Δ x) (hL : ModelCondition) {l : ℕ} {β' : Fin l → Option ℂ}
    {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (zModGtAdd u Δ).MvPolynomialEvalCondition_7 β' e σ r) {β : ℂ}
    (h0 : MvPolynomial.eval (fun _ => β) Δ = 0) :
    MvPolynomialPosIndexPosIndexPosData u Δ β (fun i : {i // β' i = some β} => e i) (fun i => σ i) r where
  pos := h.1
  index_pos i := (h.2.2.1 i).1
  sum := by
    rw [← H.asIdealEqP hL, ← (hL.sliceInProof_2 _ _ l β' e σ r H.cardBound h).2.2.2.2.2.1 (some β) fun c hc => Option.some.inj hc ▸ h0]
    exact (Finset.sum_subtype _ (by simp) e).symm
  mem i s hs := by
    have := (h.2.2.1 i).2.2.2 s hs
    rwa [i.2] at this
  unique z hz := by
    obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, hu⟩ := h.2.2.2 z ⟨mem_univ _, hz.2⟩ (Or.inr ⟨β, h0, mem_ball_iff_norm.1 hz.1⟩)
    refine ⟨(⟨i, memBallIffNormNormInvEq h h0 hs hz.1⟩, s), ⟨hs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu (p.1.1, p.2) hp)
    exact Prod.ext (Subtype.ext h₁) h₂
  differentiableAtGtTop F hF i := (hL.sliceInProof_2 _ _ l β' e σ r H.cardBound h).1 F i hF

theorem CoeffDegreeCondition.existsCard_6 (H : CoeffDegreeCondition φ f b u Δ x) (hL : ModelCondition) (hE : TopologicalSpaceContinuousOn) {β : ℂ}
    (hβ : ¬ (u.F β).Separable) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (σ : ι → ℂ → ℂ × ℂ) (r : ℝ),
      MvPolynomialPosIndexPosIndexPosData u Δ β e σ r ∧ u.CardConnectedComponentsCondition β (Fintype.card ι) := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.topIdentity _ _ H.cardBound
  have h0 : MvPolynomial.eval (fun _ => β) Δ = 0 := by_contra fun h0 => hβ ((H.supportMatrix fun _ => β).1 h0)
  refine ⟨_, _, _, _, r, H.posIndexPosGt hL h h0, ?_⟩
  have := H.mvPolynomialEqCard_2 hE h β
  rwa [ite_eq_left h0, ← Fintype.card_subtype] at this

end Arithmetic.MilnorWood.PointedCurveAlgebra
