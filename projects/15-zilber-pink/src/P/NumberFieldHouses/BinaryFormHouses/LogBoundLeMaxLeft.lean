import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace NumberFieldInfinitePlaceCondition_15
variable {F : Type} [Field F] [NumberField F]

theorem houseBound (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem logBound_46 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : varLocalHeight x ≤ Real.log C + Real.log K := by
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (houseLeR _ (by positivity) h))

theorem logBound_296 (hμ : 2 ≤ finrankExp F) : Real.log (finrankExp F) ≤ logInProof_25 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem mulIdentity_223 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem subLeMax (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end NumberFieldInfinitePlaceCondition_15

open NumberFieldInfinitePlaceCondition_15 in
theorem logBoundLeMaxLeft (hR : NumberFieldInfinitePlaceCondition) (hC : NumberFieldLogCondition_3) : NumberFieldInfinitePlaceCondition_15 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have differentiableOnEqExp := logBound_296 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := logBound_46 (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((houseBound _ w).trans (le_max_right _ _)) (by linarith))
    have e : varLocalHeight φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExp F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (houseBound (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (houseBound (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have hprodImpl := mulIdentity_223 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at hprodImpl
      have hsub := subLeMax w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [mulIdentity_223] at hsub
      have hr := hc w
      have filterInProof_54 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have kInProof : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have hConstantCoeffEqZero : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + finrankExp F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr filterInProof_54]
      have key2Impl : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExp F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have prodEqMul : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have maxLeMaxRightMap : finrankExp F * w (β : F) ≤ finrankExp F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans prodEqMul) (by linarith)
      have modelInProof : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := logBound_46 (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : varLocalHeight β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : varLocalHeight s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have e3Impl : logInProof_25 F = Real.log (3 * finrankExp F) := rfl
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
