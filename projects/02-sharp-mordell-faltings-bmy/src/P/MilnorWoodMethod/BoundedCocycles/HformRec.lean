import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space detIdentity)

variable {E : Type}

private def mvPolynomialInProof_905 (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) : MvPolynomial (Fin 1) ℂ :=
  Δ * ∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b)

private def mvPolynomialInProof_813 (C : SpaceMvPolynomialIsCoveringMapOnData E 1) (F : Finset ℂ) : SpaceMvPolynomialIsCoveringMapOnData E 1 :=
  ⟨{x ∈ C.Ω | C.p x 0 ∉ (F : Set ℂ)}, C.p, mvPolynomialInProof_905 C.Δ F⟩

private theorem mvPolynomialIdentity_424 (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) (s : Space 1) :
    MvPolynomial.eval s (mvPolynomialInProof_905 Δ F) = MvPolynomial.eval s Δ * ∏ b ∈ F, (s 0 - b) := by
  simp [mvPolynomialInProof_905, map_prod]

private theorem mvPolynomialIff_33 {Δ : MvPolynomial (Fin 1) ℂ} {F : Finset ℂ} {s : Space 1} :
    MvPolynomial.eval s (mvPolynomialInProof_905 Δ F) ≠ 0 ↔ MvPolynomial.eval s Δ ≠ 0 ∧ s 0 ∉ (F : Set ℂ) := by
  rw [mvPolynomialIdentity_424, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [sub_eq_zero]

private theorem mvPolynomialNeZero_59 (b : ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => b + 1) h
  simp at this

private theorem oneLeMvPolynomial (b : ℂ) :
    1 ≤ (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ).totalDegree := by
  by_contra h
  have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp (not_le.mp h))
  have h1 := congrArg (MvPolynomial.eval fun _ => b) h0
  have h2 := congrArg (MvPolynomial.eval fun _ => b + 1) h0
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self] at h1 h2
  rw [← h1] at h2
  simp at h2

private theorem cardNeZero_16 (F : Finset ℂ) :
    F.card ≤ (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree ∧
      (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb,
      MvPolynomial.totalDegree_mul_of_isDomain (mvPolynomialNeZero_59 b) ih.2]
    exact ⟨by have := oneLeMvPolynomial b; omega, mul_ne_zero (mvPolynomialNeZero_59 b) ih.2⟩

private def mvPolynomialDomRestrict (C : SpaceMvPolynomialIsCoveringMapOnData E 1) (F : Finset ℂ) [TopologicalSpace E] :
    (mvPolynomialInProof_813 C F).Ω ≃ₜ (C.Ω.domRestrict C.p ⁻¹' {ξ : Space 1 | ξ 0 ∉ (F : Set ℂ)}) where
  toFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem mvPolynomialIdentity_538 (C : SpaceMvPolynomialIsCoveringMapOnData E 1) (F : Finset ℂ) {s : Space 1} (hs : s 0 ∉ (F : Set ℂ)) :
    (mvPolynomialInProof_813 C F).detLogIff s = C.detLogIff s := by
  ext x
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, mvPolynomialInProof_813, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, -⟩, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, hs⟩, rfl⟩

private theorem mvPolynomialIff_26 (C : SpaceMvPolynomialIsCoveringMapOnData E 1) (F : Finset ℂ) (φ : E → ℝ) (δ : ℝ) :
    (mvPolynomialInProof_813 C F).SpaceMvPolynomialCondition_2 φ δ ↔ C.SpaceMvPolynomialCondition_2 φ δ := by
  constructor
  · rintro ⟨a, c, h⟩
    let v : Space 1 → ℝ := fun s => |∑ᶠ x ∈ C.detLogIff s, φ x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + detIdentity s)|
    have hvImpl : 0 ≤ ∑ b ∈ F, v fun _ => b := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨a, |c| + ∑ b ∈ F, v fun _ => b, fun s hs hsa => ?_⟩
    by_cases hsF : s 0 ∈ (F : Set ℂ)
    · have hs' : s = fun _ => s 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have : v s ≤ ∑ b ∈ F, v fun _ => b := by
        rw [hs']
        exact Finset.single_le_sum (f := fun b => v fun _ => b) (fun _ _ => abs_nonneg _) hsF
      have hc := abs_nonneg c
      exact (le_add_of_nonneg_left hc).trans' this
    · have := h s (mvPolynomialIff_33.mpr ⟨hs, hsF⟩) hsa
      rw [mvPolynomialIdentity_538 C F hsF] at this
      linarith [le_abs_self c]
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, fun s hs hsa => ?_⟩
    obtain ⟨hs1, hs2Impl⟩ := mvPolynomialIff_33.mp hs
    rw [mvPolynomialIdentity_538 C F hs2Impl]
    exact h s hs1 hsa

variable [TopologicalSpace E]

private theorem mvPolynomialInProof_875 {C : SpaceMvPolynomialIsCoveringMapOnData E 1} (hC : C.MvPolynomialEvalCondition) (F : Finset ℂ) :
    (mvPolynomialInProof_813 C F).MvPolynomialEvalCondition := by
  obtain ⟨hΔ, logHeightLeFinrank, hcov, hfin⟩ := hC
  refine ⟨mul_ne_zero hΔ (cardNeZero_16 F).2, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxF⟩
    exact mvPolynomialIff_33.mpr ⟨logHeightLeFinrank x hx, hxF⟩
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := mvPolynomialIff_33.mp hξ
    have hW : IsOpen {ξ : Space 1 | ξ 0 ∉ (F : Set ℂ)} :=
      (F.finite_toSet.isClosed.preimage (continuous_apply (0 : Fin 1) :
        Continuous fun ξ : Space 1 => ξ 0)).isOpen_compl
    exact ((((hcov ξ h1).restrictPreimage _ h2).subtypeVal_comp _ hW).comp_homeomorph
      (mvPolynomialDomRestrict C F)).to_isEvenlyCovered_preimage
  · intro ξ
    exact (hfin ξ).subset fun x hx => ⟨hx.1.1, hx.2⟩

private theorem normBoundInProof_248 (t b : ℂ) : ‖t - b‖ ≤ (1 + ‖b‖) * (1 + ‖t‖ ^ 2) := by
  have h1 := norm_sub_le t b
  have h2 : ‖t‖ ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1), norm_nonneg t]
  nlinarith [norm_nonneg b, norm_nonneg t, sq_nonneg ‖t‖]

private theorem mvPolynomialInProof_837 {C : SpaceMvPolynomialIsCoveringMapOnData E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {f : E → ℂ}
    (hf : C.MvPolynomialEvalCondition_3 f) : (mvPolynomialInProof_813 C F).MvPolynomialEvalCondition_3 f := by
  obtain ⟨differentiableAtGtTop, a, K, hK⟩ := hf
  refine ⟨fun O σ hσ => differentiableAtGtTop O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1.1, (hσ.2.2 ξ hξ).2⟩⟩, a,
    K * (∏ b ∈ F, (1 + ‖b‖)) ^ a, fun x hx => ?_⟩
  have hN : detIdentity (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [detIdentity]
  have hP : 0 ≤ ∏ b ∈ F, (1 + ‖b‖) := Finset.prod_nonneg fun b _ => by positivity
  have hprodImpl : ∏ b ∈ F, ‖C.p x 0 - b‖ ≤ (∏ b ∈ F, (1 + ‖b‖)) * (1 + detIdentity (C.p x)) ^ F.card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hN ▸ normBoundInProof_248 _ _
  have hdegImpl : a * (C.Δ.totalDegree + 1) + a * F.card ≤ a * ((mvPolynomialInProof_813 C F).Δ.totalDegree + 1) := by
    have : (mvPolynomialInProof_813 C F).Δ.totalDegree = C.Δ.totalDegree +
        (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hΔ (cardNeZero_16 F).2
    rw [← mul_add, this]
    exact Nat.mul_le_mul_left a (by have := (cardNeZero_16 F).1; omega)
  have h1 := hK x hx.1
  have hpos : 0 < 1 + detIdentity (C.p x) := by rw [hN]; positivity
  have hK0 : 0 ≤ K := by
    have := (mul_nonneg (pow_nonneg (norm_nonneg _) a) (norm_nonneg (f x))).trans h1
    exact nonneg_of_mul_nonneg_left this (pow_pos hpos _)
  calc ‖MvPolynomial.eval ((mvPolynomialInProof_813 C F).p x) (mvPolynomialInProof_813 C F).Δ‖ ^ a * ‖f x‖
      = (‖MvPolynomial.eval (C.p x) C.Δ‖ ^ a * ‖f x‖) * (∏ b ∈ F, ‖C.p x 0 - b‖) ^ a := by
        change ‖MvPolynomial.eval (C.p x) (mvPolynomialInProof_905 C.Δ F)‖ ^ a * ‖f x‖ = _
        rw [mvPolynomialIdentity_424, norm_mul, norm_prod, mul_pow]
        ring
    _ ≤ (K * (1 + detIdentity (C.p x)) ^ (a * (C.Δ.totalDegree + 1))) *
          ((∏ b ∈ F, (1 + ‖b‖)) * (1 + detIdentity (C.p x)) ^ F.card) ^ a :=
        mul_le_mul h1 (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hprodImpl a)
          (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) a) (mul_nonneg hK0 (pow_nonneg hpos.le _))
    _ = K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + detIdentity (C.p x)) ^ (a * (C.Δ.totalDegree + 1) + a * F.card) := by
        rw [mul_pow, ← pow_mul, pow_add]
        ring
    _ ≤ K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + detIdentity (C.p x)) ^ (a * ((mvPolynomialInProof_813 C F).Δ.totalDegree + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (by rw [hN]; positivity)) hdegImpl) (mul_nonneg hK0 (pow_nonneg hP a))

private theorem mvPolynomialInProof_898 {C : SpaceMvPolynomialIsCoveringMapOnData E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {φ : E → ℝ}
    (hφ : C.ContinuousOnClosedBallCondition φ) : (mvPolynomialInProof_813 C F).ContinuousOnClosedBallCondition φ :=
  Submodule.span_mono (fun _ hB => by
    obtain ⟨r, W, hW, hpos⟩ := hB
    exact ⟨r, W, fun i => mvPolynomialInProof_837 hΔ F (hW i), fun x hx => hpos x hx.1⟩) hφ

theorem hformRec : ModelConditionCondition_13 := by
  intro _ X _ C B hC hB
  obtain ⟨F, rfl⟩ := hB.exists_finset_coe
  exact ⟨mvPolynomialInProof_905 C.Δ F, mvPolynomialInProof_875 hC F, fun f hf => mvPolynomialInProof_837 hC.1 F hf,
    fun φ hφ => ⟨mvPolynomialInProof_898 hC.1 F hφ, congrArg sSup (Set.ext fun δ => mvPolynomialIff_26 C F φ δ)⟩⟩

end Arithmetic.MilnorWood.Order
