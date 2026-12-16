module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.CurveFunctionFields

open NumberField Module Polynomial Corollaries.Curves

namespace ArithmeticCondition_79

theorem aEqB_54 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring K}
    (hO : O ∈ pointsImpl F K) {x : K} {a a' : F} (ha : O.valuation (x - algebraMap F K a) < 1)
    (ha' : O.valuation (x - algebraMap F K a') < 1) : a = a' := by
  by_contra hNeInProof
  have hc : a' - a ≠ 0 := sub_ne_zero.2 (Ne.symm hNeInProof)
  have h1 : O.valuation (algebraMap F K (a' - a)) < 1 := by
    have e : algebraMap F K (a' - a) = (x - algebraMap F K a) - (x - algebraMap F K a') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha ha')
  have h2 : O.valuation (algebraMap F K (a' - a)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hO.1 _)
  have h3 : algebraMap F K (a' - a) * algebraMap F K (a' - a)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have h4 : O.valuation (algebraMap F K (a' - a) * algebraMap F K (a' - a)⁻¹) < 1 := by
    rw [Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le h1 h2
  rw [h3, Valuation.map_one] at h4
  exact lt_irrefl _ h4

theorem evalEvalLePoints (hS : CharZeroCorollariesCondition_2) {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} (hC : IsCurveFunctionField F K) (hM : Corollaries.Curves.IsModel G t y) (hP : G.IsPrimitive) :
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0}.encard ≤ (pointsImpl F K).encard := by
  set S := {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0}
  have hx : ∀ p ∈ S, ∃ O ∈ pointsImpl F K, t ∈ O ∧ y ∈ O ∧ O.valuation (t - algebraMap F K p.1) < 1 ∧
      O.valuation (y - algebraMap F K p.2) < 1 := fun p hp => hS F K G t y hC hM hP p.1 p.2 hp.1 hp.2
  choose! f hf using hx
  have hinj : Set.InjOn f S := by
    intro p hp q hq hpq
    obtain ⟨hO, -, -, hptImpl, hpy⟩ := hf p hp
    obtain ⟨-, -, -, hqt, hqyImpl⟩ := hf q hq
    rw [hpq] at hO hptImpl hpy
    exact Prod.ext (aEqB_54 hO hptImpl hqt) (aEqB_54 hO hpy hqyImpl)
  calc S.encard = (f '' S).encard := hinj.encard_image.symm
    _ ≤ (pointsImpl F K).encard := Set.encard_le_encard (Set.image_subset_iff.2 fun p hp => (hf p hp).1)

end ArithmeticCondition_79

theorem numberFieldFinrank_5 : ArithmeticCondition_79 := by
  intro hU hG hS hF n d
  obtain ⟨γ, hγ⟩ := hG n
  have hb : ∀ g : ℕ, ∃ b : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → Corollaries.Curves.functionFieldGenus F K = g → (pointsImpl F K).encard ≤ b := fun g =>
    if h : 2 ≤ g then (hU g h d).imp fun _ hB _ => hB else ⟨0, fun h' => absurd h' h⟩
  choose b hb using hb
  refine ⟨(Finset.Icc 2 γ).sup b + n ^ 2 * (2 * n - 1), fun F _ _ hd K _ _ G t y hC hg hM hD hP => ?_⟩
  have hpts : (pointsImpl F K).encard ≤ ((Finset.Icc 2 γ).sup b : ℕ) :=
    (hb _ hg F hd K hC rfl).trans
      (by exact_mod_cast Finset.le_sup (f := b) (Finset.mem_Icc.2 ⟨hg, hγ F K G t y hC hM hD⟩))
  calc {p : F × F | G.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0} ∪
          {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative G).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ ((Finset.Icc 2 γ).sup b : ℕ) + n ^ 2 * (2 * n - 1) :=
        add_le_add ((ArithmeticCondition_79.evalEvalLePoints hS hC hM hP).trans hpts) (hF F K G t y n hM hD hP)
    _ = _ := by push_cast; rfl

end Arithmetic.CurveFunctionFields
