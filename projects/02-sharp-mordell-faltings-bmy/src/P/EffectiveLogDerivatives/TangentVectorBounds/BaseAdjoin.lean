import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.TangentVectorBounds.DualBGt
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

noncomputable section

namespace Arithmetic.TangentVectorBounds

open AbcStatement NumberField MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
open Fintype (card)

namespace IntermediateFieldAlgebraicCondition

theorem hspanBoundedDegree {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g g₁ e e₁ : ℕ} {Λ Λ₁ : ℝ}
    (hg : g ≤ g₁) (he : e₁ ≤ e) (hΛ : Λ₁ ≤ Λ) (h : ArithmeticCondition_193 g₁ e₁ Λ₁ x) : ArithmeticCondition_193 g e Λ x := by
  obtain ⟨s, hs, u, htan, hspanImpl, heq, hinf, hfin⟩ := h
  refine ⟨s, hs.trans he, u, fun a p hp => htan a p (DerivationPointCondition.boundedDegree hg hp), fun n hn T => ?_, heq,
    fun v a l => (hinf v a l).trans (Real.exp_le_exp.2 hΛ), hfin⟩
  rcases hspanImpl n (hn.trans hg) T with h | h
  · exact Or.inl (DerivationPointCondition.exceptionalInProof he h)
  · exact Or.inr h

theorem zeroLeInr_2 {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g e : ℕ} (Λ : ℝ)
    (hx : ∀ l, Exceptional e fun _ : Fin 1 => x l) : ArithmeticCondition_193 g e Λ x := by
  refine ⟨0, Nat.zero_le _, fun a => a.elim0, fun a => a.elim0, fun n _ T => ?_, fun _ _ _ _ a => a.elim0,
    fun _ a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun _ _ _ => ⟨0, by simp, fun _ => by simp, fun a => a.elim0⟩⟩⟩
  rcases n with _ | n
  · exact Or.inr (linearIndependent_empty_type)
  · left
    obtain ⟨H, h0, hb, he⟩ := hx (T 0)
    have hf : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ => Subsingleton.elim a b
    refine ⟨rename (fun _ : Fin 1 => (0 : Fin (n + 1))) H,
      fun h => h0 (rename_injective _ hf (h.trans (map_zero _).symm)),
      (boundedDegree_2 (Fin 1) (Fin (n + 1)) e 0 H 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    exact he

end IntermediateFieldAlgebraicCondition

open IntermediateFieldAlgebraicCondition in
theorem baseAdjoin : DualConditionCondition_2 := by
  intro base hminImpl G H G' _ hGH hL adjoin deep low g ι F _ _ _ x hι hF hx0
  have hH := hL.1
  obtain ⟨J, hJImpl⟩ : ∃ J, J = ∑ l, ht (x l) := ⟨_, rfl⟩
  rw [← hJImpl]
  have hJ0Impl : 0 ≤ J := hJImpl ▸ Finset.sum_nonneg fun l _ => Corollaries.valueNonneg_2 (x l)
  have hxJ : ∀ l, ht (x l) ≤ J := fun l =>
    hJImpl ▸ Finset.single_le_sum (fun l _ => Corollaries.valueNonneg_2 (x l)) (Finset.mem_univ l)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 2 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hAevalIff : g ≤ g₀ := by rw [hg₀]; nlinarith
  have h1 : g + 1 ≤ H^[1] g := Nat.succ_le_of_lt (hH.valuationStrictBound_2 g)
  have h2 : 2 ≤ H^[1] g := (Nat.le_add_left 2 g).trans (hH.addBound_4 g)
  have hPowEqBy_377 : g₀ ≤ H^[3] g := by
    rw [hg₀]
    exact hH.mulLeMax (i := 2) (hH.up h2 (by norm_num)) (hH.derivIdealSheafIterate_pow_le (i := 1) h1 h2)
  have hb : H (H g₀) ≤ G' g := hL.le (hH.powBoundInProof_4 (hH.powBoundInProof_4 hPowEqBy_377)) (by norm_num)
  by_cases finsuppSingle_53 : J < H g₀
  · refine hspanBoundedDegree le_rfl hb le_rfl (zeroLeInr_2 _ fun l => ?_)
    exact (low (H g₀) F (x l)).1 (hF.trans (hAevalIff.trans (hH.valuationStrictBound_2 _).le)) ((hxJ l).trans finsuppSingle_53.le)
  · have hbig : (H g₀ : ℝ) ≤ J := not_lt.1 finsuppSingle_53
    have hOneLeCastIdentity_2 : (1 : ℝ) ≤ J := (Nat.one_le_cast.2 (Nat.one_le_of_lt (hH.valuationStrictBound_2 g₀))).trans hbig
    have hLinearIndependentGt : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hF
    have hMulIdentity_515 : (2 * g : ℝ) ≤ g₀ := by rw [hg₀]; push_cast; nlinarith
    obtain ⟨X₀, hValuationIdentity_3⟩ := base
    have hcard : card (ι × Fin (finrank ℚ F + 1)) ≤ g₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul hι (Nat.add_le_add_right hF 1)).trans (by rw [hg₀]; nlinarith)
    have hFinrankIdentity : ∀ t : ι × Fin (finrank ℚ F + 1), ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ g₀ * J := fun t =>
      calc ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ finrank ℚ F * (ht (x t.1) + 1) := hminImpl F (x t.1) t.2
        _ ≤ g * (J + J) := mul_le_mul hLinearIndependentGt (add_le_add (hxJ _) hOneLeCastIdentity_2)
          (by linarith [Corollaries.valueNonneg_2 (x t.1)]) (by positivity)
        _ = (2 * g) * J := by ring
        _ ≤ g₀ * J := mul_le_mul_of_nonneg_right hMulIdentity_515 hJ0Impl
    obtain ⟨X', ε, g₁, ⟨a, ha, -⟩, hg₁, hPowIdentity_92, algebraMapInProof_156⟩ :=
      adjoin X₀ g₀ J (ι × Fin (finrank ℚ F + 1)) (fun t => (minpoly ℚ (x t.1)).coeff t.2) hcard hFinrankIdentity
        (hValuationIdentity_3 H g₀ J hbig)
    have hLeTransIdentity_15 : g ≤ g₁ := hAevalIff.trans hg₁
    have hD := deep X' g₁ J ι F x (fun l k => a (l, k)) algebraMapInProof_156 (hι.trans hLeTransIdentity_15) (hF.trans hLeTransIdentity_15) hx0
      fun l k => ha (l, k)
    refine hspanBoundedDegree hLeTransIdentity_15 ((hGH g₁).trans ((hH.1 hPowIdentity_92).trans hb)) ?_ hD
    exact div_le_div_of_nonneg_left hJ0Impl (by positivity) (by exact_mod_cast Nat.add_le_add_right hLeTransIdentity_15 1)

end Arithmetic.TangentVectorBounds
