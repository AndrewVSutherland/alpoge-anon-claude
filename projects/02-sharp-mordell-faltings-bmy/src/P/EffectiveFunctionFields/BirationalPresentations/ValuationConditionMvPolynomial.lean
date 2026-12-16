module
public import P.EffectiveFunctionFields.BirationalPresentations.BirationalData
public import P.EffectiveFunctionFields.BirationalPresentations.MvPolynomialCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.modularFormCard (logDiscr)

def ValuationConditionMvPolynomial_3 (G : ℕ → ℕ) : Prop :=
  ValuationCondition G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded s q) → PrimeSubfieldCondition_8 (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J / G s →
        AevalCondition_11 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        infinitePlaceMult_2 (fun f => t (β f)) a b < J / s

theorem transLtCastLe {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι} {k k' : ℕ}
    (hk : k ≤ k') (h : PrimeSubfieldCondition_8 I z β k) : PrimeSubfieldCondition_8 I z β k' := by
  intro p _ hp x₀ h₀ h₁
  obtain ⟨R, hR, h₂⟩ := h p (hk.trans_lt hp) x₀ h₀ h₁
  exact ⟨R, fun f => depIffSupport.2 fun a ha => (depIffSupport.1 (hR f) a ha).trans (Nat.cast_le.2 hk), h₂⟩

theorem hGPowLePowRight (bGt : ValuationConditionJumpCondition) {G G' : ℕ → ℕ} (hG : Lift G G') (hG' : ValuationCondition G')
    (h : MvPolynomialCardCondition_11 G) : ValuationConditionMvPolynomial_3 G' := by
  refine ⟨hG', ?_⟩
  intro ι ζ φ _ _ _ S z β s hs h1 h2 h3 hS hf F _ _ hd J t a b hD ht0Impl hz hβ filterInProof_54 hfin hinf
  have hpowImpl : 3 * s ≤ G s := by
    have h4 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.1.2 s
    nlinarith
  have hle : G (3 * s) ≤ G' s :=
    (hG.1.1 hpowImpl).trans (((bGt G hG.1).2.2.2.1 2 99 s s (by norm_num) le_rfl).trans (hG.2 s))
  have hPrimeFactorsIdentity_2 : (G (3 * s) : ℝ) ≤ G' s := Nat.cast_le.2 hle
  have hpos : (0 : ℝ) < G' s := Nat.cast_pos.2 ((Nat.zero_le s).trans_lt ((bGt G' hG').1 s))
  have hOneLeLogDiscr : 1 ≤ logDiscr F := by
    have h5 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h5
    unfold logDiscr
    linarith
  have hq : 0 < J / G' s := by linarith
  have hJImpl : 0 < J := (div_pos_iff_of_pos_right hpos).1 hq
  have hSMemR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have scale : ∀ x : ℝ, x ≤ J / G' s → (G (3 * s) : ℝ) * x ≤ J := fun x hx =>
    calc (G (3 * s) : ℝ) * x ≤ G (3 * s) * (J / G' s) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ G' s * (J / G' s) := mul_le_mul_of_nonneg_right hPrimeFactorsIdentity_2 hq.le
      _ = J := mul_div_cancel₀ J hpos.ne'
  have up : ∀ x : ℝ, x ≤ s * J → x ≤ ((3 * s : ℕ) : ℝ) * J := fun x hx => by
    push_cast
    nlinarith [mul_pos hSMemR hJImpl]
  have key := h ι ζ φ S z β (3 * s) (by omega)
    (fun q hq => ⟨(hS q hq).1.trans (by omega), (hS q hq).2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩)
    (transLtCastLe (by omega) hf) F (by omega) J t a b (scale _ hD) (fun q hq => ht0Impl q (Ideal.subset_span hq))
    (fun f i => up _ (hz f i)) (fun f => ⟨filterInProof_54 f, up _ (hβ f)⟩) hfin fun v i => scale _ (by
      rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hq.le
      · exact (Real.log_le_iff_le_exp h0).2 (hinf v i))
  rw [lt_div_iff₀ hSMemR]
  push_cast at key
  nlinarith

theorem ValuationConditionMvPolynomial_3.arithmeticInProof_209 {G : ℕ → ℕ} (h : ValuationConditionMvPolynomial_3 G) : Arithmetic.CurveReduction.MvPolynomialCardCondition_11 G := h

theorem jumpInProof_19 (s : BirationalData) {G : ℕ → ℕ} (hG : ValuationCondition G) (maxInProof_9 : CardCondition_16 G) :
    ValuationConditionMvPolynomial_3 (jump^[8] G) :=
  hGPowLePowRight s.bGt (jumpLift s.bGt hG 7 0).2 (jumpLift s.bGt hG 8 0).2.1
    (jumpInProof_13 s hG maxInProof_9)

end Arithmetic.CurveReduction.EffectiveFormImpl
