module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition3

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix UpperHalfPlane

namespace TendstoAtImInftyOfHasSumQExpansionTheory

private lemma dotProductSumUnivThreeLe {v : Fin 3 → ℤ} (hvImpl : v ⬝ᵥ v ≤ 38) (i : Fin 3) : |v i| ≤ 6 := by
  simp only [dotProduct, Fin.sum_univ_three] at hvImpl
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_self_nonneg (v 1)
  have h2 := mul_self_nonneg (v 2)
  have hi : v i * v i ≤ 38 := by fin_cases i <;> simp <;> nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma vEqW_6 {p : ℕ} (hp : 20 ≤ p) {v w : Fin 3 → ℤ} (hvImpl : v ⬝ᵥ v ≤ 38)
    (hw : w ⬝ᵥ w ≤ 38) (h : (fun i => (v i : ZMod p)) = fun i => (w i : ZMod p)) : v = w := by
  funext i
  have hd : (p : ℤ) ∣ w i - v i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
  have hviImpl := dotProductSumUnivThreeLe hvImpl i
  have hwi := dotProductSumUnivThreeLe hw i
  have hlt : |w i - v i| < p := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp
    rw [abs_lt] at *; rw [abs_le] at hviImpl hwi; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hd hlt]

private lemma aevalIdentity_40 (h : PrimeZModCondition_19) {p n : ℕ} [Fact p.Prime]
    {κ : (Fin 3 → ℤ) → ℤ} (hp : 20 ≤ p) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    (hκ : ZMODIsCoprimeCondition n κ) (v₀ : Fin 3 → ℤ) (hvImpl : v₀ ⬝ᵥ v₀ = 2 * n) (h6Impl : (6 : ℤ) ∣ ∑ i, v₀ i) :
    ∃ (x : Fin 3 → ZMod p) (τ : ℍ), expInProof_4 κ τ x ≠ 0 := by
  have coreCondition_54 : (2 * n : ℤ) ≤ 38 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨b, hb, hb0Impl⟩ := h p n κ hp hn hκ (fun i => (v₀ i : ZMod p))
  have hAlgebraMapNeMapNeZero : b 0 = κ v₀ := by
    rw [hb0Impl, finsum_eq_single _ v₀]
    · rw [finsum_eq_if, ite_eq_left ⟨hvImpl, rfl⟩]
    · intro w hw
      rw [finsum_eq_if, ite_eq_right]
      rintro ⟨hw2Impl, hwx⟩
      exact hw (vEqW_6 hp (hw2Impl ▸ coreCondition_54) (hvImpl ▸ coreCondition_54) hwx)
  have hValueNonneg_22 : κ v₀ ≠ 0 := by
    intro h0
    have := hκ.1 v₀
    rw [ite_eq_left ⟨h6Impl, by rw [hvImpl]⟩, h0] at this
    norm_num at this
  refine ⟨fun i => (v₀ i : ZMod p), ?_⟩
  by_contra hallImpl
  push Not at hallImpl
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ τ : ℍ, HasSum (fun m => (b m : ℂ) • Function.Periodic.qParam p τ ^ m)
      ((fun _ : ℍ => (0 : ℂ)) τ) := by
    intro τ
    simpa [smul_eq_mul, hallImpl τ] using (hb τ).2
  have ht := tendsto_atImInfty_of_hasSum_qExpansion hpos hsum
  have h00Impl : ((b 0 : ℤ) : ℂ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact hValueNonneg_22 (by rw [← hAlgebraMapNeMapNeZero]; exact_mod_cast h00Impl)

end TendstoAtImInftyOfHasSumQExpansionTheory

open TendstoAtImInftyOfHasSumQExpansionTheory in
theorem aevalIdentityNormNu (h : PrimeZModCondition_19) : MatrixSiegelCondition_12 := by
  intro p n _ κ hp hn hκ
  rcases hn with rfl | rfl | rfl | rfl
  · exact aevalIdentity_40 h hp (by norm_num) hκ ![1, -1, 0] (by decide) (by decide)
  · exact aevalIdentity_40 h hp (by norm_num) hκ ![3, 2, 1] (by decide) (by decide)
  · exact aevalIdentity_40 h hp (by norm_num) hκ ![4, -3, -1] (by decide) (by decide)
  · exact aevalIdentity_40 h hp (by norm_num) hκ ![6, 1, -1] (by decide) (by decide)

end Arithmetic.Variants.ModularFormHeights
