module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLePow

@[expose] public section

namespace Corollaries.GeneratedCotangent
open MvPolynomial

namespace IsAlgClosedCharZeroCondition_2
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r)

theorem valueNeZero_65 : Z.ξ ≠ 0 := fun h => one_ne_zero (Z.one.symm.trans (congrFun h Z.o))

theorem PrimeDepCondition_6.mono {G G' : Finset Z.K} (hG : G ⊆ G') {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {φ : Arithmetic.V.PointImpl Z.K F} (hz : Z.PrimeDepCondition_6 G' z φ) : Z.PrimeDepCondition_6 G z φ :=
  ⟨hz.1, fun g hg => hz.2.1 g (hG hg), hz.2.2.1, hz.2.2.2⟩

theorem PrimeDepCondition_6.eqOrNeInvZeroEq {G : Finset Z.K} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F}
    {φ : Arithmetic.V.PointImpl Z.K F} (hz : Z.PrimeDepCondition_6 G z φ) {u : Z.K} (hu : u ∈ G) (hu' : u⁻¹ ∈ G)
    (h0 : u ≠ 0) : φ.val u ≠ 0 ∧ φ.val u⁻¹ = (φ.val u)⁻¹ := by
  have h1 := φ.algebraMapInProof_2 (hz.2.1 u hu) (hz.2.1 _ hu')
  rw [mul_inv_cancel₀ h0, φ.valuationEqOne] at h1
  exact ⟨left_ne_zero_of_mul_eq_one h1.symm, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem chartIdentity_3 (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (x : Z.K) :
    ∃ p ∈ Z.chartImpl b, ∃ q ∈ Z.chartImpl b, x = p / q := by
  have htop : IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) = ⊤ := by
    rw [eq_top_iff, ← Z.adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    have hl : Z.ξ l = (Z.ξ l / Z.ξ b) / (Z.ξ Z.o / Z.ξ b) := by
      rw [Z.one]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨Z.o, rfl⟩)
  have hx : x ∈ IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) := by
    rw [htop]
    exact IntermediateField.mem_top
  exact IntermediateField.mem_adjoin_iff_div.mp hx

theorem aevalIdentity_85 (s : MvPolynomial (Fin (r + 1)) k) {e : ℕ} (hs : s.IsHomogeneous e)
    (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) :
    aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s ∧
      aeval Z.ξ s / Z.ξ b ^ e ∈ Z.chartImpl b := by
  have h : aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s := by
    rw [div_eq_iff (pow_ne_zero _ hb), mul_comm, ← hs.mvPolynomialIdentity_19]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  refine ⟨h, ?_⟩
  rw [h, IsAlgClosedCharZeroCondition_2.chartImpl, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem intermediateFieldGen : (⊤ : IntermediateField ℚ Z.K).FG := by
  have : Algebra.EssFiniteType k Z.K := IntermediateField.fg_top_iff.mp
    (Z.adjoin ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp ℚ k Z.K)

theorem isAlgebraicInProof_62 (hn : Z.n = 0) (x : Z.K) : IsAlgebraic ℚ x := by
  obtain ⟨m, b, hb⟩ := existsBasisDerivation_2 (K := Z.K) Z.intermediateFieldGen
  have h1 := Module.finrank_eq_card_basis b
  have h2 := Module.finrank_eq_card_basis Z.D
  simp only [Fintype.card_fin] at h1 h2
  have := hb (by omega)
  exact Algebra.IsAlgebraic.isAlgebraic x

end IsAlgClosedCharZeroCondition_2

end Corollaries.GeneratedCotangent
