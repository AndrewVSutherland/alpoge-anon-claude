import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem locFill_3 : ArithmeticLocCondition_5 := by
  intro T hBallMembership hAlgebraMapIdentity_8 hLabBoundIdentity L Ω F _ _ _ _ _ _ t hB X b S M hM P hP
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have CharZeroGeneralTypeCondition := hAlgebraMapIdentity_8 L Ω F t hB X b S M hM 2
  have MvPolynomialSubmoduleCondition_2 := hLabBoundIdentity L Ω F t hB X b S M hM
  have hl : ∀ β : P, ∃ ξ : F →ₗ[Ω] Ω, ∀ a ∈ M.idealMvPowerSeries β.1, (ParTopCondition M β.1 a ↔ b.1 (ξ a) ≤ 1) := by
    intro β
    obtain ⟨l, -, hl⟩ := MvPolynomialSubmoduleCondition_2 β.1 (hP β.2)
    obtain ⟨c, hc⟩ := hm.group (S.topInProof β.1).1 (M.par β.1)
    obtain ⟨c', hValueNonneg_36, -, hc'⟩ := (hM.par β.1).2.2 (hP β.2)
    have hparImpl : M.par β.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact hValueNonneg_36 ((algebraMap Ω F).injective (hc'.symm.trans (map_zero _).symm))
    have hbc : b.1 c ≠ 0 := by
      rw [← hc]
      exact (Valuation.ne_zero_iff _).mpr hparImpl
    refine ⟨c⁻¹ • l, fun a ha => ?_⟩
    rw [(hl a ha).2, hc, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hbc), mul_one]
  choose ξ hξ using hl
  set η : P → F →ₗ[Ω] Ω := fun β => (ξ β).comp (LinearMap.mulRight Ω (M.gen X β.1 ^ 2)) with hη
  set ν : F → ℝ≥0 := sSupInProof X 2 b.1 ⊔ fun v => Finset.univ.sup fun a => b.1 (η a v) with hν
  have hcnImpl : PeriodPairMatrixPrimData b.1 (sSupInProof X 2 b.1) (X.R 2 0) := by exact_mod_cast CharZeroGeneralTypeCondition.2.1
  have hOneEqBy : PeriodPairMatrixPrimData b.1 ν (X.R 2 0) := hBallMembership Ω F P b.1 (sSupInProof X 2 b.1) (X.R 2 0) η hcnImpl
  have key : ∀ q ∈ X.R 2 0, (q ∈ sSupGen X b.1 M P ↔ ν q ≤ 1) := by
    intro q hq
    rw [tailGtIff_2, hν, Pi.sup_apply, sup_le_iff, Finset.sup_le_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hb : q ∈ tailGt X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨h1, fun a _ => ?_⟩
      exact (hξ a _ ((CharZeroGeneralTypeCondition.1 q).mp hb a.1)).mp (h2 a.1 a.2)
    · rintro ⟨h1, h2⟩
      have hb : q ∈ tailGt X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨hb, fun β hβ => ?_⟩
      exact (hξ ⟨β, hβ⟩ _ ((CharZeroGeneralTypeCondition.1 q).mp hb β)).mpr (h2 ⟨β, hβ⟩ (Finset.mem_univ _))
  obtain ⟨r, e, hspanImpl, appendInProof_8⟩ := hOneEqBy
  have heR : ∀ i, e i ∈ X.R 2 0 := fun i => hspanImpl ▸ Submodule.subset_span ⟨i, rfl⟩
  have germInProof_15 : ∀ i, e i ∈ sSupGen X b.1 M P := fun i => (key _ (heR i)).mpr (appendInProof_8.apply i).le
  have hAint : ∀ q ∈ sSupGen X b.1 M P, ∃ a : Fin r → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ q = ∑ i, a i • e i := by
    intro q hqA
    have hMulLeM : q ∈ X.R 2 0 := hqA.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hspanImpl ▸ hMulLeM)
    refine ⟨a, fun i => ?_, rfl⟩
    have h1 := (key _ hMulLeM).mp hqA
    rw [appendInProof_8 a] at h1
    exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans h1
  have hG : UnivSupCondition b.1 (expLen b.1 (sSupGen X b.1 M P)) e :=
    T.gauge Ω F b.1 _ r e appendInProof_8.linearIndependentGtPow germInProof_15 hAint
  refine ⟨⟨r, e, hspanImpl, hG⟩, fun q hq => ?_⟩
  have heq : expLen b.1 (sSupGen X b.1 M P) q = ν q := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hspanImpl ▸ hq)
    rw [hG a, appendInProof_8 a]
  rw [heq]
  exact (key q hq).symm

end Arithmetic.Parshin.Loc
