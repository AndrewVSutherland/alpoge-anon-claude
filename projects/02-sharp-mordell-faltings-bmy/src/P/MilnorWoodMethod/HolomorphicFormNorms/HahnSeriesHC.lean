import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace hdiscGenus_2

def isBoundedAtImInftyGtModularForm (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ∃ M, ∀ p, ‖f p‖ ≤ M}
  mul_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' := fun c => ⟨‖c‖, fun p => by simp⟩

def existsNeZeroInjective {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem subringMembershipEqAIdentity {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (subringMembership C a).coeff ((l : ℤ) - 1) = existsNeZeroInjective C (aIdentity C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, subringMembership, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem powerSeriesExpand (extInProof_5 : CardInjectiveSupportMonomialPrimes) {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (hC : C.IsAdmissibleImpl) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * existsNeZeroInjective C q l = 0 := by
  have h := (extInProof_5 g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [existsNeZeroInjective, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem subsemiringDepC (pderivInProof_11 : GenusImpl.CoeffConditionAlgEquivCondition) {g : ℕ} {C C' C'' : MvPolynomialPolynomialConstBallData ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.subsemiringDep C' μ Φ) (h2 : C'.subsemiringDep C'' ν Ψ) :
    C.subsemiringDep C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((pderivInProof_11 ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem nEq (pderivInProof_11 : GenusImpl.CoeffConditionAlgEquivCondition) {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.subsemiringDep C' μ Φ) : C'.subsemiringDep C μ⁻¹ Φ.symm := by
  refine ⟨(((pderivInProof_11 ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem coeffEqZero_34 (extInProof_5 : CardInjectiveSupportMonomialPrimes) {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (hKMembership_2 : k ∈ C.cardLeDistBound) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (extInProof_5 g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j hKMembership_2]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [MvPolynomialPolynomialConstBallData.c]
    rw [this, hE j _ (by omega)]; simp

end hdiscGenus_2

namespace hdiscGenus_2

theorem univIdentity_36 (hSubmoduleLeM : SpaceContinuousOnCondition) {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (hC : C.IsAdmissibleImpl) :
    C.cardLeDistBound = Finset.univ.image (aIdentity C) ∧ Function.Injective (aIdentity C) := by
  obtain ⟨-, hmono, hrange⟩ := (hSubmoduleLeM g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem hkHringEq (extInProof_5 : CardInjectiveSupportMonomialPrimes) (pderivInProof_11 : GenusImpl.CoeffConditionAlgEquivCondition) {g : ℕ} {C C' E : MvPolynomialPolynomialConstBallData ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hcoverAdm : C.IsAdmissibleImpl) (hCe : C.ValuationSubringMvPolynomial) (hiso : C.subsemiringDep C' μ Φ)
    (hVolumeBound : E.IsAdmissibleImpl) (hOneLeMul_5 : E.ValuationSubringMvPolynomial) (hring : E.ring = C'.ring) : E.cardLeDistBound = C.cardLeDistBound := by
  have hsub : C.cardLeDistBound ⊆ E.cardLeDistBound := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := hring ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := hOneLeMul_5 k (n + k) (by omega)
      simpa [MvPolynomialPolynomialConstBallData.c] using this
    have hch := (((pderivInProof_11 ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [hVolumeBound.mvPolynomialEqCoeff k hk' k hk']; simp
    have h0 := coeffEqZero_34 extInProof_5 C hcoverAdm hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hVolumeBound.card, hcoverAdm.card])).symm

theorem rangeEqCoeff_3 {g : ℕ} (E : MvPolynomialPolynomialConstBallData ℂ g) (hVolumeBound : E.IsAdmissibleImpl) (hOneLeMul_5 : E.ValuationSubringMvPolynomial) (morMvPolynomialGt : Fin g → ℕ)
    (hG : E.cardLeDistBound = Finset.univ.image morMvPolynomialGt) (hinj : Function.Injective morMvPolynomialGt) (k : ℕ) (hk : k ∉ E.cardLeDistBound)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(morMvPolynomialGt b : ℤ)) * F (morMvPolynomialGt b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.cardLeDistBound then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.cardLeDistBound
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [hVolumeBound.mvPolynomialEqCoeff k hk l hl]
      by_cases hlk : l = k
      · subst hlk; simp [hl]
      · simp [hl, hlk]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (k + 1)) k F,
    if_pos (by simp), ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subset (s₂ := E.cardLeDistBound) (fun l hl => (Finset.mem_filter.1 hl).2)]
  · rw [hG, Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro l hl hl'
    have hlk : k < l := by
      by_contra h
      exact hl' (Finset.mem_filter.2 ⟨by simp; omega, hl⟩)
    have := hOneLeMul_5 k (-(l : ℤ) + k) (by omega)
    simp only [MvPolynomialPolynomialConstBallData.c] at this
    rw [show -(l : ℤ) + k - k = -(l : ℤ) by ring] at this
    rw [this, zero_mul]

theorem coeffIdentity_203 (extInProof_5 : CardInjectiveSupportMonomialPrimes) {g : ℕ} (E C' : MvPolynomialPolynomialConstBallData ℂ g) (hVolumeBound : E.IsAdmissibleImpl) (hOneLeMul_5 : E.ValuationSubringMvPolynomial)
    (hC' : C'.IsAdmissibleImpl) (hring : E.ring = C'.ring) (morMvPolynomialGt : Fin g → ℕ)
    (hG : E.cardLeDistBound = Finset.univ.image morMvPolynomialGt) (hinj : Function.Injective morMvPolynomialGt) (k : ℕ) (hk : k ∉ E.cardLeDistBound)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(morMvPolynomialGt b : ℤ)) * (C'.f (morMvPolynomialGt b)).coeff n := by
  have hy : E.f k ∈ C'.ring := hring ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := hOneLeMul_5 k (n + k) (by omega)
    simpa [MvPolynomialPolynomialConstBallData.c] using this
  have h := (extInProof_5 g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact rangeEqCoeff_3 E hVolumeBound hOneLeMul_5 morMvPolynomialGt hG hinj k hk _

theorem coeffEqZero_33 (extInProof_5 : CardInjectiveSupportMonomialPrimes) {g : ℕ} (E C' : MvPolynomialPolynomialConstBallData ℂ g) (hVolumeBound : E.IsAdmissibleImpl) (hOneLeMul_5 : E.ValuationSubringMvPolynomial)
    (hC' : C'.IsAdmissibleImpl) (hring : E.ring = C'.ring) (morMvPolynomialGt : Fin g → ℕ)
    (hG : E.cardLeDistBound = Finset.univ.image morMvPolynomialGt) (hinj : Function.Injective morMvPolynomialGt) (k : ℕ) (hk : k ∉ E.cardLeDistBound)
    (q : ℕ) : existsNeZeroInjective C' q k + ∑ b, (E.f k).coeff (-(morMvPolynomialGt b : ℤ)) * existsNeZeroInjective C' q (morMvPolynomialGt b) = 0 := by
  have hy : E.f k ∈ C'.ring := hring ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := hOneLeMul_5 k (n + k) (by omega)
    simpa [MvPolynomialPolynomialConstBallData.c] using this
  rw [← rangeEqCoeff_3 E hVolumeBound hOneLeMul_5 morMvPolynomialGt hG hinj k hk]
  exact powerSeriesExpand extInProof_5 C' hC' _ hy k hyk q

theorem matrixNeZero_3 (extInProof_5 : CardInjectiveSupportMonomialPrimes) (hSubmoduleLeM : SpaceContinuousOnCondition) {g : ℕ} (E C' : MvPolynomialPolynomialConstBallData ℂ g) (hVolumeBound : E.IsAdmissibleImpl)
    (hOneLeMul_5 : E.ValuationSubringMvPolynomial) (hC' : C'.IsAdmissibleImpl) (hring : E.ring = C'.ring) (morMvPolynomialGt : Fin g → ℕ)
    (hG : E.cardLeDistBound = Finset.univ.image morMvPolynomialGt) (hinj : Function.Injective morMvPolynomialGt) :
    (Matrix.of fun a b : Fin g => existsNeZeroInjective C' (aIdentity C' a) (morMvPolynomialGt b)).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetImpl
  set ω : ℕ → ℂ := fun l => ∑ a, c a * existsNeZeroInjective C' (aIdentity C' a) l with hω
  have hHahnSeries_7 : ∀ b, ω (morMvPolynomialGt b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have hValueNeZero_18 : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.cardLeDistBound
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact hHahnSeries_7 b
    · have h := fun a => coeffEqZero_33 extInProof_5 E C' hVolumeBound hOneLeMul_5 hC' hring morMvPolynomialGt hG hinj l hl (aIdentity C' a)
      have hsum : ∑ a, c a * (existsNeZeroInjective C' (aIdentity C' a) l +
          ∑ b, (E.f l).coeff (-(morMvPolynomialGt b : ℤ)) * existsNeZeroInjective C' (aIdentity C' a) (morMvPolynomialGt b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (existsNeZeroInjective C' (aIdentity C' a) l +
          ∑ b, (E.f l).coeff (-(morMvPolynomialGt b : ℤ)) * existsNeZeroInjective C' (aIdentity C' a) (morMvPolynomialGt b))) =
          ω l + ∑ b, (E.f l).coeff (-(morMvPolynomialGt b : ℤ)) * ω (morMvPolynomialGt b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [hHahnSeries_7] using hsum
  apply hc0
  funext a'
  have hMatrixBound : aIdentity C' a' ∈ C'.cardLeDistBound := by
    rw [(univIdentity_36 hSubmoduleLeM C' hC').1]; simp
  have := hValueNeZero_18 (aIdentity C' a')
  simp only [hω, existsNeZeroInjective, hC'.zero _ hMatrixBound, HahnSeries.coeff_zero, sub_zero] at this
  have hinjImpl := (univIdentity_36 hSubmoduleLeM C' hC').2
  simpa [hinjImpl.eq_iff, eq_comm] using this

end hdiscGenus_2

namespace hdiscGenus_2

open scoped Matrix

theorem valuationIdentity_4 (extInProof_5 : CardInjectiveSupportMonomialPrimes) (hSubmoduleLeM : SpaceContinuousOnCondition) (pderivInProof_11 : GenusImpl.CoeffConditionAlgEquivCondition) (hIspan : IsAdmissibleSmallCondition)
    (hAlgebraMapIdentity_8 : IsAdmissibleCoeffCondition) {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (hcoverAdm : C.IsAdmissibleImpl) (hCe : C.ValuationSubringMvPolynomial) (hiso : C.subsemiringDep C' μ Φ) (isAdmissibleInProof_14 : C'.IsAdmissibleImpl)
    (q morMvPolynomialGt : Fin g → ℕ) (G : Finset ℕ) (hq : aIdentity C' = q) (hp : aIdentity C = morMvPolynomialGt) (logSc : C.cardLeDistBound = G) :
    ∃ hdetImpl : (Matrix.of fun a b : Fin g => existsNeZeroInjective C' (q a) (morMvPolynomialGt b)).det ≠ 0,
      ∃ (E : MvPolynomialPolynomialConstBallData ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.IsAdmissibleImpl ∧ E.ValuationSubringMvPolynomial ∧ E.cardLeDistBound = G ∧
        C.subsemiringDep E (μ * Units.mk0 _ hdetImpl) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => existsNeZeroInjective C' (q a) (morMvPolynomialGt b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => existsNeZeroInjective C' (q a) (morMvPolynomialGt b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => existsNeZeroInjective C' (q a) (morMvPolynomialGt b)).adjugate *ᵥ
              fun a => existsNeZeroInjective C' (q a) k) b * (C'.f (morMvPolynomialGt b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp logSc
  obtain ⟨subalgebraInProof_4, hSubalgebraHIspan, hSubalgebraHIspan_2, hHcoverAdmHC⟩ := (hIspan ℂ g C' 1 isAdmissibleInProof_14).2.1 AlgEquiv.refl (pderivInProof_11 ℂ).1
  have hring : subalgebraInProof_4.ring = C'.ring := by
    rw [← hHcoverAdmHC.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have hOrderDistinct := hkHringEq extInProof_5 pderivInProof_11 hcoverAdm hCe hiso hSubalgebraHIspan hSubalgebraHIspan_2 hring
  obtain ⟨hLe_48, hinj⟩ := univIdentity_36 hSubmoduleLeM C hcoverAdm
  have hG : subalgebraInProof_4.cardLeDistBound = Finset.univ.image (aIdentity C) := hOrderDistinct.trans hLe_48
  have hdetImpl := matrixNeZero_3 extInProof_5 hSubmoduleLeM subalgebraInProof_4 C' hSubalgebraHIspan hSubalgebraHIspan_2 isAdmissibleInProof_14 hring (aIdentity C) hG hinj
  set M := Matrix.of fun a b : Fin g => existsNeZeroInjective C' (aIdentity C' a) (aIdentity C b) with hMdefImpl
  obtain ⟨E, hSubalgebraUnits, hVolumeBound, hscImpl, hiso2, -, -, -, hex⟩ := (hAlgebraMapIdentity_8 ℂ g subalgebraInProof_4 hSubalgebraHIspan).2.2.2.2.1 (Units.mk0 _ hdetImpl)
  have subsemiringDep_29 := subsemiringDepC pderivInProof_11 (subsemiringDepC pderivInProof_11 hiso hHcoverAdmHC) hiso2
  rw [mul_one] at subsemiringDep_29
  refine ⟨hdetImpl, E, _, hVolumeBound, hex hSubalgebraHIspan_2, hscImpl.1.trans hOrderDistinct, subsemiringDep_29, ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [hscImpl.2, MvPolynomialPolynomialConstBallData.c, hSubalgebraHIspan.zero k (hOrderDistinct ▸ hk)]
    simp
  · intro k w hw
    rw [hscImpl.2, hSubalgebraHIspan_2 k w hw, mul_zero]
  · intro k hk
    rw [hscImpl.2, MvPolynomialPolynomialConstBallData.c]
    have := hSubalgebraHIspan.mvPolynomialEqCoeff k (hOrderDistinct ▸ hk) k (hOrderDistinct ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have hk0Impl : k ∉ subalgebraInProof_4.cardLeDistBound := hOrderDistinct ▸ hk
    set x : Fin g → ℂ := fun b => (subalgebraInProof_4.f k).coeff (-(aIdentity C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => existsNeZeroInjective C' (aIdentity C' a) k with hu
    have hAevalEqZero : M *ᵥ x = -u := by
      funext a
      have := coeffEqZero_33 extInProof_5 subalgebraInProof_4 C' hSubalgebraHIspan hSubalgebraHIspan_2 isAdmissibleInProof_14 hring (aIdentity C) hG hinj k hk0Impl (aIdentity C' a)
      simp only [Matrix.mulVec, dotProduct, hMdefImpl, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← hAevalEqZero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hscImpl.2, MvPolynomialPolynomialConstBallData.c, coeffIdentity_203 extInProof_5 subalgebraInProof_4 C' hSubalgebraHIspan hSubalgebraHIspan_2 isAdmissibleInProof_14 hring (aIdentity C) hG hinj k hk0Impl]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]
    have hb : ∀ b, M.det * x b = -(M.adjugate *ᵥ u) b := fun b => by
      have := congrFun hdx b
      simpa using this
    rw [mul_add, pow_succ, Finset.mul_sum]
    have hsum : ∀ b ∈ Finset.univ, M.det ^ n * M.det * ((subalgebraInProof_4.f k).coeff (-(aIdentity C b : ℤ)) *
        (C'.f (aIdentity C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) =
        -(M.det ^ n * ((M.adjugate *ᵥ u) b * (C'.f (aIdentity C b)).coeff (((n + 1 : ℕ) : ℤ) - k))) :=
      fun b _ => by
        have := hb b
        simp only [hx] at this
        linear_combination (M.det ^ n * (C'.f (aIdentity C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) * this
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, MvPolynomialPolynomialConstBallData.c, Finset.mul_sum]
    ring

end hdiscGenus_2

namespace hdiscGenus_2

open scoped Matrix

theorem aIdentityIdentity_2 {g : ℕ} {C D : MvPolynomialPolynomialConstBallData ℂ g} (h : C.cardLeDistBound = D.cardLeDistBound) : aIdentity C = aIdentity D := by
  funext a
  simp only [aIdentity, h]

theorem evalIdentity_15 {g : ℕ} (C' C0 : MvPolynomialPolynomialConstBallData ℂ g) (h : ∀ b, 1 ≤ aIdentity C0 b) :
    adjugateEqPerm C' C0 = (Matrix.of fun a b : Fin g => existsNeZeroInjective C' (aIdentity C' a) (aIdentity C0 b)).det := by
  unfold adjugateEqPerm
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact subringMembershipEqAIdentity C' a _ (h b)

theorem algebraMapMembership {P : Type} (c : ℂ) : (fun _ : P => c) ∈ isBoundedAtImInftyGtModularForm P := ⟨‖c‖, fun _ => le_rfl⟩

theorem sumMembership_23 {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ isBoundedAtImInftyGtModularForm P) :
    (fun p => ∑ i ∈ s, f i p) ∈ isBoundedAtImInftyGtModularForm P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem prodMemS {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ isBoundedAtImInftyGtModularForm P) :
    (fun p => ∏ i ∈ s, f i p) ∈ isBoundedAtImInftyGtModularForm P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem detMembership_3 {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ isBoundedAtImInftyGtModularForm P) : (fun p => (M p).det) ∈ isBoundedAtImInftyGtModularForm P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sumMembership_23 _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (isBoundedAtImInftyGtModularForm P).mul_mem (algebraMapMembership _) (prodMemS _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem adjoinIffMvPolynomial {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ isBoundedAtImInftyGtModularForm P) (i j : n) : (fun p => (M p).adjugate i j) ∈ isBoundedAtImInftyGtModularForm P := by
  simp only [Matrix.adjugate_apply]
  apply detMembership_3
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact algebraMapMembership _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev Pt (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

end hdiscGenus_2

theorem hdiscGenus_2 : SystemLeadCondition_7 := by
  intro e hSubmoduleLeM g C C' μ j w hg hdisc logHeightLeFinrank
  have extInProof_5 := e.leadingInProof
  have pderivInProof_11 := e.genusInProof_2
  obtain ⟨r, hr, hdiff, hfam⟩ := hdisc
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 logHeightLeFinrank
  set ε := min ε₁ (r / 2) with univErase_21
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have hptImpl : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (C s).IsAdmissibleImpl ∧ (C s).ValuationSubringMvPolynomial ∧ (C s).SubMatrixLowRelEqCases ∧
      (C s).cardLeDistBound = (C 0).cardLeDistBound ∧ ∃ Φ, (C s).subsemiringDep (C' s) (μ s) Φ :=
    fun s hs hs0 => hsub ⟨ball_subset_ball (min_le_left _ _) hs, hs0⟩
  have hCardEqLeTrans : ∀ s ∈ ball (0 : ℂ) ε, s ∈ ball (0 : ℂ) r := fun s hs =>
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hs
  have hClosedBallIdentity_4 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ closedBall (0 : ℂ) (r / 2) := fun s hs =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
  have hs0 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε ∧ ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  set G := (C 0).cardLeDistBound with hGdef
  set q := aIdentity (C' 0) with rangePolynomial_2
  set morMvPolynomialGt := aIdentity (C 0) with aIdentity_204
  have hByIdentity_264 : ∀ b, 1 ≤ morMvPolynomialGt b := by
    obtain ⟨hvImpl, -, -, hg0, -⟩ := hptImpl _ hs0.1 hs0.2
    intro b
    have hmem : aIdentity (C ((ε / 2 : ℝ) : ℂ)) b ∈ (C ((ε / 2 : ℝ) : ℂ)).cardLeDistBound := by
      rw [(hdiscGenus_2.univIdentity_36 hSubmoduleLeM _ hvImpl).1]; simp
    rw [hdiscGenus_2.aIdentityIdentity_2 hg0] at hmem
    exact (hvImpl.range _ hmem).1
  have hMatrixGt : ∀ s ∈ ball (0 : ℂ) r,
      adjugateEqPerm (C' s) (C 0) =
        (Matrix.of fun a b : Fin g => hdiscGenus_2.existsNeZeroInjective (C' s) (q a) (morMvPolynomialGt b)).det := by
    intro s hs
    rw [hdiscGenus_2.evalIdentity_15 _ _ hByIdentity_264, hdiscGenus_2.aIdentityIdentity_2 (hfam s hs).1]
  have hAnalyticAtEqBy_12 : ∀ a b, AnalyticAt ℂ (fun s => hdiscGenus_2.existsNeZeroInjective (C' s) (q a) (morMvPolynomialGt b)) 0 := by
    intro a b
    have : (fun s => hdiscGenus_2.existsNeZeroInjective (C' s) (q a) (morMvPolynomialGt b)) = fun s =>
        (if morMvPolynomialGt b = q a then (1 : ℂ) else 0) - (C' s).c (morMvPolynomialGt b) (-(q a : ℤ) + morMvPolynomialGt b) := by
      funext s; simp [hdiscGenus_2.existsNeZeroInjective, MvPolynomialPolynomialConstBallData.c]
    rw [this]
    exact analyticAt_const.sub ((hdiff _ _).analyticAt (ball_mem_nhds 0 hr))
  have hAnalyticOnNhdIdentity_4 : AnalyticAt ℂ
      (fun s =>
        (Matrix.of fun a b : Fin g => hdiscGenus_2.existsNeZeroInjective (C' s) (q a) (morMvPolynomialGt b)).det) 0 := by
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro σ _
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hAnalyticAtEqBy_12 _ _)
  refine ⟨hAnalyticOnNhdIdentity_4.congr (Filter.eventually_of_mem (ball_mem_nhds 0 hr)
    fun s hs => (hMatrixGt s hs).symm), ?_⟩
  have hcb : ∀ (l : ℕ) (n : ℤ), (fun p : hdiscGenus_2.Pt ε => (C' p.1).c l n) ∈
      hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε) := by
    intro l n
    have hcont : ContinuousOn (fun s => (C' s).c l n) (closedBall (0 : ℂ) (r / 2)) :=
      (hdiff l n).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (hClosedBallIdentity_4 _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (n : ℤ), (fun p : hdiscGenus_2.Pt ε => ((C' p.1).f l).coeff n) ∈
      hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε) := by
    intro l n
    have : (fun p : hdiscGenus_2.Pt ε => ((C' p.1).f l).coeff n) =
        fun p => (C' p.1).c l (n + l) := by
      funext p; simp [MvPolynomialPolynomialConstBallData.c]
    rw [this]
    exact hcb _ _
  have hHahnSeries_9 : ∀ (q' l : ℕ),
      (fun p : hdiscGenus_2.Pt ε => hdiscGenus_2.existsNeZeroInjective (C' p.1) q' l) ∈
      hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε) := fun q' l =>
    (hdiscGenus_2.isBoundedAtImInftyGtModularForm _).sub_mem (hdiscGenus_2.algebraMapMembership _) (hcf _ _)
  have : Nonempty (hdiscGenus_2.Pt ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : hdiscGenus_2.Pt ε,
      ∃ hdetImpl : (Matrix.of fun a b : Fin g => hdiscGenus_2.existsNeZeroInjective (C' p.1) (q a) (morMvPolynomialGt b)).det ≠ 0,
      ∃ (E : MvPolynomialPolynomialConstBallData ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.IsAdmissibleImpl ∧ E.ValuationSubringMvPolynomial ∧ E.cardLeDistBound = G ∧
        (C p.1).subsemiringDep E (μ p.1 * Units.mk0 _ hdetImpl) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => hdiscGenus_2.existsNeZeroInjective (C' p.1) (q a) (morMvPolynomialGt b)).det ^ (n + 1) *
            (C' p.1).c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => hdiscGenus_2.existsNeZeroInjective (C' p.1) (q a) (morMvPolynomialGt b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g =>
              hdiscGenus_2.existsNeZeroInjective (C' p.1) (q a) (morMvPolynomialGt b)).adjugate.mulVec
              fun a => hdiscGenus_2.existsNeZeroInjective (C' p.1) (q a) k) b *
                ((C' p.1).f (morMvPolynomialGt b)).coeff (((n + 1 : ℕ) : ℤ) - k) := fun p => by
    obtain ⟨hcoverAdm, hCe, -, hExpSymNonneg, Φ, hΦ⟩ := hptImpl p.1 p.2.1 p.2.2
    exact hdiscGenus_2.valuationIdentity_4 extInProof_5 hSubmoduleLeM pderivInProof_11 e.genusInProof_3 e.genusInProof hcoverAdm hCe hΦ
      (hfam p.1 (hCardEqLeTrans _ p.2.1)).2 q morMvPolynomialGt G (hdiscGenus_2.aIdentityIdentity_2 (hfam _ (hCardEqLeTrans _ p.2.1)).1)
      (hdiscGenus_2.aIdentityIdentity_2 hExpSymNonneg) hExpSymNonneg
  choose hdetImpl E Ψ hE using hP
  have hmat : ∀ a b, (fun p : hdiscGenus_2.Pt ε =>
      (Matrix.of fun a b : Fin g => hdiscGenus_2.existsNeZeroInjective (C' p.1) (q a) (morMvPolynomialGt b)) a b) ∈
      hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε) := fun a b => hHahnSeries_9 _ _
  have hdm := hdiscGenus_2.detMembership_3 _ hmat
  have hHahnSeries_4 : ∀ k (w : ℤ),
      (fun p => (E p).c k w) ∈ hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact hdiscGenus_2.algebraMapMembership 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact hdiscGenus_2.algebraMapMembership 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact hdiscGenus_2.algebraMapMembership 1
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = ((n + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2 k n hk
      rw [this]
      refine (hdiscGenus_2.isBoundedAtImInftyGtModularForm _).sub_mem ((hdiscGenus_2.isBoundedAtImInftyGtModularForm _).mul_mem
        ((hdiscGenus_2.isBoundedAtImInftyGtModularForm _).pow_mem hdm _) (hcb _ _)) ((hdiscGenus_2.isBoundedAtImInftyGtModularForm _).mul_mem
        ((hdiscGenus_2.isBoundedAtImInftyGtModularForm _).pow_mem hdm _) (hdiscGenus_2.sumMembership_23 _ _ fun b _ =>
          (hdiscGenus_2.isBoundedAtImInftyGtModularForm _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact hdiscGenus_2.sumMembership_23 _ _ fun a _ => (hdiscGenus_2.isBoundedAtImInftyGtModularForm _).mul_mem
        (hdiscGenus_2.adjoinIffMvPolynomial _ hmat _ _) (hHahnSeries_9 _ _)
  obtain ⟨C₀, hIsAdmissibleIdentity, hmapImpl⟩ := e.family g (hdiscGenus_2.Pt ε) (hdiscGenus_2.isBoundedAtImInftyGtModularForm _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) hHahnSeries_4
  have hmcImpl : ∀ (D : MvPolynomialPolynomialConstBallData (hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (hdiscGenus_2.isBoundedAtImInftyGtModularForm _).val.toRingHom)).c k w =
        (D.c k w : hdiscGenus_2.Pt ε → ℂ) p := fun _ _ _ _ => rfl
  have hHahnSeries : C₀.ValuationSubringMvPolynomial := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← hmapImpl p, hmcImpl] at this
    simpa using this
  have hsmImpl : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hsmS : IsUnit (small g : hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε)) := by
    rw [← map_natCast (algebraMap ℂ (hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε)))]
    exact (IsUnit.mk0 _ hsmImpl).map _
  obtain ⟨-, ⟨b, N, ⟨⟨-, aevalInProof_81, hUnivGtGood_2, hHahnSeries_33, hHahnSeries_35, -⟩, hNBound_4, -⟩, -⟩, -⟩ :=
    e.normalForm (hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε)) g C₀ hg hsmS hIsAdmissibleIdentity hHahnSeries
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(N.c j w : hdiscGenus_2.Pt ε → ℂ) p‖ ≤ B := (N.c j w).2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, hs0Impl⟩ := hs
  have hs0 : s ≠ 0 := hs0Impl
  set p : hdiscGenus_2.Pt ε := ⟨s, hs, hs0⟩ with hSpanIdentity
  rw [hMatrixGt s (hCardEqLeTrans s hs)]
  refine ⟨hdetImpl p, ?_⟩
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp
    (hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε)).val.toRingHom
  obtain ⟨Φ', hExtra_3, hExtra_4⟩ := (((pderivInProof_11 (hdiscGenus_2.isBoundedAtImInftyGtModularForm (hdiscGenus_2.Pt ε))).2 1).2 hHahnSeries_33
    hHahnSeries_35.1).2.2.1 ℂ ρ
  have hI := ((e.genusInProof _ g C₀ hIsAdmissibleIdentity).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 hHahnSeries_33 Φ' aevalInProof_81 hHahnSeries_35 hExtra_3 hExtra_4
  rw [map_one, hmapImpl p] at hI
  obtain ⟨hGenus_3, -, hGenus_2, -, -⟩ := (e.genusInProof _ g N aevalInProof_81).2.2.2.2.2.1 ℂ ρ
  obtain ⟨hcoverAdm, hCe, shortInProof_3, hExpSymNonneg, -⟩ := hptImpl s hs hs0
  have hchain := hdiscGenus_2.subsemiringDepC pderivInProof_11 (hE p).2.2.2.1 hI
  obtain ⟨D, hHahnSeries_31, hDv, hDs, hDi, -, -, hDn, hDe⟩ :=
    (e.genusInProof ℂ g (C s) hcoverAdm).2.2.2.2.1 (μ s * Units.mk0 _ (hdetImpl p) * 1)
  have h1 := hdiscGenus_2.subsemiringDepC pderivInProof_11 (hdiscGenus_2.nEq pderivInProof_11 hDi) hchain
  rw [inv_mul_cancel] at h1
  have hDiscrEqOne : (N.map ρ).cardLeDistBound = D.cardLeDistBound := by
    show N.cardLeDistBound = D.cardLeDistBound
    rw [hUnivGtGood_2, hDs.1, hExpSymNonneg]
    exact (congrArg MvPolynomialPolynomialConstBallData.cardLeDistBound (hmapImpl p)).trans (hE p).2.2.1
  have transcendentalZMod := ((e.normalForm ℂ g D hg (IsUnit.mk0 _ hsmImpl) hDv (hDe hCe)).2.2 (N.map ρ) _ (hDn shortInProof_3)
    hGenus_3 (hGenus_2 hNBound_4) hDiscrEqOne h1).1
  have hc := hDs.2 j (w : ℤ)
  rw [← transcendentalZMod, hmcImpl] at hc
  have hBLtP := hB p
  rw [hc] at hBLtP
  have hvalImpl : (((μ s * Units.mk0 _ (hdetImpl p) * 1) ^ (w : ℤ) : ℂˣ) : ℂ) =
      ((μ s : ℂ) *
        (Matrix.of fun a b : Fin g => hdiscGenus_2.existsNeZeroInjective (C' s) (q a) (morMvPolynomialGt b)).det) ^ w := by
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mul, Units.val_mul, Units.val_one,
      mul_one,
      Units.val_mk0]
  rw [← hvalImpl]
  exact hBLtP

end Arithmetic.MilnorWood.FormsL2Norm
