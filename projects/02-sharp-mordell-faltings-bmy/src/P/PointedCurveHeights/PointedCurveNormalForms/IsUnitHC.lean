import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem isUnitInProof_97 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hle)) hs

private theorem coeffConditionSingle (k : ℕ) : CoeffCondition_2 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem subsetAdjoinMem (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem addMemSumMemMem (C : MvPolynomialPolynomialConstBallData R g) {a : ℕ} (b : Fin a → R) : C.instMulIdentityCard b ∈ C.ring :=
  add_mem (subsetAdjoinMem C a) (sum_mem fun h _ => aMembership_4 _ _ (subsetAdjoinMem C h))

private theorem hsymmCoeffConditionEq (hL : CoeffConditionAlgEquivCondition) (hR : SubmonoidMatrixSubmoduleIdealData) (hg : 0 < g)
    (hu : IsUnit ((2 * g : ℕ) : R)) {x : R⸨X⸩} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) (hΨ : CoeffCondition_4 1 Ψ)
    (polynomialAeval_27 : Φ x = single (-(2 * g : ℕ) : ℤ) 1) (hSingleIdentity_3 : Ψ x = single (-(2 * g : ℕ) : ℤ) 1) : Φ = Ψ := by
  have hsymm : CoeffCondition_4 1⁻¹ Φ.symm := (((hL R).2 1).2 Φ hΦ).1
  have hΘ : CoeffCondition_4 (1⁻¹ * 1) (Φ.symm.trans Ψ) := (((hL R).2 1⁻¹).2 Φ.symm hsymm).2.1 1 Ψ hΨ
  rw [inv_one, one_mul] at hΘ
  have hx : Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) = x := by rw [AlgEquiv.symm_apply_eq, polynomialAeval_27]
  have hSingleIdentity_5 : (Φ.symm.trans Ψ) (single (-(2 * g : ℕ) : ℤ) 1) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [AlgEquiv.trans_apply, hx, hSingleIdentity_3]
  have h1 := (hR R (2 * g) (single (-(2 * g : ℕ) : ℤ) 1) (by omega) hu (coeffConditionSingle _)).unique
    ⟨hΘ, hSingleIdentity_5⟩ ⟨(hL R).1, rfl⟩
  refine AlgEquiv.ext fun z => ?_
  have h2 := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => e (Φ z)) h1
  simpa using h2.symm

private theorem hahnSeriesCoeffSumEq (C : MvPolynomialPolynomialConstBallData R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).instMulIdentityCard (ρ ∘ b) = (C.instMulIdentityCard b).map ρ := by
  ext n
  simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, MvPolynomialPolynomialConstBallData.map, HahnSeries.coeff_sum]

theorem isUnitHC : ArithmeticGenusCondition_15 := by
  intro hS R _ g C hg hs hvImpl
  have hu := isUnitInProof_97 hg hs
  refine ⟨fun S b C' hst => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hC', -, Φ, hiso, hΦ⟩ := hst
    have hmem : single (-(2 * g : ℕ) : ℤ) (1 : R) ∈ C'.ring := by
      rw [← hiso.2]
      exact Subalgebra.mem_map.2 ⟨C.instMulIdentityCard b, addMemSumMemMem C b, hΦ⟩
    rw [(hS.genusInProof R g C' hC').1 _ |>.1 hmem]
    rw [finsum_eq_single _ (2 * g) fun l hl => by
      rw [HahnSeries.coeff_single_of_ne (fun h => hl (by omega)), zero_smul]]
    simp
  · intro C'' hPrimesEqBy_2
    obtain ⟨-, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨-, hC'', hS'', Ψ, hHCHS, hΨ⟩ := hPrimesEqBy_2
    have hMatrixIdentity_33 := hsymmCoeffConditionEq hS.genusInProof_2 hS.root hg hu hiso.1 hHCHS.1 hΦ hΨ
    refine (hS.genusInProof R g C' hC').2.2.1 C'' hC'' (hS''.trans hS'.symm) ?_
    rw [← hHCHS.2, ← hiso.2, hMatrixIdentity_33]
  · intro R' _ ρ
    obtain ⟨hb, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((hS.genusInProof_2 R).2 1).2 Φ hiso.1).2.2.1 R' ρ
    have hiso' := ((hS.genusInProof R g C hvImpl).2.2.2.2.2.1 R' ρ).2.2.2.2 C' 1 Φ Φ' hC' hiso latticeInProof_18 hcomm
    rw [map_one] at hiso'
    refine ⟨fun h hh => by simp [hb h hh], ((hS.genusInProof R g C' hC').2.2.2.2.2.1 R' ρ).1, hS', Φ', hiso', ?_⟩
    rw [hahnSeriesCoeffSumEq, hcomm, hΦ]
    ext n
    simp [HahnSeries.coeff_single]
  · intro C' Φ hC' hiso hf
    have hmem : C'.f (2 * g) ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := by
      rw [hiso.2]
      exact subsetAdjoinMem C' _
    obtain ⟨x, hx, polynomialAeval_27⟩ := Subalgebra.mem_map.1 hmem
    rw [hf] at polynomialAeval_27
    replace polynomialAeval_27 : Φ x = single (-(2 * g : ℕ) : ℤ) 1 := polynomialAeval_27
    have hxs : x = Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) := by rw [AlgEquiv.eq_symm_apply]; exact polynomialAeval_27
    have hsymm : CoeffCondition_4 1⁻¹ Φ.symm := (((hS.genusInProof_2 R).2 1).2 Φ hiso.1).1
    obtain ⟨hlowImpl, htop⟩ := hsymm (-(2 * g : ℕ) : ℤ) (single (-(2 * g : ℕ) : ℤ) 1) fun m hm => by
      rw [HahnSeries.coeff_single_of_ne hm.ne]
    rw [← hxs] at hlowImpl htop
    simp only [inv_one, one_zpow, Units.val_one, HahnSeries.coeff_single_same, mul_one] at htop
    let b : Fin (2 * g) → R := fun h => if h.1 ∈ C.cardLeDistBound then 0 else x.coeff (-(h.1 : ℤ))
    have hfnImpl : C.instMulIdentityCard b = x := by
      have hsum := (hS.genusInProof R g C hvImpl).1 x |>.1 hx
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (2 * g + 1)) _ (fun l hl => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hl'
        exact hl (by
          show x.coeff _ • C.f l = 0
          rw [hlowImpl _ (by omega), zero_smul]))] at hsum
      rw [Finset.sum_range_succ, htop, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [hsum, MvPolynomialPolynomialConstBallData.instMulIdentityCard]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h.1 ∈ C.cardLeDistBound
      · simp [b, hh, hvImpl.zero _ hh]
      · simp [b, hh]
    refine ⟨b, ⟨fun h hh => by simp [b, hh], hC', rfl, Φ, hiso, ?_⟩, ?_⟩ <;> rw [hfnImpl, polynomialAeval_27]

end Arithmetic.MilnorWood.GenusImpl.NormalForms
