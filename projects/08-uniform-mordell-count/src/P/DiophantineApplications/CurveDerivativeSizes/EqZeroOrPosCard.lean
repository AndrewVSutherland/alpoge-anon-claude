module

public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition7
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Polynomial

private theorem powerSeriesIdentity_8 {E : Type*} [Field E] (P : (PowerSeries E)[X])
    (a : PowerSeries E) :
    PowerSeries.constantCoeff (P.eval a) =
      (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
  rw [eval_map, eval₂_hom]

private theorem dDvdEval {A : Type*} [CommRing A] (P : A[X]) (d a : A)
    (h : ∀ i, d ∣ P.coeff i) : d ∣ P.eval a := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

private theorem lagrangeIdentity {E A : Type*} [Field E] [CharZero E] [CommRing A] (φ : E →+* A)
    (n e e' : ℕ) (he : e ∈ Finset.range (n + 1)) (heImpl : e' ∈ Finset.range (n + 1)) :
    ((Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ).eval (φ (e' : E)) =
      if e = e' then 1 else 0 := by
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [eval_map, eval₂_hom]
  split_ifs with h
  · subst h
    rw [Lagrange.eval_basis_self hinj he, map_one]
  · rw [Lagrange.eval_basis_of_ne h heImpl, map_zero]

private theorem qEqRange {E A : Type*} [Field E] [CharZero E] [CommRing A] [IsDomain A]
    (φ : E →+* A) (n : ℕ) (Q : A[X]) (hQ : Q.natDegree ≤ n) :
    Q = ∑ e ∈ Finset.range (n + 1), C (Q.eval (φ (e : E))) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ := by
  classical
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((Finset.range (n + 1)).image fun e : ℕ => φ (e : E)) ?_ ?_
  · intro x hx
    obtain ⟨e', heImpl, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, lagrangeIdentity φ n e' e' heImpl heImpl]
      simp
    · intro e he hNeInProof
      rw [eval_mul, lagrangeIdentity φ n e e' he heImpl]
      simp [hNeInProof]
    · intro h
      exact absurd heImpl h
  · have hi : Function.Injective fun e : ℕ => φ (e : E) := φ.injective.comp Nat.cast_injective
    rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (Nat.lt_succ_of_le (max_le hQ ?_))
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, Lagrange.natDegree_basis hinj he, Finset.card_range, Nat.add_sub_cancel]

private theorem normStrictBound_4 {E : Type*} [Field E] (P : (PowerSeries E)[X]) (a : PowerSeries E)
    (L N : ℕ) (hL : 0 < L) (hN : P.natDegree ≤ N) (hlead : IsUnit (P.coeff N))
    (ha : PowerSeries.X ^ L ∣ P.eval a) (hd : IsUnit (P.derivative.eval a)) :
    ∃ σ, P.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - a := by
  obtain ⟨w, hw⟩ := hlead
  have hmonImpl : (C (↑w⁻¹ : PowerSeries E) * P).Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one N ((natDegree_C_mul_le _ _).trans hN) ?_
    rw [coeff_C_mul, ← hw, Units.inv_mul]
  have derivInProof_3 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  obtain ⟨σ, hσ, hAdjoinRootIdentity⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (C (↑w⁻¹ : PowerSeries E) * P) hmonImpl a
    (by
      rw [Ideal.mem_span_singleton, eval_mul, eval_C]
      exact dvd_mul_of_dvd_right (derivInProof_3.trans ha) _)
    (by rw [derivative_C_mul, eval_mul, eval_C]; exact ((Units.isUnit _).mul hd).map _)
  have subringInProof_502 : P.eval σ = 0 := by
    have h0 := hσ.eq_zero
    rw [eval_mul, eval_C] at h0
    exact (Units.mul_right_eq_zero _).mp h0
  refine ⟨σ, subringInProof_502, ?_⟩
  obtain ⟨k, hk⟩ := binomExpansion P σ (a - σ)
  rw [add_sub_cancel, subringInProof_502, zero_add] at hk
  have hc : PowerSeries.constantCoeff σ = PowerSeries.constantCoeff a := by
    have h1 := Ideal.mem_span_singleton.mp hAdjoinRootIdentity
    rwa [PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at h1
  have hunit : IsUnit (P.derivative.eval σ + k * (a - σ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff] at hd ⊢
    rwa [map_add, map_mul, map_sub, hc, sub_self, mul_zero, add_zero, powerSeriesIdentity_8, hc,
      ← powerSeriesIdentity_8]
  have hfac : P.eval a = (a - σ) * (P.derivative.eval σ + k * (a - σ)) := by
    rw [hk]
    ring
  rw [hfac] at ha
  rw [← neg_sub, dvd_neg]
  exact hunit.dvd_mul_right.mp ha


private theorem powerSeriesIdentity_63 (E : Type) [Field E] (ι : Type) [Fintype ι]
    (u : ι → PowerSeries E) (D₀ : ℕ) :
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ 0 ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ DegreeLe W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0 := by
  refine ⟨fun j => PowerSeries.C (PowerSeries.constantCoeff (u j)), fun j => ?_⟩
  refine ⟨by rw [pow_zero]; exact one_dvd _, by simp,
    (X - C (PowerSeries.constantCoeff (u j))).map C, ?_, ⟨?_, fun i => ?_⟩, ?_⟩
  · intro h
    have h1 := congrArg (fun P : E[X][X] => P.coeff 1) h
    simp [coeff_X_one] at h1
  · refine natDegree_map_le.trans ?_
    rw [natDegree_X_sub_C]
    nlinarith
  · rw [coeff_map, natDegree_C]
    exact Nat.zero_le _
  · rw [eval₂_map]
    simp [coeToPowerSeries.ringHom_apply, coe_C]

theorem eqZeroOrPosCard : CharZeroPowerSeriesCondition_2 := by
  intro E _ _ ι _ u D₀ L p r hinj hNeInProof powerSeries_69
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact powerSeriesIdentity_63 E ι u D₀
  set n := Fintype.card ι
  have hsn : ∀ e ∈ Finset.range (n + 1), e ≤ n := fun e he =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have hInjectiveEqRingHom_2 : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  have hMinpolyEqBy : ∀ e ∈ Finset.range (n + 1),
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).natDegree = n := by
    intro e he
    rw [Lagrange.natDegree_basis hInjectiveEqRingHom_2 he, Finset.card_range, Nat.add_sub_cancel]
  obtain ⟨recInl, idealAbsNorm_16⟩ : ∃ recInl : ℕ → E[X], recInl = fun e => ∏ e' ∈ (Finset.range (n + 1)).erase e, r e' :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E[X], R = ∏ e ∈ Finset.range (n + 1), r e := ⟨_, rfl⟩
  have hRecInlIdentity_3 : ∀ e ∈ Finset.range (n + 1), r e * recInl e = R := fun e he => by
    rw [idealAbsNorm_16, hR, Finset.mul_prod_erase _ _ he]
  have hDegreeLeMul : ∀ e ∈ Finset.range (n + 1), (recInl e).natDegree ≤ n * D₀ := by
    intro e he
    rw [idealAbsNorm_16]
    refine le_trans (natDegree_prod_le _ _) (le_trans (Finset.sum_le_card_nsmul _ _ D₀ fun e' heImpl =>
      (powerSeries_69 e' (hsn e' (Finset.mem_of_mem_erase heImpl))).2.2.1) ?_)
    rw [Finset.card_erase_of_mem he, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel]
  obtain ⟨W, hW⟩ : ∃ W : E[X][X], W = ∑ e ∈ Finset.range (n + 1), C (p e * recInl e) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map C := ⟨_, rfl⟩
  obtain ⟨submoduleInProof_3, hWt⟩ : ∃ submoduleInProof_3 : (PowerSeries E)[X], submoduleInProof_3 = ∑ e ∈ Finset.range (n + 1),
      C ((p e : PowerSeries E) * (recInl e : PowerSeries E)) *
        (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map PowerSeries.C :=
    ⟨_, rfl⟩
  have hcomp : coeToPowerSeries.ringHom.comp (C : E →+* E[X]) =
      (PowerSeries.C : E →+* PowerSeries E) := by
    ext c
    simp [coeToPowerSeries.ringHom_apply, coe_C]
  have hCoeToPowerSeriesEqSubmodule : W.map coeToPowerSeries.ringHom = submoduleInProof_3 := by
    simp only [hW, hWt, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map, hcomp,
      map_mul, coeToPowerSeries.ringHom_apply]
  have hSubmoduleEqBy_47 : submoduleInProof_3.natDegree ≤ n := by
    rw [hWt]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_map_le.trans (hMinpolyEqBy e he).le
  have hSubmoduleIdentity_99 : ∀ e' ∈ Finset.range (n + 1), submoduleInProof_3.eval (PowerSeries.C (e' : E)) =
      (p e' : PowerSeries E) * (recInl e' : PowerSeries E) := by
    intro e' heImpl
    rw [hWt, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, lagrangeIdentity (PowerSeries.C : E →+* PowerSeries E) n e' e' heImpl heImpl]
      simp
    · intro e he hNeInProof
      rw [eval_mul, lagrangeIdentity (PowerSeries.C : E →+* PowerSeries E) n e e' he heImpl]
      simp [hNeInProof]
    · intro h
      exact absurd heImpl h
  obtain ⟨f, hf⟩ : ∃ f : (PowerSeries E)[X], f = Lagrange.nodal Finset.univ u := ⟨_, rfl⟩
  have hfdegImpl : f.natDegree = n := by rw [hf, Lagrange.natDegree_nodal, Finset.card_univ]
  have hfnImpl : f.coeff n = 1 := by
    rw [← hfdegImpl]
    exact hf ▸ Lagrange.nodal_monic
  obtain ⟨pairIdentity, rEqZero⟩ : ∃ pairIdentity : PowerSeries E, pairIdentity = ∏ j, -u j := ⟨_, rfl⟩
  have hEvalEqPairIdentity : f.eval 0 = pairIdentity := by
    rw [hf, Lagrange.eval_nodal, rEqZero]
    simp only [zero_sub]
  have hPowerSeriesDistinct_6 : PowerSeries.constantCoeff pairIdentity ≠ 0 := by
    rw [rEqZero, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [map_neg]
    exact neg_ne_zero.mpr (by simpa using hNeInProof j 0 (Nat.zero_le _))
  have hIsUnitEqBy_32 : IsUnit pairIdentity := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr hPowerSeriesDistinct_6
  have houseCoeff : PowerSeries.constantCoeff (R : PowerSeries E) = 1 := by
    rw [constantCoeff_coe, hR, coeff_zero_prod]
    exact Finset.prod_eq_one fun e he => (powerSeries_69 e (hsn e he)).1
  obtain ⟨D, hD⟩ : ∃ D : (PowerSeries E)[X], D = C pairIdentity * submoduleInProof_3 - C (R : PowerSeries E) * f :=
    ⟨_, rfl⟩
  have hNatDegreeIdentity_6 : D.natDegree ≤ n := by
    rw [hD]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hSubmoduleEqBy_47) ?_)
    exact (natDegree_C_mul_le _ _).trans hfdegImpl.le
  have hDe : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.X ^ L ∣ D.eval (PowerSeries.C (e : E)) := by
    intro e he
    have h1 := (powerSeries_69 e (hsn e he)).2.2.2
    have h2 : D.eval (PowerSeries.C (e : E)) = -(recInl e : PowerSeries E) *
        ((r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) -
          (p e : PowerSeries E) * ∏ j, -u j) := by
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hSubmoduleIdentity_99 e he, hf, Lagrange.eval_nodal,
        map_natCast, ← hRecInlIdentity_3 e he, Polynomial.coe_mul, ← rEqZero]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right h1 _
  have hDrestrict : ∀ i, PowerSeries.X ^ L ∣ D.coeff i := by
    intro i
    rw [qEqRange (PowerSeries.C : E →+* PowerSeries E) n D hNatDegreeIdentity_6, finsetSum_coeff]
    exact Finset.dvd_sum fun e he => by
      rw [coeff_C_mul]
      exact dvd_mul_of_dvd_left (hDe e he) _
  have derivInProof_3 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  have hlead : IsUnit (submoduleInProof_3.coeff n) := by
    have h1 := PowerSeries.X_dvd_iff.mp (derivInProof_3.trans (hDrestrict n))
    rw [hD, coeff_sub, coeff_C_mul, coeff_C_mul, hfnImpl, mul_one, map_sub, map_mul, houseCoeff] at h1
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  have hex : ∀ j, ∃ σ, submoduleInProof_3.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - u j := by
    intro j
    refine normStrictBound_4 submoduleInProof_3 (u j) L n hL hSubmoduleEqBy_47 hlead ?_ ?_
    · have h1 := dDvdEval D _ (u j) hDrestrict
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hf,
        Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero, sub_zero] at h1
      exact hIsUnitEqBy_32.dvd_mul_left.mp h1
    · have h1 := dDvdEval (derivative D) _ (u j) fun i => by
        rw [coeff_derivative]
        exact dvd_mul_of_dvd_left (hDrestrict (i + 1)) _
      have h2 := PowerSeries.X_dvd_iff.mp (derivInProof_3.trans h1)
      have hfd : PowerSeries.constantCoeff ((derivative f).eval (u j)) ≠ 0 := by
        rw [hf, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
          Lagrange.eval_nodal, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        rw [map_sub, sub_ne_zero]
        exact fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm
      rw [hD, derivative_sub, derivative_C_mul, derivative_C_mul, eval_sub, eval_mul, eval_C,
        eval_mul, eval_C, map_sub, map_mul, map_mul, houseCoeff, one_mul, sub_eq_zero] at h2
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      rw [h0, mul_zero] at h2
      exact hfd h2.symm
  choose σ hσ using hex
  refine ⟨σ, fun j => ⟨(hσ j).2, ?_, W, ?_, ⟨?_, fun i => ?_⟩, ?_⟩⟩
  · have h1 := PowerSeries.X_dvd_iff.mp (derivInProof_3.trans (hσ j).2)
    rwa [map_sub, sub_eq_zero] at h1
  · intro h
    have h1 : submoduleInProof_3 = 0 := by rw [← hCoeToPowerSeriesEqSubmodule, h, Polynomial.map_zero]
    rw [h1, coeff_zero] at hlead
    exact not_isUnit_zero hlead
  · rw [hW]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_map_le.trans ((hMinpolyEqBy e he).le.trans ?_)
    nlinarith
  · rw [hW, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    refine natDegree_mul_le.trans ?_
    have h1 := (powerSeries_69 e (hsn e he)).2.1
    have h2 := hDegreeLeMul e he
    nlinarith
  · rw [← eval_map, hCoeToPowerSeriesEqSubmodule]
    exact (hσ j).1

end Corollaries.Curves
