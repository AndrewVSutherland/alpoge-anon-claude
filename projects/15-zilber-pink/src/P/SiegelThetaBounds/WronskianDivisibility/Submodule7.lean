import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.SiegelThetaBounds.WronskianDivisibility.OptionEquivLeftPderiv

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.FactorizationProdApplyDivXEqZeroTheory
open Polynomial
theorem mvPolynomialEqAlgebraMap_4 {σ A : Type} [CommRing A] [Algebra (MvPolynomial σ ℂ) A] {e : ℕ} {x : A} {p : (MvPolynomial σ ℂ)[X]} (p0 : p ≠ 0)
    (p1 : p.natDegree ≤ e) (p2 : matrixInProof_16 e p) (p3Impl : aeval x p = 0) (k : Fin (e + 1)) : ∃ c : Fin (e + 1) → MvPolynomial σ ℂ,
      (∀ j, (c j).totalDegree ≤ e) ∧ ∑ j, algebraMap _ A (c j) * x ^ (j : ℕ) = algebraMap _ A p.leadingCoeff * x * x ^ (k : ℕ) := by
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ : ∃ q : (MvPolynomial σ ℂ)[X], q.natDegree < e + 1 ∧ matrixInProof_16 e q ∧
      aeval x q = algebraMap _ A p.leadingCoeff * x ^ ((k : ℕ) + 1) := by
    obtain l | l := (Nat.lt_succ_iff.1 k.2).lt_or_eq
    · refine ⟨monomial (k + 1) p.leadingCoeff, (natDegree_monomial_le _).trans_lt (by omega), fun i => ?_, aeval_monomial _⟩
      rw [coeff_monomial]
      split_ifs
      exacts [p2 _, by simp]
    · have a := congrArg (aeval x) (p * X ^ (e + 1 - p.natDegree)).eraseLead_add_monomial_natDegree_leadingCoeff
      have d : (p * X ^ (e + 1 - p.natDegree)).natDegree = e + 1 := by rw [natDegree_mul_X_pow _ p0]; omega
      refine ⟨-(p * X ^ (e + 1 - p.natDegree)).eraseLead, ?_, fun i => ?_, ?_⟩
      · rw [natDegree_neg]
        exact (eraseLead_natDegree_le _).trans_lt (by omega)
      · rw [coeff_neg, MvPolynomial.totalDegree_neg, eraseLead_coeff, coeff_mul_X_pow']
        split_ifs
        exacts [by simp, p2 _, by simp]
      · rw [map_add, aeval_monomial, d, leadingCoeff_mul_X_pow, map_mul, p3Impl, zero_mul] at a
        rw [map_neg, l]
        linear_combination -a
  refine ⟨fun j => q.coeff j, fun j => q2Impl j, ?_⟩
  rw [mul_assoc, ← pow_succ', ← q3Impl, aeval_eq_sum_range' q1Impl, Finset.sum_range]
  simp only [Algebra.smul_def]
theorem rNeTotalDegree {n e : ℕ} {κ A : Type} [Fintype κ] [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra (MvPolynomial (Fin n) ℂ) A]
    (hC : ∀ c, algebraMap (MvPolynomial (Fin n) ℂ) A (.C c) = algebraMap ℂ A c)
    (inj : ∀ r, algebraMap (MvPolynomial (Fin n) ℂ) A r = 0 → r = 0) {φ : κ → A}
    (h : ∀ i, ∃ p : (MvPolynomial (Fin n) ℂ)[X], p ≠ 0 ∧ p.natDegree ≤ e ∧ matrixInProof_16 e p ∧ aeval (φ i) p = 0) :
    ∀ P : MvPolynomial κ ℂ, MvPolynomial.aeval φ P ≠ 0 → ∃ r : MvPolynomial (Fin n) ℂ, r ≠ 0 ∧
      r.totalDegree ≤ (e + 1) ^ Fintype.card κ * (Fintype.card κ * e + e) * P.totalDegree ∧ MvPolynomial.aeval φ P ∣ algebraMap _ A r := by
  classical
  choose p p0 p1 p2 p3Impl using h
  choose a c1 c2 using fun i => mvPolynomialEqAlgebraMap_4 (p0 i) (p1 i) (p2 i) (p3Impl i)
  obtain ⟨b, hb⟩ : ∃ b : (κ → Fin (e + 1)) → A, ∀ ν, b ν = ∏ i, φ i ^ (ν i : ℕ) := ⟨_, fun _ => rfl⟩
  have b0Impl : b ≠ 0 := fun z => by simpa [hb] using congrFun z 0
  have tendstoGtAtTop : ∀ i, InlCondition (σ := Fin n) b e (algebraMap _ A (p i).leadingCoeff * φ i) := fun i =>
    ⟨.of fun ν μ => ∑ j, if μ = Function.update ν i j then a i (ν i) j else 0, fun ν μ =>
      MvPolynomial.totalDegree_finsetSum_le fun j _ => by
        split_ifs
        exacts [c1 _ _ _, by simp], funext fun ν => by
      have u : ∀ j, b (Function.update ν i j) = φ i ^ (j : ℕ) * ∏ l ∈ Finset.univ.erase i, φ l ^ (ν l : ℕ) := fun j => by
        rw [hb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun l m => by rw [Function.update_of_ne (Finset.ne_of_mem_erase m)])
      have v := u (ν i)
      rw [Function.update_eq_self] at v
      rw [Pi.smul_apply, v, smul_eq_mul, ← mul_assoc, ← c2]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_sum, Finset.sum_mul, apply_ite (algebraMap _ A),
        map_zero, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, u, mul_assoc]⟩
  have dg : ∀ s : Finset κ, (∏ j ∈ s, (p j).leadingCoeff).totalDegree ≤ Fintype.card κ * e := fun s =>
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun j _ => p2 j _).trans
      (Nat.mul_le_mul_right e s.card_le_univ))
  have r1 : ∀ i, InlCondition (σ := Fin n) b (Fintype.card κ * e + e) (algebraMap _ _ (∏ j, (p j).leadingCoeff) * φ i) := fun i => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc]
    exact (inlCondition_12 (dg _)).mul (tendstoGtAtTop i)
  have hc := (dg Finset.univ).trans (Nat.le_add_right _ e)
  have D0Impl := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => leadingCoeff_ne_zero.2 (p0 i)
  generalize ∏ j, (p j).leadingCoeff = D at r1 hc D0Impl
  generalize Fintype.card κ * e + e = c at r1 hc ⊢
  have r2 : ∀ (ν : κ → ℕ) (s : Finset κ), InlCondition (σ := Fin n) b (c * ∑ i ∈ s, ν i) (∏ i ∈ s, (algebraMap _ _ D * φ i) ^ ν i) := fun ν s => by
    induction s using Finset.induction_on with
    | empty => simpa using inlCondition_12 (σ := Fin n) (b := b) (r := 1) (e := 0) (by simp)
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add]; exact ((r1 i).pow _).mul ih
  intro P y0Impl
  have addBound : InlCondition (σ := Fin n) b (c * P.totalDegree) (algebraMap _ _ D ^ P.totalDegree * MvPolynomial.aeval φ P) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_induction _ _ (fun _ _ => InlCondition.add) (by simpa using inlCondition_12 (σ := Fin n) (b := b) (r := 0) (by simp))
      fun ν hν => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (MvPolynomial.le_totalDegree hν)
    convert ((r2 ν ν.support).mul ((inlCondition_12 (r := D) hc).pow k)).mul (inlCondition_12 (MvPolynomial.totalDegree_C (P.coeff ν)).le) using 1
    · rw [hk, mul_add]
      rfl
    · rw [hk, pow_add, hC]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      ring
  obtain ⟨r, tendstoGtAtTop, zMod_4, hz⟩ := addBound.mulIdentity_10 b0Impl (mul_ne_zero (pow_ne_zero _ (mt (inj D) D0Impl)) y0Impl)
  exact ⟨r, tendstoGtAtTop, by rwa [Fintype.card_fun, Fintype.card_fin, ← mul_assoc] at zMod_4, (dvd_mul_left _ _).trans hz⟩
end PureShimura.H.FactorizationProdApplyDivXEqZeroTheory

namespace PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory
open Matrix MvPolynomial
theorem submoduleInProof_492 : PureShimuraBounds.submoduleInProof_11.MatrixConditionIsDomainCondition := by
  intro A _ _ N R _ h1 κ _ φ I submoduleInProof_30 factorialBoundIdentity hk h2 h3
  have sz : (submoduleInProof_30 + 1) ^ Fintype.card κ * (Fintype.card κ * submoduleInProof_30 + submoduleInProof_30) ≤ PureShimuraBounds.A 30 submoduleInProof_30 := by
    have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
    have : Fintype.card κ ≤ submoduleInProof_30 := le_self_add.trans hk
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  let j : MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] Polynomial A := aeval fun i => Polynomial.C ((φ ∘ I) i) * Polynomial.X
  letI := j.toRingHom.toAlgebra
  have key : ∀ (r : MvPolynomial (Fin (N + 1)) ℂ) y, R.Flat r.totalDegree y → Polynomial.C y ∣ j r → r = 0 := fun r y hy h => by
    rw [← sum_homogeneousComponent r] at h ⊢
    refine Finset.sum_eq_zero fun i hi => fEqZero_6 (h1 _ h2) i _ (homogeneousComponent_isHomogeneous i r) ?_
    obtain ⟨z, hz⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 h i
    simp only [j, map_sum, hom _ (homogeneousComponent_isHomogeneous _ r), Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, if_pos hi] at hz
    exact hz ▸ flatInProof_2 (fun w hw => hy w (hw.trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))) z
  have al : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (N + 1)) ℂ), p ≠ 0 ∧ p.natDegree ≤ submoduleInProof_30 ∧ H.FactorizationProdApplyDivXEqZeroTheory.matrixInProof_16 submoduleInProof_30 p ∧
      Polynomial.aeval (Polynomial.C (φ a) * Polynomial.X) p = 0 := fun a => by
    obtain ⟨e, l, P, P0, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := h3 a
    replace l := colIdentityMemValuationSubring.totalDegree_le.trans l
    refine ⟨optionEquivLeft ℂ _ P, (map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 P0, (natDegree_optionEquivLeft _ _).trans_le
      ((degreeOf_le_totalDegree _ _).trans l), fun i => (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans l, ?_⟩
    have := hom (fun o : Option _ => φ (o.elim a I)) colIdentityMemValuationSubring
    rw [BinaryPolynomialImpl, map_zero, zero_mul] at this
    exact (DFunLike.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom j.toRingHom _).comp (optionEquivLeft ℂ _).toRingEquiv.toRingHom)
      (g := (aeval _).toRingHom) (fun c => by simp [j]) fun o => by cases o <;> simp [j]) P).trans this
  have hc := H.FactorizationProdApplyDivXEqZeroTheory.rNeTotalDegree j.commutes (fun r e => key r 0 (fun w _ => (matrixIdentity_159 R w).map_zero) (Dvd.intro 0 ((mul_zero _).trans e.symm))) al
  generalize (submoduleInProof_30 + 1) ^ Fintype.card κ * (Fintype.card κ * submoduleInProof_30 + submoduleInProof_30) = c at hc sz
  refine ⟨c, sz, fun e P colIdentityMemValuationSubring BinaryPolynomialImpl => by_contra fun y0Impl => ?_⟩
  have := hc P
  rw [hom φ colIdentityMemValuationSubring] at this
  obtain ⟨r, tendstoGtAtTop, r1, r2⟩ := this (mul_ne_zero (Polynomial.C_ne_zero.2 y0Impl) (pow_ne_zero _ Polynomial.X_ne_zero))
  exact tendstoGtAtTop (key r _ (fun w hw => BinaryPolynomialImpl w (hw.trans (r1.trans (Nat.mul_le_mul_left c colIdentityMemValuationSubring.totalDegree_le)))) (dvd_of_mul_right_dvd r2))
end PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory
