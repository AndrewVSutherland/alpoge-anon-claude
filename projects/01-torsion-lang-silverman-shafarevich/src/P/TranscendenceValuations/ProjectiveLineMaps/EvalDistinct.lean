import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalBivariate
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomialIdeal
import P.TranscendenceValuations.ProjectiveLineMaps.SetupSplits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem evalEqBivariate (G : L[X][X]) (y : L) :
    G.eval (Polynomial.C y) = (Bivariate.swap G).map (evalRingHom y) := by
  have hc : (evalRingHom y).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id,
      eval_monomial, Polynomial.map_C]
    simp

theorem evalBoundInProof_16 (G : L[X][X]) (y : L) :
    (G.eval (Polynomial.C y)).natDegree ≤ mvPolynomialLeOne G := by
  rw [evalEqBivariate]
  exact natDegree_map_le

theorem submoduleNeZero_7 {m : ℕ} {submoduleInProof : L[X][X]} (h : IrreducibleSubmoduleCondition m submoduleInProof) (y : L) :
    submoduleInProof.eval (Polynomial.C y) ≠ 0 := by
  rw [evalEqBivariate]
  exact submoduleNeZero (bivariateIffSubmodule.mpr h) y

theorem natDegreeEqCard_9 {p : L[X]} (hp : p ≠ 0) {S : Finset L} (hS : ∀ a, a ∈ S ↔ p.eval a = 0)
    (hdegImpl : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ p = Polynomial.C p.leadingCoeff * ∏ a ∈ S, (X - Polynomial.C a) := by
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    exact (mem_roots hp).2 ((hS a).1 ha)
  have h1 : S.card ≤ Multiset.card p.roots := by
    simpa using Multiset.card_le_card hle
  have h2 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by simp only [Finset.card_val]; omega)
  have hr : Multiset.card p.roots = p.natDegree := by omega
  refine ⟨by omega, ?_⟩
  symm
  rw [Finset.prod_eq_multiset_prod, heq]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr

theorem detLeMul_5 {k d : ℕ} (M : Matrix (Fin k) (Fin k) L[X][X])
    (hM : ∀ i j, mvPolynomialLeOne (M i j) ≤ d) : mvPolynomialLeOne M.det ≤ k * d := by
  unfold mvPolynomialLeOne
  rw [Matrix.det_apply, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (Bivariate.swap (M (σ i) i)).natDegree ≤ ∑ _i : Fin k, d :=
        Finset.sum_le_sum (fun i _ => hM _ _)
    _ = k * d := by simp

theorem sylvesterLeD_2 {m1 prodEqMul : ℕ} (F G : L[X][X][X]) (d : ℕ)
    (hF : ∀ k, mvPolynomialLeOne (F.coeff k) ≤ d) (hG : ∀ k, mvPolynomialLeOne (G.coeff k) ≤ d) (i j : Fin (m1 + prodEqMul)) :
    mvPolynomialLeOne (sylvester F G m1 prodEqMul i j) ≤ d := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG _
    · simp [mvPolynomialLeOne]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · simp [mvPolynomialLeOne]

end C

theorem evalDistinct_5 {m : ℕ} {evalDistinct_39 evalDistinct_40 : L[X][X]} (h1 : IrreducibleSubmoduleCondition m evalDistinct_39) (h2 : IrreducibleSubmoduleCondition m evalDistinct_40) :
    ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
      ∀ x : L, FullImpl evalDistinct_39 evalDistinct_40 x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * primrecGtUnpair_2 evalDistinct_39 evalDistinct_40 x := by
  classical
  obtain ⟨F, hArgIdentity⟩ : ∃ F : L[X][X][X], F = evalDistinct_39.map (Polynomial.C : L[X] →+* L[X][X]) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : L[X][X][X],
      G = evalDistinct_40.map (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) := ⟨_, rfl⟩
  obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R : L[X][X], R = resultant F G (natDegreeInProof_2 evalDistinct_39) (natDegreeInProof_2 evalDistinct_40) := ⟨_, rfl⟩
  obtain ⟨n, natDegreeInProof_33⟩ : ∃ n : ℕ, n = natDegreeInProof_2 evalDistinct_39 * mvPolynomialLeOne evalDistinct_40 := ⟨_, rfl⟩
  have hm : 1 ≤ m := le_trans h1.2.1 h1.2.2.1
  have hm2Impl : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hnpos : 0 < n := natDegreeInProof_33 ▸ Nat.mul_pos h1.2.2.2.1 h2.2.1
  have hF : ∀ k, mvPolynomialLeOne (F.coeff k) ≤ mvPolynomialLeOne evalDistinct_39 := by
    intro k
    rw [hArgIdentity, coeff_map]
    unfold mvPolynomialLeOne
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact (C.coeffIff_6.mp le_rfl) k
  have hG : ∀ k, mvPolynomialLeOne (G.coeff k) ≤ mvPolynomialLeOne evalDistinct_39 := by
    intro k
    rw [hGdef, coeff_map, coe_mapRingHom]
    unfold mvPolynomialLeOne
    rw [Bivariate.swap_map_C, natDegree_C]
    exact Nat.zero_le _
  have hR : mvPolynomialLeOne R ≤ (natDegreeInProof_2 evalDistinct_39 + natDegreeInProof_2 evalDistinct_40) * mvPolynomialLeOne evalDistinct_39 := by
    rw [hSubmoduleConditionEqMaxSubmodule]
    exact C.detLeMul_5 _ (C.sylvesterLeD_2 F G _ hF hG)
  have hbound : (natDegreeInProof_2 evalDistinct_39 + natDegreeInProof_2 evalDistinct_40) * mvPolynomialLeOne evalDistinct_39 ≤ 2 * m ^ 2 := by
    calc (natDegreeInProof_2 evalDistinct_39 + natDegreeInProof_2 evalDistinct_40) * mvPolynomialLeOne evalDistinct_39 ≤ (m + m) * m :=
          Nat.mul_le_mul (Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2) h1.2.2.1
      _ = 2 * m ^ 2 := by ring
  have hQ : ∀ k, (R.coeff k).natDegree ≤ 2 * m ^ 2 := fun k =>
    (C.coeffIff_6.mp (hR.trans hbound)) k
  refine ⟨Polynomial.C (n : L) * X * R.coeff n + R.coeff (n - 1), R.coeff n, ?_, ?_, ?_⟩
  · have e1 : (Polynomial.C (n : L) * X * R.coeff n).natDegree ≤ 1 + 2 * m ^ 2 :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) (hQ n))
    have e2 := hQ (n - 1)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · have := hQ n
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨pairIdentity, rEqZero⟩ : ∃ pairIdentity : L[X], pairIdentity = ringHomBound evalDistinct_39 x := ⟨_, rfl⟩
  have hPairIdentityDistinct_2 : pairIdentity ≠ 0 := rEqZero ▸ C.submoduleNeZero h1 x
  obtain ⟨S1, hPts_2⟩ : ∃ S1 : Finset L, S1 = pts evalDistinct_39 x := ⟨_, rfl⟩
  have hS1 : ∀ y, y ∈ S1 ↔ pairIdentity.eval y = 0 := fun y => by
    rw [hPts_2, rEqZero]
    unfold pts
    rw [Multiset.mem_toFinset, mem_roots (rEqZero ▸ hPairIdentityDistinct_2), IsRoot.def]
  have hcard1 : S1.card = natDegreeInProof_2 evalDistinct_39 := hPts_2 ▸ hx1
  obtain ⟨-, hfac1⟩ := C.natDegreeEqCard_9 hPairIdentityDistinct_2 hS1
    (by rw [hcard1, rEqZero]; unfold ringHomBound; exact natDegree_map_le)
  obtain ⟨g, hg⟩ : ∃ g : L → L[X], ∀ y, g y = ringHomBound (Bivariate.swap evalDistinct_40) y := ⟨_, fun _ => rfl⟩
  have hgne : ∀ y, g y ≠ 0 := fun y => (hg y) ▸ C.submoduleNeZero (C.bivariateIffSubmodule.mpr h2) y
  obtain ⟨S2Impl, hPtsBivariate⟩ : ∃ S2Impl : L → Finset L, ∀ y, S2Impl y = pts (Bivariate.swap evalDistinct_40) y :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ y x', x' ∈ S2Impl y ↔ (g y).eval x' = 0 := fun y x' => by
    rw [hPtsBivariate, hg]
    unfold pts
    rw [Multiset.mem_toFinset, mem_roots (hg y ▸ hgne y), IsRoot.def]
  have hcard2 : ∀ y ∈ S1, (S2Impl y).card = mvPolynomialLeOne evalDistinct_40 := by
    intro y hy
    rw [hPtsBivariate]
    exact hx2 y (hPts_2 ▸ hy)
  have hfac2 : ∀ y ∈ S1,
      g y = Polynomial.C (g y).leadingCoeff * ∏ a ∈ S2Impl y, (X - Polynomial.C a) := fun y hy =>
    (C.natDegreeEqCard_9 (hgne y) (hS2 y)
      (by rw [hcard2 y hy, hg]; unfold ringHomBound; exact natDegree_map_le)).2
  have hc : (evalRingHom x).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  have hF' : F.map (Polynomial.mapRingHom (evalRingHom x)) = pairIdentity.map Polynomial.C := by
    rw [hArgIdentity, rEqZero]
    unfold ringHomBound
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => by simp
  have hG' : G.map (Polynomial.mapRingHom (evalRingHom x)) = evalDistinct_40 := by
    rw [hGdef, Polynomial.map_map]
    have : (Polynomial.mapRingHom (evalRingHom x)).comp
        (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) = RingHom.id L[X] :=
      RingHom.ext fun c => by simp [hc]
    rw [this, Polynomial.map_id]
  have hGenIdentity : R.map (evalRingHom x) = resultant (pairIdentity.map Polynomial.C) evalDistinct_40 (natDegreeInProof_2 evalDistinct_39) (natDegreeInProof_2 evalDistinct_40) := by
    have h := resultant_map_map F G (natDegreeInProof_2 evalDistinct_39) (natDegreeInProof_2 evalDistinct_40) (Polynomial.mapRingHom (evalRingHom x))
    rw [hF', hG', coe_mapRingHom] at h
    rw [h, hSubmoduleConditionEqMaxSubmodule]
  have hPairIdentityEqPolynomial : pairIdentity.map Polynomial.C = Polynomial.C (Polynomial.C pairIdentity.leadingCoeff) *
      ∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a)) := by
    conv_lhs => rw [hfac1]
    simp [Polynomial.map_prod]
  have hPolynomialEqNatDegree : (∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a) : L[X][X])).natDegree = natDegreeInProof_2 evalDistinct_39 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard1]
  have hMetricIdentity : R.map (evalRingHom x) =
      Polynomial.C (pairIdentity.leadingCoeff ^ natDegreeInProof_2 evalDistinct_40) * ∏ a ∈ S1, g a := by
    rw [hGenIdentity, hPairIdentityEqPolynomial, resultant_C_mul_left]
    conv_lhs => rw [← hPolynomialEqNatDegree]
    rw [resultant_prod_left S1 (fun a => (X - Polynomial.C (Polynomial.C a) : L[X][X])) evalDistinct_40 (natDegreeInProof_2 evalDistinct_40)
      (by simp) le_rfl, map_pow]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (g := evalDistinct_40) (n := natDegreeInProof_2 evalDistinct_40) (r := Polynomial.C a) le_rfl, hg,
      C.evalEqBivariate]
    rfl
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (L × L),
      T = (S1 ×ˢ S1.biUnion S2Impl).filter (fun p => p.2 ∈ S2Impl p.1) := ⟨_, rfl⟩
  have hT : ∀ p, p ∈ T ↔ p.1 ∈ S1 ∧ p.2 ∈ S2Impl p.1 := by
    intro p
    rw [hTdef, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1Impl, _⟩, h2'⟩
      exact ⟨h1Impl, h2'⟩
    · rintro ⟨h1Impl, h2'⟩
      exact ⟨⟨h1Impl, Finset.mem_biUnion.2 ⟨_, h1Impl, h2'⟩⟩, h2'⟩
  obtain ⟨c, hCEqAdd⟩ : ∃ c : L, c = pairIdentity.leadingCoeff ^ natDegreeInProof_2 evalDistinct_40 * ∏ a ∈ S1, (g a).leadingCoeff :=
    ⟨_, rfl⟩
  have hcneImpl : c ≠ 0 := by
    rw [hCEqAdd]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 hPairIdentityDistinct_2))
      (Finset.prod_ne_zero_iff.2 fun a _ => leadingCoeff_ne_zero.2 (hgne a))
  have hres : R.map (evalRingHom x) = Polynomial.C c * ∏ p ∈ T, (X - Polynomial.C p.2) := by
    rw [hMetricIdentity, Finset.prod_congr rfl hfac2, Finset.prod_mul_distrib,
      Finset.prod_finset_product T S1 S2Impl hT (f := fun p => X - Polynomial.C p.2), hCEqAdd,
      map_mul, map_prod, mul_assoc]
  have hTcard : T.card = n := by
    rw [Finset.card_eq_sum_ones, Finset.sum_finset_product T S1 S2Impl hT]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, hcard1, natDegreeInProof_33]
  have hmonImpl : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).Monic :=
    monic_prod_of_monic _ _ (fun p _ => monic_X_sub_C _)
  have hdegImpl : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hTcard]
  have hnext : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).nextCoeff = -∑ p ∈ T, p.2 :=
    prod_X_sub_C_nextCoeff (s := T) (fun p => p.2)
  have hcoefImpl : ∀ k, (R.coeff k).eval x = (R.map (evalRingHom x)).coeff k := fun k => by
    rw [coeff_map, coe_evalRingHom]
  have hQx : (R.coeff n).eval x = c := by
    rw [hcoefImpl, hres, coeff_C_mul, ← hdegImpl, hmonImpl.coeff_natDegree, mul_one]
  have hPx : (R.coeff (n - 1)).eval x = c * (-∑ p ∈ T, p.2) := by
    rw [hcoefImpl, hres, coeff_C_mul, ← hnext, nextCoeff_of_natDegree_pos (by omega), hdegImpl]
  have hsum : ∑ p ∈ T, p.2 = ∑ y ∈ pts evalDistinct_39 x, ∑ x' ∈ pts (Bivariate.swap evalDistinct_40) y, x' := by
    rw [Finset.sum_finset_product T S1 S2Impl hT, hPts_2]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hPtsBivariate]
  refine ⟨by rw [hQx]; exact hcneImpl, ?_⟩
  rw [primrecGtUnpair_2, ← hsum, ← natDegreeInProof_33]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hQx, hPx]
  ring

end ProjectiveLineDynamics
