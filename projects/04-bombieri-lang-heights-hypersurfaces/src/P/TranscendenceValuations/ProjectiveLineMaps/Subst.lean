import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalBivariate
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomialIdeal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

namespace C.ComputableMatrixCondition

variable {L : Type} [Field L]

theorem boxMembership_3 (h : L[X]) : (C h : L[X][X]) ∈ box h.natDegree 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (C h)).natDegree ≤ h.natDegree
    rw [Bivariate.swap_C]
    exact natDegree_map_le
  · show (C h : L[X][X]).natDegree ≤ 0
    rw [natDegree_C]

theorem boxMembership_7 (q : L[X]) : (q.map C : L[X][X]) ∈ box 0 q.natDegree := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (q.map C)).natDegree ≤ 0
    rw [Bivariate.swap_map_C, natDegree_C]
  · show (q.map C).natDegree ≤ q.natDegree
    exact natDegree_map_le

theorem boxMembership_8 : (1 : L[X][X]) ∈ box 0 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (1 : L[X][X])).natDegree ≤ 0
    rw [map_one, natDegree_one]
  · show (1 : L[X][X]).natDegree ≤ 0
    rw [natDegree_one]

theorem powMemBox {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (n : ℕ) :
    G ^ n ∈ box (n * p) (n * q) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact boxMembership_8
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul, add_mul, one_mul]
    exact ProjectiveLineDynamics.C.mulMemBox ih hG

noncomputable def evalDistinct_2 (m : ℕ) (constantZeroImpl B1Impl q : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * constantZeroImpl ^ i * B1Impl ^ (m - i)

theorem evalDistinctLeMul {m E : ℕ} {constantZeroImpl B1Impl : L[X]} (h0 : constantZeroImpl.natDegree ≤ E)
    (h1 : B1Impl.natDegree ≤ E) (q : L[X]) : (evalDistinct_2 m constantZeroImpl B1Impl q).natDegree ≤ m * E := by
  unfold evalDistinct_2
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (q.coeff i) * constantZeroImpl ^ i * B1Impl ^ (m - i)).natDegree
      ≤ (C (q.coeff i) * constantZeroImpl ^ i).natDegree + (B1Impl ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ (0 + i * E) + (m - i) * E :=
        add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_C _).le (natDegree_pow_le_of_le i h0)))
          (natDegree_pow_le_of_le _ h1)
    _ = m * E := by rw [zero_add, ← add_mul, Nat.add_sub_cancel' hi']

theorem evalDistinctEqEval_2 {m : ℕ} {constantZeroImpl B1Impl q : L[X]} (hq : q.natDegree ≤ m) (x : L)
    (hx : B1Impl.eval x ≠ 0) :
    (evalDistinct_2 m constantZeroImpl B1Impl q).eval x = B1Impl.eval x ^ m * q.eval (constantZeroImpl.eval x / B1Impl.eval x) := by
  unfold evalDistinct_2
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpowImpl : B1Impl.eval x ^ m = B1Impl.eval x ^ i * B1Impl.eval x ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [eval_mul, eval_C, eval_pow]
  rw [hpowImpl, div_pow]
  field_simp

noncomputable def subst (m : ℕ) (constantZeroImpl B1Impl hElimIdentity_12 hLieEqLeSupLeft : L[X]) (G : L[X][X]) : L[X][X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (evalDistinct_2 m constantZeroImpl B1Impl (G.coeff j)) * (hElimIdentity_12.map C) ^ j * (hLieEqLeSupLeft.map C) ^ (m - j)

theorem constantZeroMemBox {m E : ℕ} {constantZeroImpl B1Impl hElimIdentity_12 hLieEqLeSupLeft : L[X]} (h0 : constantZeroImpl.natDegree ≤ E)
    (h1 : B1Impl.natDegree ≤ E) (h0Impl : hElimIdentity_12.natDegree ≤ E) (h1Impl : hLieEqLeSupLeft.natDegree ≤ E)
    (G : L[X][X]) : subst m constantZeroImpl B1Impl hElimIdentity_12 hLieEqLeSupLeft G ∈ box (m * E) (m * E) := by
  rw [← ProjectiveLineDynamics.C.submoduleIffBox]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [ProjectiveLineDynamics.C.submoduleIffBox]
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a1 : (C (evalDistinct_2 m constantZeroImpl B1Impl (G.coeff j)) : L[X][X]) ∈ box (m * E) 0 :=
    ProjectiveLineDynamics.C.boxInclusion (evalDistinctLeMul h0 h1 _) le_rfl (boxMembership_3 _)
  have a2 : (hElimIdentity_12.map C) ^ j ∈ box 0 (j * E) :=
    ProjectiveLineDynamics.C.boxInclusion (by simp) (Nat.mul_le_mul_left _ h0Impl) (powMemBox (boxMembership_7 hElimIdentity_12) j)
  have a3 : (hLieEqLeSupLeft.map C) ^ (m - j) ∈ box 0 ((m - j) * E) :=
    ProjectiveLineDynamics.C.boxInclusion (by simp) (Nat.mul_le_mul_left _ h1Impl)
      (powMemBox (boxMembership_7 hLieEqLeSupLeft) (m - j))
  have := ProjectiveLineDynamics.C.mulMemBox (ProjectiveLineDynamics.C.mulMemBox a1 a2) a3
  refine ProjectiveLineDynamics.C.boxInclusion (by simp) ?_ this
  have : 0 + j * E + (m - j) * E = (j + (m - j)) * E := by ring
  rw [this, Nat.add_sub_cancel' hj']

theorem evalEvalEqEval_2 {m : ℕ} {constantZeroImpl B1Impl hElimIdentity_12 hLieEqLeSupLeft : L[X]} {G : L[X][X]} (hG : G ∈ box m m)
    (x y : L) (hx : B1Impl.eval x ≠ 0) (hy : hLieEqLeSupLeft.eval y ≠ 0) :
    evalEval x y (subst m constantZeroImpl B1Impl hElimIdentity_12 hLieEqLeSupLeft G) = B1Impl.eval x ^ m * hLieEqLeSupLeft.eval y ^ m *
      evalEval (constantZeroImpl.eval x / B1Impl.eval x) (hElimIdentity_12.eval y / hLieEqLeSupLeft.eval y) G := by
  have evalAlgebraMapInProof_5 : G.natDegree < m + 1 := Nat.lt_succ_of_le hG.2
  have hcoImpl : ∀ j, (G.coeff j).natDegree ≤ m := fun j => (ProjectiveLineDynamics.C.coeffIff_6.mp hG.1) j
  unfold subst
  rw [evalEval_finsetSum]
  conv_rhs => rw [evalEval, eval_eq_sum_range' evalAlgebraMapInProof_5, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [evalEval_mul, evalEval_mul, evalEval_C, evalEval_pow, evalEval_pow, evalEval_map_C,
    evalEval_map_C, evalDistinctEqEval_2 (hcoImpl j) x hx, eval_mul, eval_pow, eval_C]
  have hpowImpl : hLieEqLeSupLeft.eval y ^ m = hLieEqLeSupLeft.eval y ^ j * hLieEqLeSupLeft.eval y ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [hpowImpl, div_pow]
  field_simp


theorem valueEqZero_1221 : mvPolynomialLeOne (1 : L[X][X]) = 0 := by
  unfold mvPolynomialLeOne
  rw [map_one, natDegree_one]

theorem natDegreeIdentity_18 (u : (L[X][X])ˣ) : mvPolynomialLeOne (u : L[X][X]) = 0 ∧ natDegreeInProof_2 (u : L[X][X]) = 0 := by
  have h := congrArg (fun G : L[X][X] => (mvPolynomialLeOne G, natDegreeInProof_2 G)) u.mul_inv
  simp only [Prod.mk.injEq] at h
  rw [ProjectiveLineDynamics.C.mulEqAdd_36 u.ne_zero u⁻¹.ne_zero, ProjectiveLineDynamics.C.mulEqAdd_16 u.ne_zero u⁻¹.ne_zero, valueEqZero_1221] at h
  have h2 : natDegreeInProof_2 (1 : L[X][X]) = 0 := natDegree_one
  rw [h2] at h
  omega

theorem evalEvalNeZero (u : (L[X][X])ˣ) (x y : L) : evalEval x y (u : L[X][X]) ≠ 0 := by
  intro h
  have := congrArg (evalEval x y) u.mul_inv
  rw [evalEval_mul, h, zero_mul, evalEval_one] at this
  exact zero_ne_one this

theorem oneLeNatDegree_2 {f : L[X][X]} (hf : Irreducible f) : 1 ≤ mvPolynomialLeOne f + natDegreeInProof_2 f := by
  by_contra h
  have hX : mvPolynomialLeOne f = 0 := by omega
  have hY : natDegreeInProof_2 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have h2 : (f.coeff 0).natDegree = 0 :=
    Nat.le_zero.mp (ProjectiveLineDynamics.C.coeffIff_6.mp (le_of_eq hX) 0)
  have h3 : f.coeff 0 = C ((f.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero h2
  have hc : (f.coeff 0).coeff 0 ≠ 0 := by
    intro hc
    apply hf.ne_zero
    rw [h1, h3, hc, C_0, C_0]
  apply hf.not_isUnit
  rw [h1, h3]
  exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hc))

theorem prodNeMultiset (s : Multiset L[X][X]) (hs : ∀ f ∈ s, Irreducible f) :
    s.prod ≠ 0 ∧ Multiset.card s ≤ mvPolynomialLeOne s.prod + natDegreeInProof_2 s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hle⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons]
      exact mul_ne_zero ha.ne_zero h0
    · rw [Multiset.prod_cons, Multiset.card_cons, ProjectiveLineDynamics.C.mulEqAdd_36 ha.ne_zero h0,
        ProjectiveLineDynamics.C.mulEqAdd_16 ha.ne_zero h0]
      have := oneLeNatDegree_2 ha
      omega

theorem natDegreeBound_27 {f G : L[X][X]} (hG : G ≠ 0) (h : f ∣ G) :
    mvPolynomialLeOne f ≤ mvPolynomialLeOne G ∧ natDegreeInProof_2 f ≤ natDegreeInProof_2 G := by
  obtain ⟨r, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hG
  have hr : r ≠ 0 := right_ne_zero_of_mul hG
  rw [ProjectiveLineDynamics.C.mulEqAdd_36 hf hr, ProjectiveLineDynamics.C.mulEqAdd_16 hf hr]
  omega

theorem oneLeNatDegree_4 {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : mvPolynomialLeOne f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ polynomialEvalEval f)
    (hinj : Set.InjOn Prod.fst (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ natDegreeInProof_2 f := by
  classical
  by_contra h
  have hY : natDegreeInProof_2 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have hdegImpl : (f.coeff 0).natDegree ≤ m := ProjectiveLineDynamics.C.coeffIff_6.mp hb 0
  have hz : f.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P.image Prod.fst)
    · intro x hx
      obtain ⟨z, hzPImpl, rfl⟩ := Finset.mem_image.mp hx
      have := hP z hzPImpl
      change evalEval z.1 z.2 f = 0 at this
      rw [h1, evalEval_C] at this
      exact this
    · rw [Finset.card_image_of_injOn hinj]
      omega
  apply hf
  rw [h1, hz, C_0]

theorem bivariateNeZero {f : L[X][X]} (hf : f ≠ 0) : Bivariate.swap f ≠ 0 := by
  intro h
  apply hf
  rw [← Bivariate.swap_swap_apply f, h, map_zero]

theorem oneBound_254 {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : natDegreeInProof_2 f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ polynomialEvalEval f)
    (hinj : Set.InjOn Prod.snd (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ mvPolynomialLeOne f := by
  classical
  have key := oneLeNatDegree_4 (m := m) (bivariateNeZero hf)
    (by rw [ProjectiveLineDynamics.C.bivariateIdentity_2]; exact hb) (P.image Prod.swap) ?_ ?_ ?_
  · rwa [ProjectiveLineDynamics.C.bivariateIdentity] at key
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [ProjectiveLineDynamics.C.bivariateIffSwap, Prod.swap_swap]
    exact hP w hw
  · intro a ha b hb' hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have : z = w := hinj (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hw) hab
    rw [this]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]
    exact hc

theorem xMemS_6 (G : L[X][X]) (hG : G ≠ 0) :
    ∃ S : Finset L, S.card ≤ mvPolynomialLeOne G ∧ ∀ x : L, G.map (evalRingHom x) = 0 → x ∈ S := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  refine ⟨G.leadingCoeff.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (ProjectiveLineDynamics.C.coeffIff_6.mp le_rfl G.natDegree))
  · rw [Multiset.mem_toFinset, mem_roots hlc, IsRoot.def]
    have := congrArg (fun P : L[X] => P.coeff G.natDegree) hx
    simpa [coeff_map] using this

theorem evalEqBivariate_2 (G : L[X][X]) (y : L) (i : ℕ) :
    (G.eval (C y)).coeff i = ((Bivariate.swap G).coeff i).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, eval_monomial, ← C_pow, coeff_mul_C]
    simp

end C.ComputableMatrixCondition

theorem evalNeEvalEval {L : Type} [Field L] {m E : ℕ} {G : L[X][X]} (hG : G ∈ box m m)
    (constantZeroImpl B1Impl hElimIdentity_12 hLieEqLeSupLeft : L[X]) (h0 : constantZeroImpl.natDegree ≤ E) (h1 : B1Impl.natDegree ≤ E)
    (h0Impl : hElimIdentity_12.natDegree ≤ E) (h1Impl : hLieEqLeSupLeft.natDegree ≤ E) :
    ∃ subgroupInProof_15 ∈ box (m * E) (m * E), ∀ x y : L, B1Impl.eval x ≠ 0 → hLieEqLeSupLeft.eval y ≠ 0 →
      evalEval x y subgroupInProof_15 = B1Impl.eval x ^ m * hLieEqLeSupLeft.eval y ^ m *
        evalEval (constantZeroImpl.eval x / B1Impl.eval x) (hElimIdentity_12.eval y / hLieEqLeSupLeft.eval y) G :=
  ⟨C.ComputableMatrixCondition.subst m constantZeroImpl B1Impl hElimIdentity_12 hLieEqLeSupLeft G, C.ComputableMatrixCondition.constantZeroMemBox h0 h1 h0Impl h1Impl G,
    fun x y hx hy => C.ComputableMatrixCondition.evalEvalEqEval_2 hG x y hx hy⟩

theorem xMemCard {L : Type} [Field L] {m : ℕ} {intermediateFieldInProof : L[X][X]} (intermediateFieldInProof_131 : intermediateFieldInProof ≠ 0) (prodMulDistribHprod : intermediateFieldInProof ∈ box m m) :
    (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧
      (∀ f ∈ F, Irreducible f ∧ f ∣ intermediateFieldInProof ∧ f ∈ box m m) ∧
      (∀ f ∈ F, ∀ g ∈ F, Associated f g → f = g) ∧
      (∀ g : L[X][X], Irreducible g → g ∣ intermediateFieldInProof → ∃ f ∈ F, Associated g f) ∧
      polynomialEvalEval intermediateFieldInProof ⊆ ⋃ f ∈ F, polynomialEvalEval f ∧
      (∀ f ∈ F, ∀ P : Finset (L × L), (↑P : Set (L × L)) ⊆ polynomialEvalEval f →
        Set.InjOn Prod.fst (↑P : Set (L × L)) → Set.InjOn Prod.snd (↑P : Set (L × L)) →
        m < P.card → IrreducibleSubmoduleCondition m f)) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ x : L, intermediateFieldInProof.map (evalRingHom x) = 0 → x ∈ S) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ y : L, intermediateFieldInProof.eval (C y) = 0 → y ∈ S) := by
  classical
  set s := UniqueFactorizationMonoid.factors intermediateFieldInProof with hs
  have hirr : ∀ f ∈ s, Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod intermediateFieldInProof_131
  obtain ⟨hp0, hRangeEqBy_3⟩ := C.ComputableMatrixCondition.prodNeMultiset s hirr
  have hXLeExp := (C.ComputableMatrixCondition.natDegreeIdentity_18 u)
  have hNatDegreeEqNatDegreeMul : mvPolynomialLeOne s.prod + natDegreeInProof_2 s.prod = mvPolynomialLeOne intermediateFieldInProof + natDegreeInProof_2 intermediateFieldInProof := by
    rw [← hu, ProjectiveLineDynamics.C.mulEqAdd_36 hp0 u.ne_zero, ProjectiveLineDynamics.C.mulEqAdd_16 hp0 u.ne_zero, hXLeExp.1, hXLeExp.2]
    omega
  let F : Finset L[X][X] := s.toFinset.image (fun q => Quot.out (Associates.mk q))
  have hQuotIdentity : ∀ f ∈ F, ∃ q ∈ s, f = Quot.out (Associates.mk q) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨q, Multiset.mem_toFinset.mp hq, rfl⟩
  have hQuotEqBy : ∀ q ∈ s, Quot.out (Associates.mk q) ∈ F := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq, rfl⟩
  have hprop : ∀ f ∈ F, Irreducible f ∧ f ∣ intermediateFieldInProof ∧ f ∈ box m m := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := hQuotIdentity f hf
    have primrecInProof_91 := Associates.mk_quot_out q
    have hI : Irreducible (Quot.out (Associates.mk q)) := primrecInProof_91.irreducible_iff.mpr (hirr q hq)
    have hD : Quot.out (Associates.mk q) ∣ intermediateFieldInProof :=
      (primrecInProof_91.dvd_iff_dvd_left).mpr (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have hdegImpl := C.ComputableMatrixCondition.natDegreeBound_27 intermediateFieldInProof_131 hD
    exact ⟨hI, hD, hdegImpl.1.trans prodMulDistribHprod.1, hdegImpl.2.trans prodMulDistribHprod.2⟩
  refine ⟨⟨F, ?_, hprop, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc F.card ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card s := Multiset.toFinset_card_le _
      _ ≤ 2 * m := by
        have := prodMulDistribHprod.1
        have := prodMulDistribHprod.2
        omega
  · intro f hf g hg hfg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
    have h : Associates.mk q = Associates.mk q' := Associates.mk_eq_mk_iff_associated.mpr
      (((Associates.mk_quot_out q).symm.trans hfg).trans (Associates.mk_quot_out q'))
    simp only [h]
  · intro g hg hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd intermediateFieldInProof_131 hg hdvd
    exact ⟨Quot.out (Associates.mk q), hQuotEqBy q hq, hgq.trans (Associates.mk_quot_out q).symm⟩
  · intro z hz
    change evalEval z.1 z.2 intermediateFieldInProof = 0 at hz
    rw [← hu, evalEval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨q, hq, hq0Impl⟩ := Multiset.mem_map.mp hz
      refine Set.mem_iUnion₂.mpr ⟨Quot.out (Associates.mk q), hQuotEqBy q hq, ?_⟩
      obtain ⟨v, hvImpl⟩ := (Associates.mk_quot_out q).symm
      change evalEval z.1 z.2 (Quot.out (Associates.mk q)) = 0
      rw [← hvImpl, evalEval_mul, hq0Impl, zero_mul]
    · exact absurd hz (C.ComputableMatrixCondition.evalEvalNeZero u z.1 z.2)
  · intro f hf P hP h1 h2 hc
    obtain ⟨hI, -, hb⟩ := hprop f hf
    have hP' : ∀ z ∈ P, z ∈ polynomialEvalEval f := fun z hz => hP (Finset.mem_coe.mpr hz)
    exact ⟨hI, C.ComputableMatrixCondition.oneBound_254 hI.ne_zero hb.2 P hP' h2 hc, hb.1,
      C.ComputableMatrixCondition.oneLeNatDegree_4 hI.ne_zero hb.1 P hP' h1 hc, hb.2⟩
  · obtain ⟨S, hS, hSLeStep⟩ := C.ComputableMatrixCondition.xMemS_6 intermediateFieldInProof intermediateFieldInProof_131
    exact ⟨S, hS.trans prodMulDistribHprod.1, hSLeStep⟩
  · obtain ⟨S, hS, hSLeStep⟩ := C.ComputableMatrixCondition.xMemS_6 (Bivariate.swap intermediateFieldInProof) (C.ComputableMatrixCondition.bivariateNeZero intermediateFieldInProof_131)
    refine ⟨S, hS.trans (by rw [ProjectiveLineDynamics.C.bivariateIdentity_2]; exact prodMulDistribHprod.2), fun y hy => hSLeStep y ?_⟩
    ext i
    rw [coeff_map, coe_evalRingHom, ← C.ComputableMatrixCondition.evalEqBivariate_2, hy]

end ProjectiveLineDynamics
