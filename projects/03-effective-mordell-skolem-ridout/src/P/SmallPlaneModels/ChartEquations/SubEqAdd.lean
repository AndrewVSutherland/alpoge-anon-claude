module
public import P.SmallPlaneModels.ChartEquations.LaLeValuationSubring

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]
variable {A : Dv k L} {n : ℕ}

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem powMembership_66 {w : L} (hw : w ∈ pImpl A) (j : ℕ) : w ^ j ∈ pImpl ((j : ℤ) • A) := by
  induction j with
  | zero => simp [withZeroIff]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mulMemAdd_2 ih hw

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem prodMemDegree {io : Type} {e : io → L} (he : ∀ a, e a ∈ pImpl A) (d : io →₀ ℕ) :
    d.prod (fun a j => e a ^ j) ∈ pImpl ((d.degree : ℤ) • A) := by
  refine Finsupp.induction d (by simp [withZeroIff]) fun a b f _ _ ih => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), map_add,
    Nat.cast_add, add_smul, Finsupp.degree_single]
  simpa using mulMemAdd_2 (powMembership_66 (he a) b) ih

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem mvPolynomialHomogeneousSubmoduleEqLe {io : Type} {e : io → L} (he : ∀ a, e a ∈ pImpl A) (m : ℕ) :
    submoduleSubalgebraOpens k e m ≤ pImpl ((m : ℤ) • A) := by
  rw [submoduleSubalgebraOpens, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  change MvPolynomial.aeval e (MvPolynomial.monomial d 1) ∈ pImpl _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← (hd : d.degree = m)]
  exact prodMemDegree he d

private theorem CoeffConditionNatDegreeMvData.coeffConditionEqNatDegree {s : Fin 3 → L} {G : k[X][Y]}
    (h : CoeffConditionNatDegreeMvData A s G) (hn : 1 ≤ G.natDegree) {m : ℕ} {w : L} (hw : w ∈ pImpl ((m : ℤ) • A)) :
    ∃ q : k[X][Y], CoeffCondition_5 (m + G.natDegree) q ∧
      w * natDegreeAevalAeval s G = rangeNatDegree_3 (m + G.natDegree) q (s 0) (s 1) (s 2) := by
  obtain ⟨q, -, hq, he⟩ := h.degreeEqNatDegree hw
  have h0 := h.toCommGroupTopologicalSpaceOpenData.lamNeZero.1
  have hq' := hq.mono (Nat.sub_le (m + G.natDegree) 1)
  refine ⟨q, hq', ?_⟩
  rw [h.natDegreeIdentity_12, mul_left_comm, he, hq.aevalIdentity_66 h0, hq'.aevalIdentity_66 h0, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem mulEqPow_82 {s s' : Fin 3 → L} {G G' : k[X][Y]}
    (h : CoeffConditionNatDegreeMvData A s G) (h' : CoeffConditionNatDegreeMvData A s' G') (hA : A.degree = n)
    (hg : 2 * genusImpl k L + 1 ≤ n)
    (hcov : ∀ P, MvPolynomialSubtypeCondition (arithmeticInProof_6 s) (arithmeticInProof_10 s) G P ∨ MvPolynomialSubtypeCondition (arithmeticInProof_6 s') (arithmeticInProof_10 s') G' P)
    {j m : ℕ} (hm : 2 * j * n + 1 ≤ m) {w : L} (hw : w ∈ pImpl ((m : ℤ) • A)) :
    ∃ al ∈ pImpl (((m - j * n : ℕ) : ℤ) • A), ∃ hIsAlgebraicIdentity ∈ pImpl (((m - j * n : ℕ) : ℤ) • A),
      w = natDegreeAevalAeval s G ^ j * al + natDegreeAevalAeval s' G' ^ j * hIsAlgebraicIdentity := by
  have hpowImpl {t : Fin 3 → L} {F : k[X][Y]} (ht : CoeffConditionNatDegreeMvData A t F) :
      F.natDegree = n ∧ natDegreeAevalAeval t F ^ j ∈ pImpl (((j * n : ℕ) : ℤ) • A) ∧
        ∀ P, MvPolynomialSubtypeCondition (arithmeticInProof_6 t) (arithmeticInProof_10 t) F P →
          WithZeroExpCondition (((j * n : ℕ) : ℤ) • A) (natDegreeAevalAeval t F ^ j) P := by
    have hF : F.natDegree = n := by have := ht.natDegreeEqDegree; omega
    refine ⟨hF, ?_, fun P hP => ?_⟩
    · have := powMembership_66 ht.natDegreeMembership j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
    · have := ((ht.natDegreeIff P).2 hP).pow j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
  obtain ⟨-, hH, hAevalIdentity_5⟩ := hpowImpl h
  obtain ⟨-, hHImpl, hHH_5⟩ := hpowImpl h'
  have hg' : (2 * genusImpl k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hm' : (2 * j * n + 1 : ℤ) ≤ m := by exact_mod_cast hm
  have hdegImpl : 2 * (genusImpl k L : ℤ) - 1 ≤
      ((m : ℤ) • A - ((j * n : ℕ) : ℤ) • A - ((j * n : ℕ) : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    push_cast
    nlinarith
  have hD : (m : ℤ) • A - ((j * n : ℕ) : ℤ) • A = ((m - j * n : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub (by nlinarith)]
  obtain ⟨_, ⟨al, halImpl, rfl⟩, _, ⟨hIsAlgebraicIdentity, hAddIdentity_125, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((linearMapIdentity_10 hH hHImpl (pow_ne_zero _ h.valueNeZero_119)
      (pow_ne_zero _ h'.valueNeZero_119) (fun P => (hcov P).imp (hAevalIdentity_5 P) (hHH_5 P)) hdegImpl).le hw)
  rw [hD] at halImpl hAddIdentity_125
  exact ⟨al, halImpl, hIsAlgebraicIdentity, hAddIdentity_125, rfl⟩

theorem aevalNeMvPolynomial {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : CoeffConditionNatDegreeMvData A s G)
    (h' : CoeffConditionNatDegreeMvData A s' G') (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n)
    (hcov : ∀ P, MvPolynomialSubtypeCondition (arithmeticInProof_6 s) (arithmeticInProof_10 s) G P ∨ MvPolynomialSubtypeCondition (arithmeticInProof_6 s') (arithmeticInProof_10 s') G' P) {m : ℕ}
    (hm : 4 * n + 1 ≤ m) {w : L} (hw : w ∈ pImpl ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], CoeffCondition_5 (m - n) q ∧ CoeffCondition_5 (m - n) q' ∧
      w = rangeNatDegree_3 (m - n) q (s 0) (s 1) (s 2) * natDegreeAevalAeval s G +
        rangeNatDegree_3 (m - n) q' (s' 0) (s' 1) (s' 2) * natDegreeAevalAeval s' G' := by
  obtain ⟨al, halImpl, hIsAlgebraicIdentity, hAddIdentity_125, rfl⟩ := mulEqPow_82 h h' hA hg hcov (j := 2) (by omega) hw
  have hN : G.natDegree = n := by have := h.natDegreeEqDegree; omega
  have hN' : G'.natDegree = n := by have := h'.natDegreeEqDegree; omega
  obtain ⟨q, hq, he⟩ := h.coeffConditionEqNatDegree (by omega) halImpl
  obtain ⟨q', hq', heImpl⟩ := h'.coeffConditionEqNatDegree (by omega) hAddIdentity_125
  rw [hN, show m - 2 * n + n = m - n by omega] at hq he
  rw [hN', show m - 2 * n + n = m - n by omega] at hq' heImpl
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← heImpl]
  ring

theorem coeffConditionEqAdd {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : CoeffConditionNatDegreeMvData A s G)
    (h' : CoeffConditionNatDegreeMvData A s' G') (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n)
    (hcov : ∀ P, MvPolynomialSubtypeCondition (arithmeticInProof_6 s) (arithmeticInProof_10 s) G P ∨ MvPolynomialSubtypeCondition (arithmeticInProof_6 s') (arithmeticInProof_10 s') G' P) {m : ℕ}
    (hm : 2 * n + 1 ≤ m) {w : L} (hw : w ∈ pImpl ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], CoeffCondition_5 m q ∧ CoeffCondition_5 m q' ∧
      w = rangeNatDegree_3 m q (s 0) (s 1) (s 2) + rangeNatDegree_3 m q' (s' 0) (s' 1) (s' 2) := by
  obtain ⟨al, halImpl, hIsAlgebraicIdentity, hAddIdentity_125, rfl⟩ := mulEqPow_82 h h' hA hg hcov (j := 1) (by omega) hw
  have hN : G.natDegree = n := by have := h.natDegreeEqDegree; omega
  have hN' : G'.natDegree = n := by have := h'.natDegreeEqDegree; omega
  obtain ⟨q, hq, he⟩ := h.coeffConditionEqNatDegree (by omega) halImpl
  obtain ⟨q', hq', heImpl⟩ := h'.coeffConditionEqNatDegree (by omega) hAddIdentity_125
  rw [hN, show m - 1 * n + n = m by omega] at hq he
  rw [hN', show m - 1 * n + n = m by omega] at hq' heImpl
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← heImpl]
  ring

theorem heSubmoduleEq {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genusImpl k L + 1 ≤ n) (hc : ArithmeticCondition_17 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = pImpl A) {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    submoduleSubalgebraOpens k e m = pImpl ((m : ℤ) • A) := by
  have heImpl : ∀ a, e a ∈ pImpl A := fun a => by
    rw [← he]
    exact Submodule.subset_span ⟨a, rfl⟩
  refine le_antisymm (mvPolynomialHomogeneousSubmoduleEqLe heImpl m) fun w hw => ?_
  obtain ⟨la, la', G, G', h, h', -, -, hcov⟩ := laLeValuationSubring (e := e) hA hg hc le_rfl he
  obtain ⟨q, q', -, -, rfl⟩ := coeffConditionEqAdd h h' hA hg hcov hm hw
  have hmem (la : Fin 3 → io → Fin (8 * n ^ 4 + 1)) (i : Fin 3) :
      arithmeticInProof_11 e la i ∈ submoduleSubalgebraOpens k e 1 := by
    rw [submoduleIdentity_149]
    exact submoduleMembership_41 e (la i)
  exact add_mem (submoduleSumMemMem (hmem la 0) (hmem la 1) (hmem la 2) m q)
    (submoduleSumMemMem (hmem la' 0) (hmem la' 1) (hmem la' 2) m q')

theorem subEqAdd_17 {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genusImpl k L + 1 ≤ n) (hc : ArithmeticCondition_17 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = pImpl A) {u v N : ℕ} {U V : L}
    (hU : U ∈ pImpl ((u : ℤ) • A)) (hV : V ∈ pImpl ((v : ℤ) • A)) (hU0Impl : U ≠ 0) (hV0 : V ≠ 0)
    (transcendentalAlgebraMap_9 : ∀ P, WithZeroExpCondition ((u : ℤ) • A) U P ∨ WithZeroExpCondition ((v : ℤ) • A) V P)
    (hN : u + v + 2 * n + 1 ≤ N) {w : L} (hw : w ∈ pImpl ((N : ℤ) • A)) :
    ∃ b ∈ submoduleSubalgebraOpens k e (N - u), ∃ b' ∈ submoduleSubalgebraOpens k e (N - v), w = b * U + b' * V := by
  have hg' : (2 * genusImpl k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hN' : (u + v + 2 * n + 1 : ℤ) ≤ N := by exact_mod_cast hN
  have hdegImpl : 2 * (genusImpl k L : ℤ) - 1 ≤ ((N : ℤ) • A - (u : ℤ) • A - (v : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    nlinarith
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((linearMapIdentity_10 hU hV hU0Impl hV0 transcendentalAlgebraMap_9 hdegImpl).le hw)
  have hsub (t : ℕ) (ht : t ≤ N) : (N : ℤ) • A - (t : ℤ) • A = ((N - t : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub ht]
  rw [hsub u (by omega)] at hb
  rw [hsub v (by omega)] at hb'
  refine ⟨b, ?_, b', ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  · rwa [heSubmoduleEq hA hg hc he (by omega)]
  · rwa [heSubmoduleEq hA hg hc he (by omega)]

end Arithmetic.CurveReduction
